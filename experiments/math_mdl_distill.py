#!/usr/bin/env python3
"""
MATH v1.6.0 — INFO v1.1 Lean Proof-DAG Distillation, .infp v2 Codec & Isolated Replay
=====================================================================================
Bridges `MATH` and `INFO` (`../INFO`):
  1. Audits the complete 17-pillar `Math.Theory` tower via `info_lean_distill.py`:
     - enforces `dead_fields == 0` and `unused_hyps == 0` across all 17 pillars;
     - measures Proof Tree -> DAG sharing factor and Ring-0 `INFO_LANG_LEAN_EXPR` MDL.
  2. Packs kernel Proof-DAGs into `.infp v2`,
     decompresses via zero-heap `INFO/build/info_decomp` verifying 100% SHA-256 identity,
     and confirms `.infp v2` strictly beats `gzip -9` and `lzma -9`.
  3. Runs isolated `verify-dag` (target `.olean` physically absent!) AND isolated `Challenge`
     `verify-contract` + negative type-tamper rejection across 12 modules including
     `Math.BooleanComplexity`, `Math.SboxComplexity`, and `Math.ExtremalWitnesses`.
"""

from __future__ import annotations

import gzip
import json
import lzma
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any, Dict, List, Sequence


MATH_ROOT = Path(__file__).resolve().parent.parent
FLOW_ROOT = Path(os.environ.get("FLOW_DIR", str(MATH_ROOT.parent / "FLOW"))).resolve()
INFO_ROOT = Path(os.environ.get("INFO_DIR", str(MATH_ROOT.parent / "INFO"))).resolve()

INFO_BIN = INFO_ROOT / "build" / "info"
DECOMP_BIN = INFO_ROOT / "build" / "info_decomp"
INFO_TOOLS = INFO_ROOT / "tools"
EXPORTER = INFO_TOOLS / "lean_expr_export.lean"

if str(INFO_TOOLS) not in sys.path:
    sys.path.insert(0, str(INFO_TOOLS))

from info_lean_distill import distill_module, find_lean_bin  # type: ignore  # noqa: E402
from info_proof_codec import (  # type: ignore  # noqa: E402
    INFP_VERSION_2,
    canonical_dag_bytes,
    canonical_dag_sha256,
    pack_dag_to_infp,
    unpack_infp_to_dag,
    verify_infp_contract,
)


def run_isolated_module_replay(
    tdir: Path,
    lean_bin: Path,
    lean_path: str,
    math_lean_dir: Path,
    module_name: str,
    base_oleans: Sequence[str],
    base_modules: str,
    chal_module: str,
    chal_src_text: str,
    tamper_old: str,
    tamper_new: str,
    theorem_names: Sequence[str],
    forbidden_imports: Sequence[str],
) -> Dict[str, Any]:
    tag = module_name.replace(".", "_")
    dag_json = tdir / f"{tag}.dag.json"
    infp_path = tdir / f"{tag}.infp"
    dec_json = tdir / f"{tag}.decoded.json"

    env_exp = dict(os.environ)
    env_exp["LEAN_PATH"] = lean_path
    r_exp = subprocess.run(
        [
            str(lean_bin),
            "--run",
            str(EXPORTER),
            "export-dag",
            "--with-internal-deps",
            module_name,
            module_name,
            str(dag_json),
            lean_path,
        ],
        cwd=str(INFO_ROOT),
        env=env_exp,
        capture_output=True,
        text=True,
        check=False,
    )
    assert r_exp.returncode == 0, f"export-dag {module_name} failed:\n{r_exp.stderr}\n{r_exp.stdout}"

    dag = json.loads(dag_json.read_text(encoding="utf-8"))
    raw_dag_bytes = len(dag_json.read_bytes())
    orig_sha = canonical_dag_sha256(dag).hex()
    gz_bytes = len(gzip.compress(dag_json.read_bytes(), compresslevel=9))
    lzma_bytes = len(lzma.compress(dag_json.read_bytes(), preset=9))

    m2 = pack_dag_to_infp(dag, infp_path, INFO_BIN, raw_dag_bytes, version=INFP_VERSION_2)
    dec_dag, dec_sha = unpack_infp_to_dag(infp_path, DECOMP_BIN)
    assert dec_sha == orig_sha, f"SHA-256 mismatch on {module_name}"
    assert dec_dag["stats"] == dag["stats"]
    infp_bytes = int(m2["infp_bytes"])
    assert infp_bytes < lzma_bytes < gz_bytes < raw_dag_bytes, (
        f"{module_name}: .infp v2 ({infp_bytes}B) >= lzma9 ({lzma_bytes}B)"
    )
    dec_json.write_bytes(canonical_dag_bytes(dec_dag))

    iso_lean = tdir / f"iso_{tag}"
    (iso_lean / "Math").mkdir(parents=True, exist_ok=True)
    for base_name in base_oleans:
        shutil.copy2(math_lean_dir / "Math" / base_name, iso_lean / "Math" / base_name)
    target_leaf = module_name.split(".")[-1] + ".olean"
    assert not (iso_lean / "Math" / target_leaf).exists()

    env_iso = dict(os.environ)
    env_iso["LEAN_PATH"] = str(iso_lean)
    r_vdag = subprocess.run(
        [
            str(lean_bin),
            "--run",
            str(EXPORTER),
            "verify-dag",
            str(dec_json),
            base_modules,
            str(iso_lean),
        ],
        cwd=str(INFO_ROOT),
        env=env_iso,
        capture_output=True,
        text=True,
        check=False,
    )
    assert r_vdag.returncode == 0 and "KERNEL PASS" in r_vdag.stdout, (
        f"verify-dag {module_name} failed:\n{r_vdag.stdout}\n{r_vdag.stderr}"
    )

    chal_dir = tdir / f"chal_{tag}"
    chal_dir.mkdir(parents=True, exist_ok=True)
    chal_src = chal_dir / f"{chal_module}.lean"
    chal_src.write_text(chal_src_text, encoding="utf-8")

    env_chal = dict(os.environ)
    env_chal["LEAN_PATH"] = f"{chal_dir}:{iso_lean}"
    c_ok = subprocess.run(
        [str(lean_bin), f"--root={chal_dir}", "-o", str(chal_dir / f"{chal_module}.olean"), str(chal_src)],
        env=env_chal,
        capture_output=True,
        text=True,
        check=False,
    )
    assert c_ok.returncode == 0, c_ok.stderr

    contract_ok = tdir / f"contract_ok_{tag}.json"
    contract_ok.write_text(
        json.dumps(
            {
                "challenge_module": chal_module,
                "theorem_names": list(theorem_names),
                "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                "forbidden_imports": list(forbidden_imports),
            }
        ),
        encoding="utf-8",
    )
    res_contract = verify_infp_contract(
        infp_path=infp_path,
        contract_path=contract_ok,
        base_modules=base_modules,
        search_paths=[str(iso_lean), str(chal_dir)],
        challenge_source=chal_src,
        decomp_bin=DECOMP_BIN,
        lean_bin=lean_bin,
    )
    assert "CONTRACT PASS" in res_contract["output"], res_contract

    bad_mod = f"{chal_module}Bad"
    bad_src = chal_dir / f"{bad_mod}.lean"
    bad_src.write_text(chal_src_text.replace(tamper_old, tamper_new), encoding="utf-8")
    c_bad = subprocess.run(
        [str(lean_bin), f"--root={chal_dir}", "-o", str(chal_dir / f"{bad_mod}.olean"), str(bad_src)],
        env=env_chal,
        capture_output=True,
        text=True,
        check=False,
    )
    assert c_bad.returncode == 0, c_bad.stderr

    contract_bad = tdir / f"contract_bad_{tag}.json"
    contract_bad.write_text(
        json.dumps(
            {
                "challenge_module": bad_mod,
                "theorem_names": list(theorem_names),
                "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
            }
        ),
        encoding="utf-8",
    )
    tamper_rejected = False
    try:
        verify_infp_contract(
            infp_path=infp_path,
            contract_path=contract_bad,
            base_modules=base_modules,
            search_paths=[str(iso_lean), str(chal_dir)],
            challenge_source=bad_src,
            decomp_bin=DECOMP_BIN,
            lean_bin=lean_bin,
        )
    except RuntimeError:
        tamper_rejected = True
    assert tamper_rejected, f"Tampered Challenge on {module_name} was not rejected!"

    return {
        "module": module_name,
        "dag_json_bytes": raw_dag_bytes,
        "gzip9_bytes": gz_bytes,
        "lzma9_bytes": lzma_bytes,
        "infp_v2_bytes": infp_bytes,
        "sha256": orig_sha,
        "hot_macros": m2.get("hot_macro_count"),
        "verify_dag": r_vdag.stdout.strip(),
        "verify_contract": res_contract["output"],
    }


def main() -> int:
    assert INFO_BIN.is_file(), f"Missing {INFO_BIN}; build INFO first (`make -C ../INFO all`)."
    assert DECOMP_BIN.is_file(), f"Missing {DECOMP_BIN}; build INFO first."
    assert EXPORTER.is_file(), f"Missing {EXPORTER}."

    lean_bin = find_lean_bin()
    math_lean_dir = MATH_ROOT / "build" / "lean"
    flow_lean_dir = FLOW_ROOT / "build" / "lean"
    lean_path = f"{math_lean_dir}:{flow_lean_dir}"

    src_files = sorted((MATH_ROOT / "Math").glob("*.lean"))
    olean_files = sorted((math_lean_dir / "Math").glob("*.olean"))
    olean_bytes = sum(p.stat().st_size for p in olean_files)
    raw_src_bytes = sum(p.stat().st_size for p in src_files)

    # 1. Full 17-pillar MATH tower audit via INFO proof-DAG distiller
    #    Pillars 1-9 (`Math.Combinatorics`, prefix `Math`) fit cleanly inside INFO's 2MB CLI cap,
    #    while Pillars 10-17 are audited per-module so all 17 pillars enforce dead_fields=0 & unused_hyps=0.
    pillar_audits = [
        ("Math.Combinatorics", "Math"),
        ("Math.CryptoFoundations", "Math.CryptoFoundations"),
        ("Math.ComplexityFrontiers", "Math.ComplexityFrontiers"),
        ("Math.MillenniumAndPrimes", "Math.MillenniumAndPrimes"),
        ("Math.FiniteForm", "Math.FiniteForm"),
        ("Math.AdditiveSpectrum", "Math.AdditiveSpectrum"),
        ("Math.BooleanComplexity", "Math.BooleanComplexity"),
        ("Math.SboxComplexity", "Math.SboxComplexity"),
        ("Math.ExtremalWitnesses", "Math.ExtremalWitnesses"),
    ]
    dead_fields: List[Any] = []
    unused_hyps: List[Any] = []
    total_tree_nodes = 0
    total_dag_nodes = 0
    for mod_name, mod_prefix in pillar_audits:
        dres = distill_module(
            module=mod_name,
            prefix=mod_prefix,
            lean_path=lean_path,
            targets=None,
            source_files=src_files if mod_prefix == "Math" else None,
            olean_bytes=olean_bytes if mod_prefix == "Math" else None,
        )
        dead_fields.extend(list(dres.get("dead_fields", [])))
        unused_hyps.extend(list(dres.get("unused_hyps", [])))
        total_tree_nodes += int(dres.get("total_tree_nodes") or 0)
        total_dag_nodes += int(dres.get("total_dag_nodes") or 0)
    assert len(dead_fields) == 0, f"Dead struct fields found: {dead_fields}"
    assert len(unused_hyps) == 0, f"Unused hypotheses found: {unused_hyps}"

    with tempfile.TemporaryDirectory(prefix="math_mdl_distill_") as td:
        tdir = Path(td)
        rep_manifold = run_isolated_module_replay(
            tdir=tdir,
            lean_bin=lean_bin,
            lean_path=lean_path,
            math_lean_dir=math_lean_dir,
            module_name="Math.Manifold",
            base_oleans=("Algebra.olean", "Lattice.olean", "Homology.olean"),
            base_modules="Math.Lattice,Math.Homology",
            chal_module="ChallengeManifold",
            chal_src_text=(
                "namespace Math.Manifold\n"
                "theorem markov_dim_ge4_undecidable_reduction\n"
                "    {GroupPres Manifold4 : Type}\n"
                "    (IsTriv : GroupPres -> Prop)\n"
                "    (Homeo : Manifold4 -> Prop)\n"
                "    (realize : GroupPres -> Manifold4)\n"
                "    (hNoGroupAlg : ¬ ∃ decG : GroupPres -> Bool, ∀ g, decG g = true ↔ IsTriv g)\n"
                "    (hFaithful : ∀ g, Homeo (realize g) ↔ IsTriv g) :\n"
                "    ¬ ∃ decM : Manifold4 -> Bool, ∀ m, decM m = true ↔ Homeo m := by\n"
                "  sorry\n"
                "\n"
                "theorem mdl_classification_dominance (overhead invBits triangBits m : Nat)\n"
                "    (hInv : invBits < triangBits)\n"
                "    (hAmort : overhead + m * invBits < m * triangBits) :\n"
                "    ∀ n, m ≤ n -> overhead + n * invBits < n * triangBits := by\n"
                "  sorry\n"
                "end Math.Manifold\n"
            ),
            tamper_old="overhead + n * invBits < n * triangBits",
            tamper_new="overhead + n * invBits ≤ n * triangBits",
            theorem_names=(
                "Math.Manifold.markov_dim_ge4_undecidable_reduction",
                "Math.Manifold.mdl_classification_dominance",
            ),
            forbidden_imports=("Math.Manifold", "Math.Theory"),
        )

        rep_complexity = run_isolated_module_replay(
            tdir=tdir,
            lean_bin=lean_bin,
            lean_path=lean_path,
            math_lean_dir=math_lean_dir,
            module_name="Math.Complexity",
            base_oleans=(
                "Algebra.olean",
                "Lattice.olean",
                "Homology.olean",
                "Manifold.olean",
                "Knot3D.olean",
                "LieAlgebra.olean",
            ),
            base_modules="Math.Algebra,Math.Lattice,Math.Homology,Math.Manifold,Math.Knot3D,Math.LieAlgebra",
            chal_module="ChallengeComplexity",
            chal_src_text=(
                "namespace Math.Complexity\n"
                "theorem strassen_7_beats_naive_8 (k : Nat) (hk : 1 ≤ k) :\n"
                "    (7 : Nat) ^ k < 8 ^ k := by\n"
                "  sorry\n"
                "end Math.Complexity\n"
            ),
            tamper_old="(7 : Nat) ^ k < 8 ^ k",
            tamper_new="(7 : Nat) ^ k ≤ 8 ^ k",
            theorem_names=("Math.Complexity.strassen_7_beats_naive_8",),
            forbidden_imports=("Math.Complexity", "Math.Theory"),
        )

        rep_proof_complexity = run_isolated_module_replay(
            tdir=tdir,
            lean_bin=lean_bin,
            lean_path=lean_path,
            math_lean_dir=math_lean_dir,
            module_name="Math.ProofComplexity",
            base_oleans=(
                "Algebra.olean",
                "Lattice.olean",
                "Homology.olean",
                "Manifold.olean",
                "Knot3D.olean",
                "LieAlgebra.olean",
                "Complexity.olean",
            ),
            base_modules="Math.Algebra,Math.Lattice,Math.Homology,Math.Manifold,Math.Knot3D,Math.LieAlgebra,Math.Complexity",
            chal_module="ChallengeProofComplexity",
            chal_src_text=(
                "namespace Math.ProofComplexity\n"
                "theorem shannon_counting_barrier (n L : Nat) (hbound : 2 ^ L - 1 < 2 ^ (2 ^ n))\n"
                "    (interp : List Bool → (Fin (2 ^ n) → Bool)) :\n"
                "    ∃ f : Fin (2 ^ n) → Bool, ∀ d : List Bool, d.length < L → interp d ≠ f := by\n"
                "  sorry\n"
                "end Math.ProofComplexity\n"
            ),
            tamper_old="2 ^ L - 1 < 2 ^ (2 ^ n)",
            tamper_new="2 ^ L - 1 ≤ 2 ^ (2 ^ n)",
            theorem_names=("Math.ProofComplexity.shannon_counting_barrier",),
            forbidden_imports=("Math.ProofComplexity", "Math.Theory"),
        )
        rep_combinatorics = run_isolated_module_replay(
            tdir=tdir,
            lean_bin=lean_bin,
            lean_path=lean_path,
            math_lean_dir=math_lean_dir,
            module_name="Math.Combinatorics",
            base_oleans=(
                "Algebra.olean",
                "Lattice.olean",
                "Homology.olean",
                "Manifold.olean",
                "Knot3D.olean",
                "LieAlgebra.olean",
                "Complexity.olean",
                "ProofComplexity.olean",
            ),
            base_modules="Math.Algebra,Math.Lattice,Math.Homology,Math.Manifold,Math.Knot3D,Math.LieAlgebra,Math.Complexity,Math.ProofComplexity",
            chal_module="ChallengeCombinatorics",
            chal_src_text=(
                "namespace Math.Combinatorics\n"
                "theorem conservative_field_no_shield_gain (w_up w_down w_ext w_net : Int)\n"
                "    (h_cons : w_up + w_down = 0)\n"
                "    (h_passive : w_ext = 0)\n"
                "    (h_bal : w_net = w_up + w_down + w_ext) :\n"
                "    ¬ (0 < w_net) := by\n"
                "  sorry\n"
                "end Math.Combinatorics\n"
            ),
            tamper_old="w_ext = 0",
            tamper_new="w_ext = 1",
            theorem_names=("Math.Combinatorics.conservative_field_no_shield_gain",),
            forbidden_imports=("Math.Combinatorics", "Math.Theory"),
        )
        rep_crypto = run_isolated_module_replay(
            tdir=tdir,
            lean_bin=lean_bin,
            lean_path=lean_path,
            math_lean_dir=math_lean_dir,
            module_name="Math.CryptoFoundations",
            base_oleans=(
                "Algebra.olean",
                "Lattice.olean",
                "Homology.olean",
                "Manifold.olean",
                "Knot3D.olean",
                "LieAlgebra.olean",
                "Complexity.olean",
                "ProofComplexity.olean",
                "Combinatorics.olean",
            ),
            base_modules="Math.Algebra,Math.Lattice,Math.Homology,Math.Manifold,Math.Knot3D,Math.LieAlgebra,Math.Complexity,Math.ProofComplexity,Math.Combinatorics",
            chal_module="ChallengeCryptoFoundations",
            chal_src_text=(
                "namespace Math.CryptoFoundations\n"
                "theorem rsa_inv_congruence (e d phi k : Nat) (hphi : 1 < phi) (hed : e * d = 1 + k * phi) :\n"
                "    (e * d) % phi = 1 := by\n"
                "  sorry\n"
                "\n"
                "theorem sponge_capacity_tradeoff (r1 c1 r2 c2 : Nat)\n"
                "    (h1 : r1 + c1 = 1600) (h2 : r2 + c2 = 1600) (hr : r1 < r2) :\n"
                "    c2 < c1 := by\n"
                "  sorry\n"
                "end Math.CryptoFoundations\n"
            ),
            tamper_old="c2 < c1",
            tamper_new="c2 ≤ c1",
            theorem_names=(
                "Math.CryptoFoundations.rsa_inv_congruence",
                "Math.CryptoFoundations.sponge_capacity_tradeoff",
            ),
            forbidden_imports=("Math.CryptoFoundations", "Math.Theory"),
        )
        rep_complexity_frontiers = run_isolated_module_replay(
            tdir=tdir,
            lean_bin=lean_bin,
            lean_path=lean_path,
            math_lean_dir=math_lean_dir,
            module_name="Math.ComplexityFrontiers",
            base_oleans=(
                "Algebra.olean",
                "Lattice.olean",
                "Homology.olean",
                "Manifold.olean",
                "Knot3D.olean",
                "LieAlgebra.olean",
                "Complexity.olean",
                "ProofComplexity.olean",
                "Combinatorics.olean",
                "CryptoFoundations.olean",
            ),
            base_modules="Math.Algebra,Math.Lattice,Math.Homology,Math.Manifold,Math.Knot3D,Math.LieAlgebra,Math.Complexity,Math.ProofComplexity,Math.Combinatorics,Math.CryptoFoundations",
            chal_module="ChallengeComplexityFrontiers",
            chal_src_text=(
                "namespace Math.ComplexityFrontiers\n"
                "theorem pow2_beats_cube (u : Nat) (hu : 10 ≤ u) : u * u * u < 2 ^ u := by\n"
                "  sorry\n"
                "end Math.ComplexityFrontiers\n"
            ),
            tamper_old="u * u * u < 2 ^ u",
            tamper_new="u * u * u ≤ 2 ^ u",
            theorem_names=("Math.ComplexityFrontiers.pow2_beats_cube",),
            forbidden_imports=("Math.ComplexityFrontiers", "Math.Theory"),
        )
        rep_millennium = run_isolated_module_replay(
            tdir=tdir,
            lean_bin=lean_bin,
            lean_path=lean_path,
            math_lean_dir=math_lean_dir,
            module_name="Math.MillenniumAndPrimes",
            base_oleans=(
                "Algebra.olean",
                "Lattice.olean",
                "Homology.olean",
                "Manifold.olean",
                "Knot3D.olean",
                "LieAlgebra.olean",
                "Complexity.olean",
                "ProofComplexity.olean",
                "Combinatorics.olean",
                "CryptoFoundations.olean",
                "ComplexityFrontiers.olean",
            ),
            base_modules="Math.Algebra,Math.Lattice,Math.Homology,Math.Manifold,Math.Knot3D,Math.LieAlgebra,Math.Complexity,Math.ProofComplexity,Math.Combinatorics,Math.CryptoFoundations,Math.ComplexityFrontiers",
            chal_module="ChallengeMillenniumAndPrimes",
            chal_src_text=(
                "namespace Math.MillenniumAndPrimes\n"
                "theorem ns_viscous_strict_dissipation (e0 e1 nu omegaSq : Int)\n"
                "    (hnu : 0 < nu) (hom : 0 < omegaSq) (hBal : e1 = e0 - nu * omegaSq) :\n"
                "    e1 < e0 := by\n"
                "  sorry\n"
                "end Math.MillenniumAndPrimes\n"
            ),
            tamper_old="e1 < e0",
            tamper_new="e1 ≤ e0",
            theorem_names=("Math.MillenniumAndPrimes.ns_viscous_strict_dissipation",),
            forbidden_imports=("Math.MillenniumAndPrimes", "Math.Theory"),
        )
        rep_finite_form = run_isolated_module_replay(
            tdir=tdir,
            lean_bin=lean_bin,
            lean_path=lean_path,
            math_lean_dir=math_lean_dir,
            module_name="Math.FiniteForm",
            base_oleans=(
                "Algebra.olean",
                "Lattice.olean",
                "Homology.olean",
                "Manifold.olean",
                "Knot3D.olean",
                "LieAlgebra.olean",
                "Complexity.olean",
                "ProofComplexity.olean",
                "Combinatorics.olean",
                "CryptoFoundations.olean",
                "ComplexityFrontiers.olean",
                "MillenniumAndPrimes.olean",
            ),
            base_modules="Math.Algebra,Math.Lattice,Math.Homology,Math.Manifold,Math.Knot3D,Math.LieAlgebra,Math.Complexity,Math.ProofComplexity,Math.Combinatorics,Math.CryptoFoundations,Math.ComplexityFrontiers,Math.MillenniumAndPrimes",
            chal_module="ChallengeFiniteForm",
            chal_src_text=(
                "import Math.ComplexityFrontiers\n"
                "namespace Math.FiniteForm\n"
                "open Math.ComplexityFrontiers\n"
                "theorem dotInt_comm {n : Nat} (u v : Fin n → Int) :\n"
                "    dotInt u v = dotInt v u := by\n"
                "  sorry\n"
                "end Math.FiniteForm\n"
            ),
            tamper_old="dotInt u v = dotInt v u",
            tamper_new="dotInt u v ≤ dotInt v u",
            theorem_names=("Math.FiniteForm.dotInt_comm",),
            forbidden_imports=("Math.FiniteForm", "Math.Theory"),
        )
        rep_additive_spectrum = run_isolated_module_replay(
            tdir=tdir,
            lean_bin=lean_bin,
            lean_path=lean_path,
            math_lean_dir=math_lean_dir,
            module_name="Math.AdditiveSpectrum",
            base_oleans=(
                "Algebra.olean",
                "Lattice.olean",
                "Homology.olean",
                "Manifold.olean",
                "Knot3D.olean",
                "LieAlgebra.olean",
                "Complexity.olean",
                "ProofComplexity.olean",
                "Combinatorics.olean",
                "CryptoFoundations.olean",
                "ComplexityFrontiers.olean",
                "MillenniumAndPrimes.olean",
            ),
            base_modules="Math.Algebra,Math.Lattice,Math.Homology,Math.Manifold,Math.Knot3D,Math.LieAlgebra,Math.Complexity,Math.ProofComplexity,Math.Combinatorics,Math.CryptoFoundations,Math.ComplexityFrontiers,Math.MillenniumAndPrimes",
            chal_module="ChallengeAdditiveSpectrum",
            chal_src_text=(
                "namespace Math.AdditiveSpectrum\n"
                "theorem walsh_butterfly_energy (x y : Int) :\n"
                "    (x + y) * (x + y) + (x - y) * (x - y) = 2 * (x * x + y * y) := by\n"
                "  sorry\n"
                "end Math.AdditiveSpectrum\n"
            ),
            tamper_old="= 2 * (x * x + y * y)",
            tamper_new="≤ 2 * (x * x + y * y)",
            theorem_names=("Math.AdditiveSpectrum.walsh_butterfly_energy",),
            forbidden_imports=("Math.AdditiveSpectrum", "Math.Theory"),
        )
        rep_boolean_complexity = run_isolated_module_replay(
            tdir=tdir,
            lean_bin=lean_bin,
            lean_path=lean_path,
            math_lean_dir=math_lean_dir,
            module_name="Math.BooleanComplexity",
            base_oleans=(
                "Algebra.olean",
                "Lattice.olean",
                "Homology.olean",
                "Manifold.olean",
                "Knot3D.olean",
                "LieAlgebra.olean",
                "Complexity.olean",
                "ProofComplexity.olean",
                "Combinatorics.olean",
                "CryptoFoundations.olean",
                "ComplexityFrontiers.olean",
                "MillenniumAndPrimes.olean",
                "AdditiveSpectrum.olean",
            ),
            base_modules="Math.Algebra,Math.Lattice,Math.Homology,Math.Manifold,Math.Knot3D,Math.LieAlgebra,Math.Complexity,Math.ProofComplexity,Math.Combinatorics,Math.CryptoFoundations,Math.ComplexityFrontiers,Math.MillenniumAndPrimes,Math.AdditiveSpectrum",
            chal_module="ChallengeBooleanComplexity",
            chal_src_text=(
                "import Math.AdditiveSpectrum\n"
                "namespace Math.BooleanComplexity\n"
                "open Math.AdditiveSpectrum\n"
                "theorem rothaus_dillon_C1_walsh_flat :\n"
                "    ∀ a : Fin 64, (walshCoeff 6 (signBoolFun 6 0x8777788878887888) a).natAbs = 8 := by\n"
                "  sorry\n"
                "end Math.BooleanComplexity\n"
            ),
            tamper_old="natAbs = 8",
            tamper_new="natAbs ≤ 8",
            theorem_names=("Math.BooleanComplexity.rothaus_dillon_C1_walsh_flat",),
            forbidden_imports=("Math.BooleanComplexity", "Math.Theory"),
        )
        rep_sbox_complexity = run_isolated_module_replay(
            tdir=tdir,
            lean_bin=lean_bin,
            lean_path=lean_path,
            math_lean_dir=math_lean_dir,
            module_name="Math.SboxComplexity",
            base_oleans=(),
            base_modules="Init",
            chal_module="ChallengeSboxComplexity",
            chal_src_text=(
                "namespace Math.SboxComplexity\n"
                "theorem present_4bit_sbox_mc4_init :\n"
                "    ∃ (gates : List (Nat × Nat)) (outMasks : List Nat),\n"
                "      gates.length = 4 ∧\n"
                "      outMasks.length = 4 ∧\n"
                "      (∀ x : Fin 16,\n"
                "        let xorMask := fun (ws : List Bool) (m : Nat) =>\n"
                "          (List.range ws.length).foldl\n"
                "            (fun acc i => if m.testBit i then xor acc (ws.getD i false) else acc) false\n"
                "        let ws := gates.foldl\n"
                "          (fun acc g => acc ++ [xorMask acc g.1 && xorMask acc g.2])\n"
                "          (true :: (List.range 4).map (fun i => x.val.testBit i))\n"
                "        outMasks.map (xorMask ws) =\n"
                "          ([0x659a, 0xa74c, 0x3687, 0xed9] : List Nat).map (fun t => t.testBit x.val)) := by\n"
                "  sorry\n"
                "end Math.SboxComplexity\n"
            ),
            tamper_old="gates.length = 4",
            tamper_new="gates.length = 3",
            theorem_names=("Math.SboxComplexity.present_4bit_sbox_mc4_init",),
            forbidden_imports=("Math.SboxComplexity", "Math.Theory"),
        )
        rep_extremal_witnesses = run_isolated_module_replay(
            tdir=tdir,
            lean_bin=lean_bin,
            lean_path=lean_path,
            math_lean_dir=math_lean_dir,
            module_name="Math.ExtremalWitnesses",
            base_oleans=(),
            base_modules="Init",
            chal_module="ChallengeExtremalWitnesses",
            chal_src_text=(
                "namespace Math.ExtremalWitnesses\n"
                "theorem schur_S5_ge_160_init :\n"
                "    ∃ col : Nat → Nat,\n"
                "      (∀ x : Nat, 1 ≤ x → x ≤ 160 → col x < 5) ∧\n"
                "      (∀ x y z : Nat, 1 ≤ x → 1 ≤ y → x + y = z → z ≤ 160 →\n"
                "        ¬ (col x = col y ∧ col y = col z)) := by\n"
                "  sorry\n"
                "end Math.ExtremalWitnesses\n"
            ),
            tamper_old="x ≤ 160",
            tamper_new="x ≤ 161",
            theorem_names=("Math.ExtremalWitnesses.schur_S5_ge_160_init",),
            forbidden_imports=("Math.ExtremalWitnesses", "Math.Theory"),
        )

    summary: Dict[str, Any] = {
        "module": "Math.Theory",
        "dead_fields": dead_fields,
        "unused_hyps": unused_hyps,
        "tree_nodes": total_tree_nodes,
        "dag_nodes": total_dag_nodes,
        "raw_src_bytes": raw_src_bytes,
        "olean_bytes": olean_bytes,
        "replays": [
            rep_manifold,
            rep_complexity,
            rep_proof_complexity,
            rep_combinatorics,
            rep_crypto,
            rep_complexity_frontiers,
            rep_millennium,
            rep_finite_form,
            rep_additive_spectrum,
            rep_boolean_complexity,
            rep_sbox_complexity,
            rep_extremal_witnesses,
        ],
    }
    out_path = MATH_ROOT / "build" / "math_mdl_distill.json"
    out_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")

    print(
        f"[MATH-Distill] PASS | dead_fields=0 unused_hyps=0 | .olean={olean_bytes}B | "
        f"tree={summary['tree_nodes']} -> dag={summary['dag_nodes']}"
    )
    for rep in summary["replays"]:
        print(
            f"  {rep['module']:<16} json={rep['dag_json_bytes']:>6}B lzma9={rep['lzma9_bytes']:>5}B "
            f"gz9={rep['gzip9_bytes']:>5}B -> .infp v2={rep['infp_v2_bytes']:>5}B "
            f"(SHA256={rep['sha256'][:12]}..)"
        )
        print(f"    {rep['verify_dag']}")
        print(f"    {rep['verify_contract']} | Tamper REJECTED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
