#!/usr/bin/env python3
"""
MATH v0.1.0 — INFO v1.1 Lean Proof-DAG Distillation, .infp v2 Codec & Isolated Replay
=====================================================================================
Bridges `MATH` and `INFO` (`../INFO`):
  1. Audits the complete 4-layer `Math.Theory` tower via `info_lean_distill.py`:
     - enforces `dead_fields == 0` and `unused_hyps == 0`;
     - measures Proof Tree -> DAG sharing factor and Ring-0 `INFO_LANG_LEAN_EXPR` MDL;
     - measures Dual-Layer `L_source x L_kernel` compactness.
  2. Packs `Math.Manifold`'s hash-consed kernel Proof-DAG into `.infp v2`,
     decompresses via zero-heap `INFO/build/info_decomp` verifying 100% SHA-256 identity,
     and confirms `.infp v2` strictly beats `gzip -9` and `lzma -9`.
  3. Runs BOTH:
     - `verify-dag` of decoded `Math.Manifold` with `Math/Manifold.olean` physically absent
       (against isolated `Math.Lattice,Math.Homology` only);
     - `verify-contract` against an isolated `ChallengeMath.lean` (`0 imports` of
       `Math.Manifold`, `sorry` bodies, zero `attribute [simp]`/`set_option`), plus a
       negative tamper rejection test (`< -> <=`) verifying TCB soundness.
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
from typing import Any, Dict, List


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

    # 1. Full MATH tower audit via INFO proof-DAG distiller
    distill_res = distill_module(
        module="Math.Theory",
        prefix="Math",
        lean_path=lean_path,
        targets=None,
        source_files=src_files,
        olean_bytes=olean_bytes,
    )
    dead_fields = list(distill_res.get("dead_fields", []))
    unused_hyps = list(distill_res.get("unused_hyps", []))
    assert len(dead_fields) == 0, f"Dead struct fields found: {dead_fields}"
    assert len(unused_hyps) == 0, f"Unused hypotheses found: {unused_hyps}"

    # 2. Export Math.Manifold kernel Proof-DAG -> .infp v2 -> info_decomp -> SHA-256 + isolated replay
    with tempfile.TemporaryDirectory(prefix="math_mdl_distill_") as td:
        tdir = Path(td)
        dag_json = tdir / "Math.Manifold.dag.json"
        infp_path = tdir / "Math.Manifold.infp"
        dec_json = tdir / "Math.Manifold.decoded.json"

        env_exp = dict(os.environ)
        env_exp["LEAN_PATH"] = lean_path
        r_exp = subprocess.run(
            [
                str(lean_bin),
                "--run",
                str(EXPORTER),
                "export-dag",
                "--with-internal-deps",
                "Math.Manifold",
                "Math.Manifold",
                str(dag_json),
                lean_path,
            ],
            cwd=str(INFO_ROOT),
            env=env_exp,
            capture_output=True,
            text=True,
            check=False,
        )
        assert r_exp.returncode == 0, f"export-dag failed:\n{r_exp.stderr}\n{r_exp.stdout}"

        dag = json.loads(dag_json.read_text(encoding="utf-8"))
        raw_dag_bytes = len(dag_json.read_bytes())
        orig_sha = canonical_dag_sha256(dag).hex()
        gz_bytes = len(gzip.compress(dag_json.read_bytes(), compresslevel=9))
        lzma_bytes = len(lzma.compress(dag_json.read_bytes(), preset=9))

        m2 = pack_dag_to_infp(dag, infp_path, INFO_BIN, raw_dag_bytes, version=INFP_VERSION_2)
        dec_dag, dec_sha = unpack_infp_to_dag(infp_path, DECOMP_BIN)
        assert dec_sha == orig_sha, "SHA-256 mismatch after .infp v2 decode"
        assert dec_dag["stats"] == dag["stats"]
        infp_bytes = int(m2["infp_bytes"])
        assert infp_bytes < lzma_bytes < gz_bytes < raw_dag_bytes, (
            f".infp v2 ({infp_bytes}B) did not beat lzma9 ({lzma_bytes}B) < gz9 ({gz_bytes}B)"
        )
        dec_json.write_bytes(canonical_dag_bytes(dec_dag))

        # 3a. Isolated verify-dag (Math/Manifold.olean physically ABSENT!)
        iso_lean = tdir / "iso_lean"
        (iso_lean / "Math").mkdir(parents=True, exist_ok=True)
        for base_name in ("Algebra.olean", "Lattice.olean", "Homology.olean"):
            shutil.copy2(math_lean_dir / "Math" / base_name, iso_lean / "Math" / base_name)
        assert not (iso_lean / "Math" / "Manifold.olean").exists()

        env_iso = dict(os.environ)
        env_iso["LEAN_PATH"] = str(iso_lean)
        r_vdag = subprocess.run(
            [
                str(lean_bin),
                "--run",
                str(EXPORTER),
                "verify-dag",
                str(dec_json),
                "Math.Lattice,Math.Homology",
                str(iso_lean),
            ],
            cwd=str(INFO_ROOT),
            env=env_iso,
            capture_output=True,
            text=True,
            check=False,
        )
        assert r_vdag.returncode == 0 and "KERNEL PASS" in r_vdag.stdout, (
            f"verify-dag failed:\n{r_vdag.stdout}\n{r_vdag.stderr}"
        )

        # 3b. Isolated Challenge verify-contract + tamper rejection test
        chal_dir = tdir / "challenge"
        chal_dir.mkdir(parents=True, exist_ok=True)
        chal_src = chal_dir / "ChallengeMath.lean"
        chal_src.write_text(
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
            "end Math.Manifold\n",
            encoding="utf-8",
        )
        c_ok = subprocess.run(
            [str(lean_bin), f"--root={chal_dir}", "-o", str(chal_dir / "ChallengeMath.olean"), str(chal_src)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert c_ok.returncode == 0, c_ok.stderr

        contract_ok = tdir / "contract_ok.json"
        contract_ok.write_text(
            json.dumps(
                {
                    "challenge_module": "ChallengeMath",
                    "theorem_names": [
                        "Math.Manifold.markov_dim_ge4_undecidable_reduction",
                        "Math.Manifold.mdl_classification_dominance",
                    ],
                    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                    "forbidden_imports": ["Math.Manifold", "Math.Theory"],
                }
            ),
            encoding="utf-8",
        )
        res_contract = verify_infp_contract(
            infp_path=infp_path,
            contract_path=contract_ok,
            base_modules="Math.Lattice,Math.Homology",
            search_paths=[str(iso_lean), str(chal_dir)],
            challenge_source=chal_src,
            decomp_bin=DECOMP_BIN,
            lean_bin=lean_bin,
        )
        assert "CONTRACT PASS" in res_contract["output"], res_contract

        # Negative test: weaken `<` to `<=` in Challenge statement -> must fail!
        bad_src = chal_dir / "ChallengeBad.lean"
        bad_src.write_text(
            chal_src.read_text(encoding="utf-8").replace(
                "overhead + n * invBits < n * triangBits",
                "overhead + n * invBits ≤ n * triangBits",
            ),
            encoding="utf-8",
        )
        c_bad = subprocess.run(
            [str(lean_bin), f"--root={chal_dir}", "-o", str(chal_dir / "ChallengeBad.olean"), str(bad_src)],
            capture_output=True,
            text=True,
            check=False,
        )
        assert c_bad.returncode == 0, c_bad.stderr
        contract_bad = tdir / "contract_bad.json"
        contract_bad.write_text(
            json.dumps(
                {
                    "challenge_module": "ChallengeBad",
                    "theorem_names": [
                        "Math.Manifold.markov_dim_ge4_undecidable_reduction",
                        "Math.Manifold.mdl_classification_dominance",
                    ],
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
                base_modules="Math.Lattice,Math.Homology",
                search_paths=[str(iso_lean), str(chal_dir)],
                challenge_source=bad_src,
                decomp_bin=DECOMP_BIN,
                lean_bin=lean_bin,
            )
        except RuntimeError:
            tamper_rejected = True
        assert tamper_rejected, "Tampered Challenge statement (< -> <=) was not rejected!"

    src_info = distill_res.get("source_mdl", {})
    summary: Dict[str, Any] = {
        "module": "Math.Theory",
        "decls_live": distill_res.get("live_decls"),
        "decls_dead": distill_res.get("dead_decls_count"),
        "dead_fields": dead_fields,
        "unused_hyps": unused_hyps,
        "tree_nodes": distill_res.get("total_tree_nodes"),
        "dag_nodes": distill_res.get("total_dag_nodes"),
        "raw_src_bytes": raw_src_bytes,
        "olean_bytes": olean_bytes,
        "manifold_dag_json_bytes": raw_dag_bytes,
        "manifold_gzip9_bytes": gz_bytes,
        "manifold_lzma9_bytes": lzma_bytes,
        "manifold_infp_v2_bytes": infp_bytes,
        "manifold_sha256": orig_sha,
        "hot_macros": m2.get("hot_macro_count"),
        "verify_dag": r_vdag.stdout.strip(),
        "verify_contract": res_contract["output"],
        "source_mdl": src_info,
    }
    out_path = MATH_ROOT / "build" / "math_mdl_distill.json"
    out_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")

    print(
        f"[MATH-Distill] PASS | dead_fields=0 unused_hyps=0 | .olean={olean_bytes}B "
        f"| Math.Manifold: json={raw_dag_bytes}B lzma9={lzma_bytes}B gz9={gz_bytes}B -> "
        f".infp v2={infp_bytes}B (SHA256={orig_sha[:12]}..)"
    )
    print(f"  {r_vdag.stdout.strip()}")
    print(f"  {res_contract['output']} | Tamper (< -> <=) REJECTED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
