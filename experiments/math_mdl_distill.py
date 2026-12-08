#!/usr/bin/env python3
"""Minimal MATH MDL distillation & .infp v2 isolated contract regression check."""

from __future__ import annotations

import json
import lzma
import os
import subprocess
import sys
import tempfile
from pathlib import Path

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
    assert INFO_BIN.is_file(), f"Missing {INFO_BIN}"
    assert DECOMP_BIN.is_file(), f"Missing {DECOMP_BIN}"
    assert EXPORTER.is_file(), f"Missing {EXPORTER}"

    lean_bin = find_lean_bin()
    math_lean_dir = MATH_ROOT / "build" / "lean"
    flow_lean_dir = FLOW_ROOT / "build" / "lean"
    lean_path = f"{math_lean_dir}:{flow_lean_dir}"

    # 1. Dead-field / unused-hypothesis audit on Math.Combinatorics (covers Math prefix)
    dres = distill_module(
        module="Math.Combinatorics",
        prefix="Math",
        lean_path=lean_path,
        targets=None,
    )
    assert len(dres.get("dead_fields", [])) == 0, f"Dead fields: {dres['dead_fields']}"
    assert len(dres.get("unused_hyps", [])) == 0, f"Unused hyps: {dres['unused_hyps']}"

    # 2. Representative .infp v2 isolated verify-dag + Challenge verify-contract + tamper reject
    module_name = "Math.ExtremalWitnesses"
    chal_text = (
        "namespace Math.ExtremalWitnesses\n"
        "theorem schur_S5_ge_160_init :\n"
        "    ∃ col : Nat → Nat,\n"
        "      (∀ x : Nat, 1 ≤ x → x ≤ 160 → col x < 5) ∧\n"
        "      (∀ x y z : Nat, 1 ≤ x → 1 ≤ y → x + y = z → z ≤ 160 →\n"
        "        ¬ (col x = col y ∧ col y = col z)) := by\n"
        "  sorry\n"
        "end Math.ExtremalWitnesses\n"
    )
    with tempfile.TemporaryDirectory(prefix="math_mdl_reg_") as td:
        tdir = Path(td)
        dag_json = tdir / "ext.dag.json"
        infp_path = tdir / "ext.infp"
        dec_json = tdir / "ext.decoded.json"

        env_exp = dict(os.environ)
        env_exp["LEAN_PATH"] = lean_path
        subprocess.run(
            [
                str(lean_bin), "--run", str(EXPORTER), "export-dag", "--with-internal-deps",
                module_name, module_name, str(dag_json), lean_path,
            ],
            cwd=str(INFO_ROOT),
            env=env_exp,
            check=True,
            stdout=subprocess.DEVNULL,
        )
        dag = json.loads(dag_json.read_text(encoding="utf-8"))
        orig_sha = canonical_dag_sha256(dag).hex()
        lzma_bytes = len(lzma.compress(dag_json.read_bytes(), preset=9))
        m2 = pack_dag_to_infp(dag, infp_path, INFO_BIN, len(dag_json.read_bytes()), version=INFP_VERSION_2)
        dec_dag, dec_sha = unpack_infp_to_dag(infp_path, DECOMP_BIN)
        assert dec_sha == orig_sha and dec_dag["stats"] == dag["stats"]
        assert int(m2["infp_bytes"]) < lzma_bytes
        dec_json.write_bytes(canonical_dag_bytes(dec_dag))

        iso_lean = tdir / "iso"
        (iso_lean / "Math").mkdir(parents=True, exist_ok=True)
        r_vdag = subprocess.run(
            [str(lean_bin), "--run", str(EXPORTER), "verify-dag", str(dec_json), "Init", str(iso_lean)],
            cwd=str(INFO_ROOT),
            env=dict(os.environ, LEAN_PATH=str(iso_lean)),
            capture_output=True,
            text=True,
            check=False,
        )
        assert r_vdag.returncode == 0 and "KERNEL PASS" in r_vdag.stdout, (
            f"verify-dag failed:\n{r_vdag.stdout}\n{r_vdag.stderr}"
        )

        chal_dir = tdir / "chal"
        chal_dir.mkdir(parents=True, exist_ok=True)
        env_chal = dict(os.environ, LEAN_PATH=f"{chal_dir}:{iso_lean}")
        chal_src = chal_dir / "ChallengeExt.lean"
        chal_src.write_text(chal_text, encoding="utf-8")
        subprocess.run(
            [str(lean_bin), f"--root={chal_dir}", "-o", str(chal_dir / "ChallengeExt.olean"), str(chal_src)],
            env=env_chal,
            check=True,
        )
        c_ok = tdir / "c_ok.json"
        c_ok.write_text(
            json.dumps({
                "challenge_module": "ChallengeExt",
                "theorem_names": ["Math.ExtremalWitnesses.schur_S5_ge_160_init"],
                "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                "forbidden_imports": ["Math.ExtremalWitnesses", "Math.Theory"],
            }),
            encoding="utf-8",
        )
        res = verify_infp_contract(
            infp_path=infp_path,
            contract_path=c_ok,
            base_modules="Init",
            search_paths=[str(iso_lean), str(chal_dir)],
            challenge_source=chal_src,
            decomp_bin=DECOMP_BIN,
            lean_bin=lean_bin,
        )
        assert "CONTRACT PASS" in res["output"]

        bad_src = chal_dir / "ChallengeExtBad.lean"
        bad_src.write_text(chal_text.replace("x ≤ 160", "x ≤ 161"), encoding="utf-8")
        subprocess.run(
            [str(lean_bin), f"--root={chal_dir}", "-o", str(chal_dir / "ChallengeExtBad.olean"), str(bad_src)],
            env=env_chal,
            check=True,
        )
        c_bad = tdir / "c_bad.json"
        c_bad.write_text(
            json.dumps({
                "challenge_module": "ChallengeExtBad",
                "theorem_names": ["Math.ExtremalWitnesses.schur_S5_ge_160_init"],
                "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
            }),
            encoding="utf-8",
        )
        rejected = False
        try:
            verify_infp_contract(
                infp_path=infp_path,
                contract_path=c_bad,
                base_modules="Init",
                search_paths=[str(iso_lean), str(chal_dir)],
                challenge_source=bad_src,
                decomp_bin=DECOMP_BIN,
                lean_bin=lean_bin,
            )
        except RuntimeError:
            rejected = True
        assert rejected, "Tampered Challenge was not rejected!"

    print(
        f"[MATH-Distill] PASS | dead_fields=0 unused_hyps=0 | {module_name} "
        f".infp_v2={m2['infp_bytes']}B < lzma9={lzma_bytes}B | CONTRACT PASS | Tamper REJECTED"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
