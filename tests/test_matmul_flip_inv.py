#!/usr/bin/env python3
"""End-to-end verification of Track 2B (Matrix Multiplication Flip-Graph + Adelic Hensel Lift)."""
from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

MATH_ROOT = Path(__file__).resolve().parent.parent
FLOW_ROOT = MATH_ROOT.parent / "FLOW"
SRC_PATH = MATH_ROOT / "tools" / "matmul_flip_inv.c"
BIN_PATH = MATH_ROOT / "build" / "matmul_flip_inv"
LEAN_FILE = MATH_ROOT / "Math" / "MatmulTensorCert.lean"
LEAN_OLEAN = MATH_ROOT / "build" / "lean" / "Math" / "MatmulTensorCert.olean"


def _find_bin(name: str, fallback: Path) -> str:
    found = subprocess.run(["which", name], capture_output=True, text=True, check=False)
    if found.returncode == 0 and found.stdout.strip():
        return found.stdout.strip()
    return str(fallback)


def _verify_tensor_exact(
    m: int,
    n: int,
    p: int,
    u: list[list[int]],
    v: list[list[int]],
    w: list[list[int]],
    mod: int | None = None,
) -> None:
    rank = len(u)
    assert len(v) == rank and len(w) == rank
    na, nb, nc = m * n, n * p, m * p
    for row in u:
        assert len(row) == na
    for row in v:
        assert len(row) == nb
    for row in w:
        assert len(row) == nc

    for a in range(na):
        i, k1 = divmod(a, n)
        for b in range(nb):
            k2, j1 = divmod(b, p)
            active = [r for r in range(rank) if u[r][a] != 0 and v[r][b] != 0]
            for c in range(nc):
                i2, j2 = divmod(c, p)
                target = 1 if (i == i2 and k1 == k2 and j1 == j2) else 0
                acc = sum(u[r][a] * v[r][b] * w[r][c] for r in active)
                if mod is not None:
                    acc %= mod
                    target %= mod
                assert acc == target, f"({a},{b},{c}): got {acc}, expected {target} (mod={mod})"


class MatmulFlipInvTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        (MATH_ROOT / "build").mkdir(parents=True, exist_ok=True)
        comp = subprocess.run(
            [
                "clang",
                "-std=c17",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                f"-I{MATH_ROOT / 'include'}",
                f"-I{FLOW_ROOT / 'core'}",
                f"-I{FLOW_ROOT / 'sdk'}",
                str(SRC_PATH),
                "-o",
                str(BIN_PATH),
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        assert comp.returncode == 0, f"clang failed:\n{comp.stderr}"

    def test_f2_schemes_adelic_lifts_and_ablation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            report_path = Path(td) / "matmul_flip_report.json"
            run = subprocess.run(
                [str(BIN_PATH), "--ablate-unguided", "--emit-json", str(report_path)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(run.returncode, 0, f"matmul_flip_inv failed:\n{run.stdout}\n{run.stderr}")
            data = json.loads(report_path.read_text(encoding="utf-8"))

        f2 = data["f2_schemes"]
        zl = data["z_lifts"]
        ung = data["unguided_ablation"]

        self.assertEqual(f2["2x2x2"]["rank"], 7)
        self.assertEqual(f2["2x3x3"]["rank"], 15)
        self.assertEqual(f2["3x3x3"]["rank"], 23)
        self.assertLessEqual(f2["3x4x4"]["rank"], 48)
        self.assertLessEqual(f2["3x4x5"]["rank"], 58)
        self.assertLessEqual(f2["4x4x4"]["rank"], 49)

        for name, scheme in f2.items():
            self.assertTrue(scheme["exact_f2"], f"{name}: exact_f2 false")
            m, n, p = scheme["shape"]
            _verify_tensor_exact(m, n, p, scheme["u"], scheme["v"], scheme["w"], mod=2)

        for name in ("2x2x2", "2x3x3", "3x3x3"):
            self.assertIn(name, zl)
            zscheme = zl[name]
            self.assertEqual(zscheme["rank"], f2[name]["rank"])
            self.assertEqual(zscheme["max_abs"], 1)
            m, n, p = zscheme["shape"]
            _verify_tensor_exact(m, n, p, zscheme["u"], zscheme["v"], zscheme["w"], mod=None)
            for prime in (2, 3, 5, 7):
                _verify_tensor_exact(m, n, p, zscheme["u"], zscheme["v"], zscheme["w"], mod=prime)

        # Verify guided + CEGAR pruning outperforms unguided random walk on nontrivial targets
        self.assertGreater(ung["2x2x2"]["flips_to_best"], f2["2x2x2"]["flips_to_best"])
        self.assertLess(f2["3x3x3"]["rank"], ung["3x3x3"]["rank"])
        self.assertLess(f2["3x4x5"]["rank"], ung["3x4x5"]["rank"])

    def test_lean_tensor_certificate_soundness(self) -> None:
        import re
        lean_src = LEAN_FILE.read_text(encoding="utf-8")
        no_block = re.sub(r"/-.*?-/", "", lean_src, flags=re.S)
        no_comments = re.sub(r"--[^\n]*", "", no_block)
        for forbidden in ("sorry", "axiom", "native_decide"):
            self.assertIsNone(re.search(rf"\b{forbidden}\b", no_comments), f"Found {forbidden}")

        lean_bin = _find_bin("lean", Path.home() / ".elan" / "bin" / "lean")
        checker_bin = _find_bin("leanchecker", Path.home() / ".elan" / "bin" / "leanchecker")
        LEAN_OLEAN.parent.mkdir(parents=True, exist_ok=True)

        res_lean = subprocess.run(
            [lean_bin, "-DwarningAsError=true", "-R", str(MATH_ROOT), "-o", str(LEAN_OLEAN), str(LEAN_FILE)],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(res_lean.returncode, 0, f"lean failed:\n{res_lean.stdout}\n{res_lean.stderr}")

        env = dict(os.environ)
        env["LEAN_PATH"] = str(MATH_ROOT / "build" / "lean")
        res_chk = subprocess.run(
            [checker_bin, "Math.MatmulTensorCert"],
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(res_chk.returncode, 0, f"leanchecker failed:\n{res_chk.stdout}\n{res_chk.stderr}")


if __name__ == "__main__":
    suite = unittest.main(verbosity=2, exit=False)
    sys.exit(0 if suite.result.wasSuccessful() else 1)
