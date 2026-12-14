#!/usr/bin/env python3
"""
Track 2C Verification Suite: Spectral Fourier Inversion & Moment-Minimizer
===========================================================================
1. Compiles `MATH/tools/spectral_ramsey_inv.c` with `-O3 -std=c17 -Wall -Wextra -Werror`.
2. Runs `spectral_ramsey_inv --ablate-unguided --emit-json MATH/build/spectral_ramsey_witnesses.json`.
3. Independently verifies every discovered witness via brute-force clique/Schur/3-AP checks
   and independent DFT Parseval moment checks.
4. Verifies guided Spectral+CEGAR vs. unguided random local search ablation gains.
5. Verifies `MATH/Math/SpectralRamseyCert.lean` matches the discovered witnesses, has zero
   sorry/axiom/native_decide/local-imports/personal-paths, compiles under
   `lean -DwarningAsError=true`, and passes `leanchecker Math.SpectralRamseyCert`.
"""

from __future__ import annotations

import cmath
import json
import math
import os
import pathlib
import re
import shutil
import subprocess
import sys
import time
from typing import Dict, List, Tuple

MATH_ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC_C = MATH_ROOT / "tools" / "spectral_ramsey_inv.c"
BIN_C = MATH_ROOT / "build" / "spectral_ramsey_inv"
JSON_OUT = MATH_ROOT / "build" / "spectral_ramsey_witnesses.json"
LEAN_SRC = MATH_ROOT / "Math" / "SpectralRamseyCert.lean"
LEAN_OLEAN = MATH_ROOT / "build" / "lean" / "Math" / "SpectralRamseyCert.olean"


def run_cmd(cmd: List[str], env: Dict[str, str] | None = None, timeout_s: float = 180.0) -> subprocess.CompletedProcess:
    proc = subprocess.run(
        cmd,
        cwd=str(MATH_ROOT.parent),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        timeout=timeout_s,
    )
    if proc.returncode != 0:
        raise AssertionError(
            f"Command failed ({proc.returncode}): {' '.join(cmd)}\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc


def circ_to_adj(n: int, circ_col: List[int], k: int) -> List[List[int]]:
    assert len(circ_col) == n // 2
    row0 = [0] * k
    for d in range(1, n // 2 + 1):
        c = circ_col[d - 1]
        assert 0 <= c < k
        row0[c] |= 1 << d
        if 2 * d != n:
            row0[c] |= 1 << (n - d)
    mask = (1 << n) - 1
    return [[((r << u) | (r >> (n - u))) & mask for u in range(n)] for r in row0]


def has_clique(mat: List[int], cands: int, need: int) -> bool:
    if need == 0:
        return True
    if cands.bit_count() < need:
        return False
    while cands:
        lsb = cands & -cands
        v = lsb.bit_length() - 1
        cands ^= lsb
        if has_clique(mat, cands & mat[v], need - 1):
            return True
    return False


def verify_graph_2col(n: int, adj: List[int], r: int, s: int) -> Tuple[bool, int, int]:
    assert len(adj) == n
    for u in range(n):
        assert not ((adj[u] >> u) & 1), f"self-loop at {u}"
        for v in range(u + 1, n):
            assert ((adj[u] >> v) & 1) == ((adj[v] >> u) & 1), f"asymmetry at ({u},{v})"
    nadj = [((1 << n) - 1) ^ (1 << u) ^ adj[u] for u in range(n)]
    has_kr = any(has_clique(adj, adj[u] & ~((1 << (u + 1)) - 1), r - 1) for u in range(n))
    has_is = any(has_clique(nadj, nadj[u] & ~((1 << (u + 1)) - 1), s - 1) for u in range(n))
    return (not has_kr and not has_is), int(has_kr), int(has_is)


def verify_kcol_ramsey(n: int, mats: List[List[int]], ks: List[int]) -> bool:
    k = len(ks)
    for u in range(n):
        for c in range(k):
            assert not ((mats[c][u] >> u) & 1)
        for v in range(u + 1, n):
            cnt = sum((mats[c][u] >> v) & 1 for c in range(k))
            assert cnt == 1, f"edge ({u},{v}) colored {cnt} times"
            for c in range(k):
                assert ((mats[c][u] >> v) & 1) == ((mats[c][v] >> u) & 1)
    for c, clique_sz in enumerate(ks):
        if any(has_clique(mats[c], mats[c][u] & ~((1 << (u + 1)) - 1), clique_sz - 1) for u in range(n)):
            return False
    return True


def verify_additive_and_dft(n: int, k: int, mode: int, col: List[int]) -> None:
    assert len(col) == n
    assert all(0 <= c < k for c in col)
    if mode == 0:
        for x in range(1, n + 1):
            for y in range(x, n - x + 1):
                assert not (col[x - 1] == col[y - 1] == col[x + y - 1]), f"Schur ({x},{y},{x+y})"
    elif mode == 1:
        for x in range(1, n + 1):
            for y in range(x + 1, n - x + 1):
                assert not (col[x - 1] == col[y - 1] == col[x + y - 1]), f"WeakSchur ({x},{y},{x+y})"
    elif mode == 2:
        for x in range(1, n + 1):
            for d in range(1, (n - x) // 2 + 1):
                assert not (col[x - 1] == col[x + d - 1] == col[x + 2 * d - 1]), f"3AP ({x},{x+d},{x+2*d})"
    else:
        raise AssertionError(f"Unknown additive mode {mode}")

    # Independent Parseval cubic DFT moment verification over Z_M (M = 2n + 1)
    m_cyc = 2 * n + 1
    if mode in (0, 2):
        total_m3 = 0.0
        for c in range(k):
            xs = [x for x in range(1, n + 1) if col[x - 1] == c]
            ahat = [
                sum(cmath.exp(-2j * math.pi * xi * x / m_cyc) for x in xs)
                for xi in range(m_cyc)
            ]
            if mode == 0:
                val = sum((ahat[xi] ** 2 * ahat[xi].conjugate()).real for xi in range(m_cyc)) / m_cyc
            else:
                val = (
                    sum((ahat[xi] ** 2 * ahat[(2 * xi) % m_cyc].conjugate()).real for xi in range(m_cyc))
                    / m_cyc
                    - len(xs)
                ) * 0.5
            assert abs(val) < 1e-6, f"Nonzero Parseval cubic moment {val} for mode={mode} color={c}"
            total_m3 += val
        assert abs(total_m3) < 1e-6


def pack_add_mask(col: List[int], bits_per: int) -> int:
    m = 0
    for idx, c in enumerate(col, start=1):
        m |= c << (bits_per * idx)
    return m


def circ_pal(w: Dict) -> List[int]:
    n = w["n"]
    cc = w["circ_col"]
    pal = [0] * n
    for d in range(1, n // 2 + 1):
        pal[d] = cc[d - 1]
        pal[n - d] = cc[d - 1]
    return pal


def main() -> int:
    t_start = time.time()
    (MATH_ROOT / "build").mkdir(parents=True, exist_ok=True)
    LEAN_OLEAN.parent.mkdir(parents=True, exist_ok=True)

    # 0. Static hygiene check: zero personal home paths in owned source/test/lean files
    bad_prefix = "/" + "Users/"
    for p in (SRC_C, pathlib.Path(__file__).resolve(), LEAN_SRC):
        txt = p.read_text()
        assert bad_prefix not in txt, f"Found forbidden personal path in {p}"

    # 1. Compile C17 engine
    run_cmd([
        "cc", "-O3", "-std=c17", "-Wall", "-Wextra", "-Werror",
        str(SRC_C), "-lm", "-o", str(BIN_C),
    ])

    # 2. Auditor NSW/UB gate if available
    auditor = shutil.which("auditor")
    if auditor:
        res_bug = run_cmd([auditor, "bug", "--check-nsw", "--strict", str(SRC_C)])
        print(res_bug.stdout.strip())

    # 3. Execute C17 spectral inversion + ablation
    t_run = time.time()
    res_inv = run_cmd([str(BIN_C), "--ablate-unguided", "--emit-json", str(JSON_OUT)])
    dt_inv = time.time() - t_run
    print(res_inv.stdout.strip())
    assert dt_inv <= 45.0, f"Solver exceeded 45s budget: {dt_inv:.2f}s"

    data = json.loads(JSON_OUT.read_text())
    witnesses = data["witnesses"]
    ablation = data["ablation"]
    assert len(witnesses) == 12, f"Expected 12 witnesses, got {len(witnesses)}"
    assert len(ablation) == 6, f"Expected 6 ablation rows, got {len(ablation)}"

    # 4. Independent Python brute-force & DFT verification of all 12 witnesses
    wmap: Dict[str, Dict] = {}
    for w in witnesses:
        wmap[w["name"]] = w
        assert w["solved"] is True and w["conflicts"] == 0, f"Unsolved witness: {w}"
        if w["kind"] == "graph":
            ok, hk, hi = verify_graph_2col(w["n"], w["adj"], w["ks"][0], w["ks"][1])
            assert ok, f"Graph check failed for {w['name']}: k={hk}, i={hi}"
        elif w["kind"] == "circ":
            mats = circ_to_adj(w["n"], w["circ_col"], w["k"])
            assert verify_kcol_ramsey(w["n"], mats, w["ks"]), f"Circulant check failed for {w['name']}"
        elif w["kind"] == "add":
            verify_additive_and_dft(w["n"], w["k"], w["mode"], w["add_col"])
        else:
            raise AssertionError(f"Unknown witness kind: {w['kind']}")
    print("[PY-CHECK] All 12 witnesses independently brute-force & DFT verified (0 conflicts).")

    # 5. Verify guided vs unguided ablation improvements
    for row in ablation:
        assert row["guided_solved"] is True and row["guided_conflicts"] == 0, row
        if row["unguided_solved"]:
            assert row["guided_evals"] < row["unguided_evals"], f"Guided not faster on {row['name']}: {row}"
        else:
            assert row["guided_conflicts"] < row["unguided_conflicts"], f"Guided not lower conflicts on {row['name']}: {row}"
    print("[ABLATION] Guided Spectral+CEGAR outperformed unguided random search across all 6 benchmarks.")

    # 6. Verify Lean certificate integrity, witness alignment, compilation & leanchecker
    lean_txt = LEAN_SRC.read_text()
    assert bad_prefix not in lean_txt, f"Forbidden personal path in {LEAN_SRC}"
    lean_code = re.sub(r"/-.*?-/", "", lean_txt, flags=re.S)
    lean_code = re.sub(r"--[^\n]*", "", lean_code)
    for bad in ("sorry", "axiom", "native_decide"):
        assert re.search(rf"\b{bad}\b", lean_code) is None, f"Forbidden token {bad!r} in {LEAN_SRC}"
    assert "import Math." not in lean_code, f"Forbidden local Math import in {LEAN_SRC}"

    def parse_lean_list(sym: str) -> List[int]:
        m = re.search(rf"def {sym}\s*:\s*List Nat\s*:=\s*\[([^\]]+)\]", lean_txt)
        assert m is not None, f"Missing {sym} in {LEAN_SRC}"
        return [int(x.strip()) for x in m.group(1).split(",")]

    def parse_lean_nat(sym: str) -> int:
        m = re.search(rf"def {sym}\s*:\s*Nat\s*:=\s*(\d+)", lean_txt)
        assert m is not None, f"Missing {sym} in {LEAN_SRC}"
        return int(m.group(1))

    assert parse_lean_list("r42Rows") == wmap["R(5,5)>=43"]["adj"]
    assert parse_lean_list("r79Pal") == circ_pal(wmap["R(3,3,3,4)>=80"])
    assert parse_lean_list("r24Rows") == circ_to_adj(24, wmap["R(4,5)>=25"]["circ_col"], 2)[0]
    assert parse_lean_list("r29Pal") == circ_pal(wmap["R(3,3,4)>=30"])
    assert parse_lean_list("r33Rows") == circ_to_adj(33, wmap["R(4,6)>=34"]["circ_col"], 2)[0]
    assert parse_lean_nat("ws5Mask") == pack_add_mask(wmap["WS(5)>=176"]["add_col"], 3)
    assert parse_lean_nat("vdw73Mask") == pack_add_mask(wmap["W(3,3,3,3)>=74"]["add_col"], 2)

    lean_bin = shutil.which("lean")
    leanchecker_bin = shutil.which("leanchecker")
    assert lean_bin and leanchecker_bin, "lean and leanchecker must be on PATH"

    run_cmd([
        lean_bin, "-DwarningAsError=true", "-R", "MATH",
        "-o", str(LEAN_OLEAN), str(LEAN_SRC),
    ])
    env_lc = os.environ.copy()
    env_lc["LEAN_PATH"] = str(MATH_ROOT / "build" / "lean")
    run_cmd([leanchecker_bin, "Math.SpectralRamseyCert"], env=env_lc)
    print("[LEAN] SpectralRamseyCert.lean compiled (-DwarningAsError=true) and passed leanchecker!")

    if auditor:
        res_spec = run_cmd([auditor, "scan", "-C", "MATH", "--spec-only", "--strict"])
        print(res_spec.stdout.strip())

    print(f"[PASS] Full Track 2C test suite completed in {time.time() - t_start:.2f}s.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
