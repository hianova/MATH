#!/usr/bin/env python3
"""
MATH v1.0.0 — Independent Exact Python Mathematical Oracle & Lean Certificate Verifier
=======================================================================================
Re-computes from scratch using arbitrary-precision `int` and `fractions.Fraction`:
  1. All 8 canonical intersection-form lattices (`e8`, `neg_e8`, `h`, `cp2`, `s2xs2`,
     `enriques`, `k3`, `2e8`);
  2. All 6 simplicial triangulations (`s2`, `t2`, `rp2`, `klein`, `s3`, `s4`) — exact
     integer SNF, Betti numbers, Euler-Poincaré, and Z/2 torsion on `rp2` & `klein`;
  3. High-dimensional surgery L-groups `L_n(Z)`, exotic spheres `Theta_n`, Smale/Markov (`dim=0..11`);
  4. All 4 3D knot Seifert matrices (`unknot`, `trefoil`, `figure8`, `twist52`) — Alexander,
     determinant, Murasugi signature, chirality;
  5. All 20 finite simple Lie algebras (`A1..A8`, `B2..B4`, `C3`, `D4..D6`, `E6..E8`, `F4`, `G2`)
     — Cartan matrix determinant via Bareiss & Kostant-Coxeter dimension identity;
  6. All 5 Permanent vs Determinant comparison presets (`j4`, `j5`, `j6`, `e8`, `id4`) via
     independent Ryser subset-inclusion-exclusion vs Bareiss determinant;
  7. All 7 Lean 4 certificate emitters via `./build/math hunt <target>` compiled with `lean`
     `-DwarningAsError=true` and verified by `leanchecker`.
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Sequence, Tuple


ROOT = Path(__file__).resolve().parent.parent
FLOW_DIR = Path(os.environ.get("FLOW_DIR", str(ROOT.parent / "FLOW"))).resolve()
MATH_BIN = ROOT / "build" / "math"


def find_bin(name: str, fallback: str) -> str:
    env_v = os.environ.get(name.upper())
    if env_v:
        return env_v
    w = shutil.which(name)
    if w:
        return w
    p = Path(fallback)
    return str(p) if p.exists() else name


LEAN_BIN = find_bin("lean", str(Path.home() / ".elan" / "bin" / "lean"))
LEANCHECKER_BIN = find_bin("leanchecker", str(Path.home() / ".elan" / "bin" / "leanchecker"))


def run_cli_json(args: Sequence[str], out_json: Path) -> Dict[str, object]:
    res = subprocess.run(
        [str(MATH_BIN), *args, "--out-json", str(out_json)],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert res.returncode == 0, f"CLI failed {args}:\n{res.stderr}\n{res.stdout}"
    return json.loads(out_json.read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------
# 1. Exact Lattice Oracle
# ---------------------------------------------------------------------------

def make_e8_block(sign: int = 1) -> List[List[int]]:
    m = [[0] * 8 for _ in range(8)]
    for i in range(8):
        m[i][i] = 2 * sign
    for u, v in [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (2, 7)]:
        m[u][v] = -sign
        m[v][u] = -sign
    return m


def make_h_block() -> List[List[int]]:
    return [[0, 1], [1, 0]]


def block_diag(*blocks: List[List[int]]) -> List[List[int]]:
    n = sum(len(b) for b in blocks)
    m = [[0] * n for _ in range(n)]
    off = 0
    for b in blocks:
        k = len(b)
        for i in range(k):
            for j in range(k):
                m[off + i][off + j] = b[i][j]
        off += k
    return m


def bareiss_det_exact(mat: List[List[int]]) -> int:
    n = len(mat)
    a = [[int(x) for x in row] for row in mat]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            sw = next((r for r in range(k + 1, n) if a[r][k] != 0), None)
            if sw is None:
                return 0
            a[k], a[sw] = a[sw], a[k]
            sign = -sign
        piv = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (a[i][j] * piv - a[i][k] * a[k][j]) // prev
        prev = piv
    return sign * a[n - 1][n - 1]


def classify_lattice_exact(mat: List[List[int]]) -> Dict[str, int]:
    n = len(mat)
    is_even = 1 if all(mat[i][i] % 2 == 0 for i in range(n)) else 0
    det = bareiss_det_exact(mat)
    is_unimod = 1 if abs(det) == 1 else 0

    f = [[Fraction(x) for x in row] for row in mat]
    bp = 0
    bm = 0
    nullity = 0
    k = 0
    while k < n:
        piv = next((p for p in range(k, n) if f[p][p] != 0), None)
        if piv is not None:
            if piv != k:
                f[k], f[piv] = f[piv], f[k]
                for row in f:
                    row[k], row[piv] = row[piv], row[k]
            pval = f[k][k]
            if pval > 0:
                bp += 1
            else:
                bm += 1
            for i in range(k + 1, n):
                for j in range(i, n):
                    upd = f[i][j] - (f[i][k] * f[k][j]) / pval
                    f[i][j] = upd
                    f[j][i] = upd
            k += 1
            continue
        pair = next(
            ((p, q) for p in range(k, n) for q in range(p + 1, n) if f[p][q] != 0),
            None,
        )
        if pair is None:
            nullity = n - k
            break
        hp, hq = pair
        if hp != k:
            f[k], f[hp] = f[hp], f[k]
            for row in f:
                row[k], row[hp] = row[hp], row[k]
            if hq == k:
                hq = hp
        if hq != k + 1:
            f[k + 1], f[hq] = f[hq], f[k + 1]
            for row in f:
                row[k + 1], row[hq] = row[hq], row[k + 1]
        cval = f[k][k + 1]
        bp += 1
        bm += 1
        for i in range(k + 2, n):
            for j in range(i, n):
                term = (f[i][k] * f[k + 1][j] + f[i][k + 1] * f[k][j]) / cval
                upd = f[i][j] - term
                f[i][j] = upd
                f[j][i] = upd
        k += 2

    sig = bp - bm
    is_def = 1 if (nullity == 0 and (bp == 0 or bm == 0)) else 0
    asig = abs(sig)
    rokhlin_ok = 1 if (is_even == 0 or (asig % 16 == 0)) else 0
    donaldson_ok = 1 if (is_even == 0 or is_def == 0 or n == 0) else 0
    furuta_ok = 1 if (is_even == 0 or asig == 0 or (8 * n >= 10 * asig + 16)) else 0
    eleven8_ok = 1 if (is_even == 0 or (8 * n >= 11 * asig)) else 0
    smooth_adm = 1 if (is_unimod and rokhlin_ok and donaldson_ok) else 0
    return {
        "rank": n,
        "b_plus": bp,
        "b_minus": bm,
        "nullity": nullity,
        "det": det,
        "signature": sig,
        "is_even": is_even,
        "is_definite": is_def,
        "is_unimodular": is_unimod,
        "rokhlin_ok": rokhlin_ok,
        "donaldson_ok": donaldson_ok,
        "furuta_10_8_ok": furuta_ok,
        "eleven_8_ok": eleven8_ok,
        "topo_realizable": is_unimod,
        "smooth_admissible": smooth_adm,
    }


LATTICE_PRESETS = {
    "e8": make_e8_block(1),
    "neg_e8": make_e8_block(-1),
    "h": make_h_block(),
    "cp2": [[1]],
    "s2xs2": make_h_block(),
    "enriques": block_diag(make_e8_block(-1), make_h_block()),
    "k3": block_diag(
        make_e8_block(-1), make_e8_block(-1), make_h_block(), make_h_block(), make_h_block()
    ),
    "2e8": block_diag(make_e8_block(1), make_e8_block(1)),
}


# ---------------------------------------------------------------------------
# 2. Exact Integer SNF & Simplicial Homology Oracle
# ---------------------------------------------------------------------------

def snf_exact(mat: List[List[int]], rows: int, cols: int) -> Tuple[int, List[int]]:
    if rows == 0 or cols == 0:
        return 0, []
    w = [[int(mat[i][j]) for j in range(cols)] for i in range(rows)]
    inv: List[int] = []
    k = 0
    while k < rows and k < cols:
        best = None
        for i in range(k, rows):
            for j in range(k, cols):
                if w[i][j] != 0:
                    av = abs(w[i][j])
                    if best is None or av < best[0]:
                        best = (av, i, j)
        if best is None:
            break
        _, br, bc = best
        if br != k:
            w[k], w[br] = w[br], w[k]
        if bc != k:
            for r in range(rows):
                w[r][k], w[r][bc] = w[r][bc], w[r][k]
        if w[k][k] < 0:
            w[k][k:] = [-x for x in w[k][k:]]
        while True:
            prog = False
            for i in range(k + 1, rows):
                if w[i][k] != 0:
                    q = w[i][k] // w[k][k]
                    if w[i][k] < 0 and w[i][k] % w[k][k] != 0:
                        q += 1
                    if q != 0:
                        for j in range(k, cols):
                            w[i][j] -= q * w[k][j]
                    if w[i][k] != 0:
                        w[k], w[i] = w[i], w[k]
                        if w[k][k] < 0:
                            w[k][k:] = [-x for x in w[k][k:]]
                        prog = True
                        break
            if prog:
                continue
            for j in range(k + 1, cols):
                if w[k][j] != 0:
                    q = w[k][j] // w[k][k]
                    if w[k][j] < 0 and w[k][j] % w[k][k] != 0:
                        q += 1
                    if q != 0:
                        for i in range(k, rows):
                            w[i][j] -= q * w[i][k]
                    if w[k][j] != 0:
                        for r in range(rows):
                            w[r][k], w[r][j] = w[r][j], w[r][k]
                        if w[k][k] < 0:
                            w[k][k:] = [-x for x in w[k][k:]]
                        prog = True
                        break
            if prog:
                continue
            bad = next(
                (i for i in range(k + 1, rows) for j in range(k + 1, cols) if w[i][j] % w[k][k] != 0),
                None,
            )
            if bad is not None:
                for j in range(k, cols):
                    w[k][j] += w[bad][j]
                prog = True
            if not prog:
                break
        if w[k][k] < 0:
            w[k][k:] = [-x for x in w[k][k:]]
        inv.append(w[k][k])
        k += 1
    return k, [x for x in inv if x > 1]


def homology_exact(num_v: int, top_simps: Sequence[Tuple[int, ...]]) -> Dict[str, object]:
    top_dim = len(top_simps[0]) - 1
    simps: Dict[int, List[Tuple[int, ...]]] = {0: [(v,) for v in range(num_v)]}
    simps[top_dim] = []
    seen_top = set()
    for s in top_simps:
        ss = tuple(sorted(s))
        if ss not in seen_top:
            seen_top.add(ss)
            simps[top_dim].append(ss)
    for d in range(top_dim, 1, -1):
        seen_sub = set()
        subs: List[Tuple[int, ...]] = []
        for s in simps[d]:
            for omit in range(d + 1):
                sub = tuple(s[p] for p in range(d + 1) if p != omit)
                if sub not in seen_sub:
                    seen_sub.add(sub)
                    subs.append(sub)
        simps[d - 1] = subs

    d_mats: Dict[int, List[List[int]]] = {}
    ranks = [0] * (top_dim + 2)
    torsion: List[Dict[str, int]] = []
    for k in range(1, top_dim + 1):
        low = simps[k - 1]
        up = simps[k]
        low_idx = {s: idx for idx, s in enumerate(low)}
        mat = [[0] * len(up) for _ in range(len(low))]
        for c, s in enumerate(up):
            for omit in range(k + 1):
                sub = tuple(s[p] for p in range(k + 1) if p != omit)
                mat[low_idx[sub]][c] += 1 if (omit % 2 == 0) else -1
        d_mats[k] = mat
        rk, tor = snf_exact(mat, len(low), len(up))
        ranks[k] = rk
        for t in tor:
            torsion.append({"dim": k - 1, "order": t})

    chain_ok = 1
    for k in range(1, top_dim):
        a, b = d_mats[k], d_mats[k + 1]
        m, n, p = len(a), len(a[0]), len(b[0])
        for i in range(m):
            for j in range(p):
                if sum(a[i][r] * b[r][j] for r in range(n)) != 0:
                    chain_ok = 0

    betti = [len(simps[d]) - ranks[d] - ranks[d + 1] for d in range(top_dim + 1)]
    ef = sum((-1 if d % 2 else 1) * len(simps[d]) for d in range(top_dim + 1))
    eb = sum((-1 if d % 2 else 1) * betti[d] for d in range(top_dim + 1))
    return {
        "max_dim": top_dim,
        "f_vector": [len(simps.get(d, [])) for d in range(5)],
        "betti": betti + [0] * (5 - len(betti)),
        "euler_f": ef,
        "euler_b": eb,
        "chain_sq_ok": chain_ok,
        "euler_poincare_ok": 1 if ef == eb else 0,
        "torsion": torsion,
    }


COMPLEX_PRESETS = {
    "s2": (4, [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]),
    "t2": (
        7,
        [
            t
            for v in range(7)
            for t in ((v, (v + 1) % 7, (v + 3) % 7), (v, (v + 2) % 7, (v + 3) % 7))
        ],
    ),
    "rp2": (
        6,
        [
            (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 1),
            (1, 2, 4), (2, 3, 5), (3, 4, 1), (4, 5, 2), (5, 1, 3),
        ],
    ),
    "klein": (
        9,
        [
            (0, 3, 4), (0, 1, 4), (1, 4, 5), (1, 2, 5), (2, 3, 5), (0, 2, 3),
            (3, 6, 7), (3, 4, 7), (4, 7, 8), (4, 5, 8), (5, 6, 8), (3, 5, 6),
            (0, 2, 6), (2, 6, 7), (1, 2, 7), (1, 7, 8), (0, 1, 8), (0, 6, 8),
        ],
    ),
    "s3": (5, [tuple(v for v in range(5) if v != skip) for skip in range(5)]),
    "s4": (6, [tuple(v for v in range(6) if v != skip) for skip in range(6)]),
}


# ---------------------------------------------------------------------------
# 3. Exact 3D Knot, ADE/BCFG Lie Algebra & Ryser Permanent Oracles
# ---------------------------------------------------------------------------

KNOT_PRESETS = {
    "unknot": (0, 1, 0, 0),
    "trefoil": (-1, 1, 0, -1),
    "figure8": (1, 0, -1, -1),
    "twist52": (-1, 1, 0, -2),
}


def knot_exact(v: Tuple[int, int, int, int]) -> Dict[str, int]:
    a, b, c, d = v
    c2 = a * d - b * c
    c1 = b * b + c * c - 2 * a * d
    sym_det = 4 * a * d - (b + c) ** 2
    sym = [[2 * a, b + c], [b + c, 2 * d]]
    lat = classify_lattice_exact(sym)
    return {
        "alex_c2": c2,
        "alex_c1": c1,
        "alex_c0": c2,
        "alex_at_1": (b - c) ** 2,
        "alex_at_neg1": sym_det,
        "knot_det_signed": sym_det,
        "signature": lat["signature"],
        "is_chiral_witness": 1 if lat["signature"] != 0 else 0,
        "skew_unit_ok": 1 if abs(b - c) == 1 else 0,
        "thurston_geometries": 8,
    }


def make_lie_cartan(typ: str) -> Tuple[int, int, int, int, List[List[int]]]:
    fam, rk = typ[0], int(typ[1:])
    mat = [[2 if i == j else 0 for j in range(rk)] for i in range(rk)]
    if fam == "a":
        for i in range(rk - 1):
            mat[i][i + 1] = mat[i + 1][i] = -1
        return rk, rk + 1, rk * (rk + 2), 1, mat
    if fam == "b":
        for i in range(rk - 1):
            mat[i][i + 1] = mat[i + 1][i] = -1
        mat[rk - 2][rk - 1] = -2
        return rk, 2 * rk, rk * (2 * rk + 1), 0, mat
    if fam == "c":
        for i in range(rk - 1):
            mat[i][i + 1] = mat[i + 1][i] = -1
        mat[rk - 1][rk - 2] = -2
        return rk, 2 * rk, rk * (2 * rk + 1), 0, mat
    if fam == "d":
        for i in range(rk - 2):
            mat[i][i + 1] = mat[i + 1][i] = -1
        mat[rk - 3][rk - 1] = mat[rk - 1][rk - 3] = -1
        return rk, 2 * rk - 2, rk * (2 * rk - 1), 1, mat
    if fam == "e":
        for i in range(rk - 2):
            mat[i][i + 1] = mat[i + 1][i] = -1
        mat[2][rk - 1] = mat[rk - 1][2] = -1
        cox = {6: 12, 7: 18, 8: 30}[rk]
        dim = {6: 78, 7: 133, 8: 248}[rk]
        return rk, cox, dim, 1, mat
    if fam == "f":
        mat[0][1] = mat[1][0] = -1
        mat[1][2] = -2
        mat[2][1] = -1
        mat[2][3] = mat[3][2] = -1
        return 4, 12, 52, 0, mat
    assert fam == "g" and rk == 2
    mat[0][1], mat[1][0] = -3, -1
    return 2, 6, 14, 0, mat


LIE_TYPES = (
    [f"a{i}" for i in range(1, 9)]
    + ["b2", "b3", "b4", "c3", "d4", "d5", "d6", "e6", "e7", "e8", "f4", "g2"]
)


def ryser_perm_exact(mat: List[List[int]]) -> int:
    n = len(mat)
    acc = 0
    for mask in range(1, 1 << n):
        bits = mask.bit_count()
        prod = 1
        for r in range(n):
            prod *= sum(mat[r][c] for c in range(n) if (mask >> c) & 1)
        acc += (-prod) if ((n - bits) & 1) else prod
    return acc


PERM_PRESETS = {
    "j4": [[1] * 4 for _ in range(4)],
    "j5": [[1] * 5 for _ in range(5)],
    "j6": [[1] * 6 for _ in range(6)],
    "e8": make_e8_block(1),
    "id4": [[1 if i == j else 0 for j in range(4)] for i in range(4)],
}


def _compile_and_leancheck_cert(
    label: str, cert_dir: Path, cert_lean: Path, lean_search: str
) -> None:
    cert_olean = cert_dir / "Cert.olean"
    src = cert_lean.read_text(encoding="utf-8")
    assert "sorry" not in src and "axiom" not in src, f"Forbidden token in {label} cert"

    env = dict(os.environ)
    env["LEAN_PATH"] = f"{cert_dir}:{lean_search}"
    r1 = subprocess.run(
        [LEAN_BIN, "-DwarningAsError=true", f"--root={cert_dir}", "-o", str(cert_olean), str(cert_lean)],
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert r1.returncode == 0, f"Lean compile failed on {label}:\n{r1.stderr}\n{r1.stdout}"

    r2 = subprocess.run(
        [LEANCHECKER_BIN, "Cert"],
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    assert r2.returncode == 0, f"leanchecker failed on {label}:\n{r2.stderr}\n{r2.stdout}"


def verify_hunt_lean_cert(target: str, tdir: Path, lean_search: str) -> None:
    cert_dir = tdir / f"cert_{target.replace('-', '_')}"
    cert_dir.mkdir(parents=True, exist_ok=True)
    cert_lean = cert_dir / "Cert.lean"
    res = subprocess.run(
        [str(MATH_BIN), "hunt", target, "--out-lean", str(cert_lean)],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert res.returncode == 0, f"hunt {target} failed:\n{res.stderr}\n{res.stdout}"
    _compile_and_leancheck_cert(f"hunt {target}", cert_dir, cert_lean, lean_search)


def verify_emit_cert_lean(target: str, tdir: Path, lean_search: str) -> None:
    cert_dir = tdir / f"emit_cert_{target.replace('-', '_')}"
    cert_dir.mkdir(parents=True, exist_ok=True)
    cert_lean = cert_dir / "Cert.lean"
    res = subprocess.run(
        [str(MATH_BIN), "emit-cert", target, str(cert_lean)],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert res.returncode == 0, f"emit-cert {target} failed:\n{res.stderr}\n{res.stdout}"
    _compile_and_leancheck_cert(f"emit-cert {target}", cert_dir, cert_lean, lean_search)


def walsh_n_exact(n: int, tt: int) -> Tuple[List[int], int, int, int]:
    size = 1 << n
    f = [-1 if ((tt >> x) & 1) else 1 for x in range(size)]
    w = [
        sum(f[x] * (-1 if ((a & x).bit_count() & 1) else 1) for x in range(size))
        for a in range(size)
    ]
    max_abs = max(abs(val) for val in w)
    parseval = sum(val * val for val in w)
    u2_sum = sum(val ** 4 for val in w)
    return w, max_abs, parseval, u2_sum


def walsh_n4_exact(tt: int) -> Tuple[List[int], int, int, int]:
    w, max_abs, parseval, _ = walsh_n_exact(4, tt)
    is_bent = 1 if (max_abs == 4 and parseval == 256) else 0
    return w, max_abs, parseval, is_bent


def alg_deg_exact(n: int, tt: int) -> int:
    size = 1 << n
    anf = [(tt >> x) & 1 for x in range(size)]
    for bit in range(n):
        step = 1 << bit
        for mask in range(size):
            if mask & step:
                anf[mask] ^= anf[mask ^ step]
    return max((mask.bit_count() for mask in range(size) if anf[mask]), default=0)


def gowers_u3_exact(n: int, tt: int) -> Tuple[int, int, int]:
    size = 1 << n
    _, _, _, u2 = walsh_n_exact(n, tt)
    u3 = 0
    for h in range(size):
        d_tt = 0
        for x in range(size):
            if ((tt >> x) & 1) ^ ((tt >> (x ^ h)) & 1):
                d_tt |= 1 << x
        _, _, _, hu2 = walsh_n_exact(n, d_tt)
        u3 += hu2
    return u2, u3, u3 // size


def eval_mc_circuit_exact(num_inputs: int, gates: Sequence[Tuple[int, int]], out_mask: int, x: int) -> int:
    wires = 1 | ((x & ((1 << num_inputs) - 1)) << 1)
    for j, (lhs_m, rhs_m) in enumerate(gates):
        lhs = (wires & lhs_m).bit_count() & 1
        rhs = (wires & rhs_m).bit_count() & 1
        if lhs and rhs:
            wires |= 1 << (num_inputs + 1 + j)
    return (wires & out_mask).bit_count() & 1


def is_capset_exact(n: int, pts: Sequence[int]) -> bool:
    if len(pts) != len(set(pts)) or any(x < 0 or x >= 3 ** n for x in pts):
        return False
    pt_set = set(pts)
    for x in pts:
        for y in pts:
            if x == y:
                continue
            z = 0
            pow3 = 1
            tx, ty = x, y
            for _ in range(n):
                d = (6 - ((tx % 3) + (ty % 3))) % 3
                z += d * pow3
                tx //= 3
                ty //= 3
                pow3 *= 3
            if z in pt_set:
                return False
    return True


def _fnv1a64(data: bytes) -> int:
    h = 0xCBF29CE484222325
    for b in data:
        h ^= b
        h = (h * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
    return h


def _read_canonical_varu64(buf: bytes, pos: int, end: int) -> Tuple[int, int]:
    acc = 0
    shift = 0
    for i in range(10):
        assert pos < end, "Truncated ULEB128"
        b = buf[pos]
        pos += 1
        if i == 9:
            assert b == 1, f"Non-canonical 10th byte {b}"
            acc |= 1 << 63
            return acc, pos
        assert not (i > 0 and b == 0), "Non-canonical trailing zero varint byte"
        acc |= (b & 0x7F) << shift
        if (b & 0x80) == 0:
            return acc, pos
        shift += 7
    raise AssertionError("Varint exceeded 10 bytes")


def _zigzag_decode(zz: int) -> int:
    val = (zz >> 1) ^ -(zz & 1)
    if val >= (1 << 63):
        val -= 1 << 64
    return val


def verify_packed_wire_roundtrip(
    tdir: Path, kind: int, preset_id: int, exp_invariants: Sequence[int]
) -> None:
    bin_path = tdir / f"wire_{kind}_{preset_id}.bin"
    r_pack = subprocess.run(
        [str(MATH_BIN), "pack-wire", str(kind), str(preset_id), str(bin_path)],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert r_pack.returncode == 0, f"pack-wire failed:\n{r_pack.stderr}\n{r_pack.stdout}"
    raw = bin_path.read_bytes()
    assert 20 <= len(raw) <= 80, f"Packed wire size out of [20, 80]: {len(raw)}"
    assert raw[:4] == b"MTH2" and raw[4] == 1, f"Bad MTH2 header: {raw[:5]!r}"

    body_len = len(raw) - 8
    got_tag = int.from_bytes(raw[body_len:], "little")
    assert got_tag == _fnv1a64(raw[:body_len]), "MTH2 FNV-1a64 trailer mismatch"

    pos = 5
    dec_kind, pos = _read_canonical_varu64(raw, pos, body_len)
    dec_id, pos = _read_canonical_varu64(raw, pos, body_len)
    _dec_flags, pos = _read_canonical_varu64(raw, pos, body_len)
    dec_inv: List[int] = []
    for _ in range(4):
        zz, pos = _read_canonical_varu64(raw, pos, body_len)
        dec_inv.append(_zigzag_decode(zz))
    assert pos == body_len, f"Trailing unconsumed bytes: {pos} != {body_len}"
    assert dec_kind == kind and dec_id == preset_id
    assert tuple(dec_inv) == tuple(exp_invariants), f"Invariants mismatch: {dec_inv} != {exp_invariants}"

    r_unp = subprocess.run(
        [str(MATH_BIN), "unpack-wire", str(bin_path)],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert r_unp.returncode == 0 and "OK" in r_unp.stdout, f"unpack-wire failed:\n{r_unp.stderr}\n{r_unp.stdout}"
    inv_str = "[" + ",".join(str(x) for x in exp_invariants) + "]"
    assert f"kind={kind} id={preset_id}" in r_unp.stdout and f"invariants={inv_str}" in r_unp.stdout, r_unp.stdout

    trunc_path = tdir / f"wire_{kind}_{preset_id}_trunc.bin"
    trunc_path.write_bytes(raw[:-1])
    r_trunc = subprocess.run(
        [str(MATH_BIN), "unpack-wire", str(trunc_path)],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    assert r_trunc.returncode != 0, "Truncated wire was unexpectedly accepted!"


def main() -> int:
    assert MATH_BIN.is_file(), f"Missing {MATH_BIN}; build first."
    lean_search = f"{ROOT / 'build' / 'lean'}:{FLOW_DIR / 'build' / 'lean'}"

    with tempfile.TemporaryDirectory(prefix="math_oracle_") as td:
        tdir = Path(td)

        # 1. All 8 lattices
        for name, mat in LATTICE_PRESETS.items():
            exp = classify_lattice_exact(mat)
            got = run_cli_json(["classify-lattice", "--preset", name], tdir / f"lat_{name}.json")
            for k, v in exp.items():
                assert got[k] == v, f"Lattice {name} {k}: {got[k]} != {v}"

        # 2. All 6 simplicial homology presets
        for name, (nv, simps) in COMPLEX_PRESETS.items():
            exp = homology_exact(nv, simps)
            got = run_cli_json(["classify-homology", "--preset", name], tdir / f"cx_{name}.json")
            for k, v in exp.items():
                assert got[k] == v, f"Homology {name} {k}: {got[k]} != {v}"

        # 3. High-dim surgery classification dim = 0..11
        theta = {0: 1, 1: 1, 2: 1, 3: 1, 4: 0, 5: 1, 6: 1, 7: 28, 8: 2, 9: 8, 10: 6, 11: 992}
        lmap = {0: 1, 1: 0, 2: 2, 3: 0}
        for dim in range(12):
            for pi1 in (0, 1):
                got = run_cli_json(
                    ["classify-dim", "--dim", str(dim), "--pi1-trivial", str(pi1)],
                    tdir / f"dim_{dim}_{pi1}.json",
                )
                assert got["l_group_kind"] == lmap[dim % 4]
                assert got["exotic_spheres"] == theta[dim]
                assert got["markov_nogo"] == (1 if (dim >= 4 and pi1 == 0) else 0)
                assert got["decidable_class"] == (1 if (dim <= 3 or pi1 == 1) else 0)
                assert got["smooth_h_cobordism_ok"] == (1 if (dim >= 5 and pi1 == 1) else 0)

        # 4. All 4 3D knot Seifert presets
        for name, v in KNOT_PRESETS.items():
            exp = knot_exact(v)
            got = run_cli_json(["classify-knot", "--preset", name], tdir / f"knot_{name}.json")
            for k, val in exp.items():
                assert got[k] == val, f"Knot {name} {k}: {got[k]} != {val}"

        # 5. All 20 finite simple Lie algebras
        for typ in LIE_TYPES:
            rk, cox, dim, sl, mat = make_lie_cartan(typ)
            cdet = bareiss_det_exact(mat)
            got = run_cli_json(["classify-lie", "--type", typ], tdir / f"lie_{typ}.json")
            assert got["rank"] == rk
            assert got["coxeter"] == cox
            assert got["root_count"] == rk * cox
            assert got["lie_dim"] == dim
            assert got["kostant_ok"] == (1 if dim == rk + rk * cox else 0)
            assert got["is_simply_laced"] == sl
            assert got["cartan_det"] == cdet
            assert got["is_unimodular"] == (1 if cdet == 1 else 0)

        # 6. All 5 Permanent vs Determinant presets
        for name, mat in PERM_PRESETS.items():
            pv = ryser_perm_exact(mat)
            dv = bareiss_det_exact(mat)
            got = run_cli_json(["compare-perm-det", "--preset", name], tdir / f"perm_{name}.json")
            assert got["n"] == len(mat)
            assert got["perm_val"] == pv
            assert got["det_val"] == dv
            assert got["split_witness"] == (1 if pv != dv else 0)

        # 7. Check-crypto, Check-NT, and all 25 Frontier Atlas IDs
        def gf256_mul_py(a: int, b: int) -> int:
            acc = 0
            x, y = a, b
            for _ in range(8):
                if y & 1:
                    acc ^= x
                hi = x & 0x80
                x = (x << 1) & 0xFF
                if hi:
                    x ^= 0x1B
                y >>= 1
            return acc

        c_aes = run_cli_json(["check-crypto", "--mode", "aes"], tdir / "crypto_aes.json")
        v = [0xDB, 0x13, 0x53, 0x45]
        exp_mix = [
            gf256_mul_py(2, v[0]) ^ gf256_mul_py(3, v[1]) ^ v[2] ^ v[3],
            v[0] ^ gf256_mul_py(2, v[1]) ^ gf256_mul_py(3, v[2]) ^ v[3],
            v[0] ^ v[1] ^ gf256_mul_py(2, v[2]) ^ gf256_mul_py(3, v[3]),
            gf256_mul_py(3, v[0]) ^ v[1] ^ v[2] ^ gf256_mul_py(2, v[3]),
        ]
        assert c_aes["mixed"] == exp_mix and c_aes["roundtrip_ok"] == 1

        c_cc = run_cli_json(["check-crypto", "--mode", "chacha20"], tdir / "crypto_chacha.json")
        assert c_cc["mixed"] == [0xEA2A92F4, 0xCB1CF8CE, 0x4581472E, 0x5881C4BB]
        assert c_cc["roundtrip_ok"] == 1

        c_kk = run_cli_json(["check-crypto", "--mode", "keccak"], tdir / "crypto_keccak.json")
        assert c_kk["chi_bijective"] == 1

        c_rsa = run_cli_json(["check-crypto", "--mode", "rsa"], tdir / "crypto_rsa.json")
        assert c_rsa["n"] == 3233 and c_rsa["phi"] == 3120 and c_rsa["roundtrip_ok"] == 1
        assert pow(pow(65, 17, 3233), c_rsa["d"], 3233) == 65

        nt_col = run_cli_json(["check-nt", "--mode", "collatz", "--n", "27"], tdir / "nt_col.json")
        assert nt_col["steps"] == 111 and nt_col["peak_val"] == 9232 and nt_col["reached_one"] == 1

        nt_gb = run_cli_json(["check-nt", "--mode", "goldbach", "--n", "200"], tdir / "nt_gb.json")
        assert nt_gb["found"] == 1 and nt_gb["p"] + nt_gb["q"] == 200

        nt_tw = run_cli_json(["check-nt", "--mode", "twins", "--n", "100"], tdir / "nt_tw.json")
        assert nt_tw["twin_count"] == 8

        tier_counts = {1: 0, 2: 0, 3: 0, 4: 0, 5: 0, 6: 0}
        for fid in range(25):
            fr = run_cli_json(["classify-frontier", "--id", str(fid)], tdir / f"fr_{fid}.json")
            assert fr["verified_witness"] == 1
            tier_counts[fr["tier"]] += 1
        assert tier_counts == {1: 5, 2: 4, 3: 3, 4: 4, 5: 5, 6: 4}, tier_counts

        # 8. Walsh-Hadamard (0x0356, 0x6996), packed MTH2 wire roundtrip & 11 Lean certs
        for hex_tt, tt_val in (("0356", 0x0356), ("6996", 0x6996)):
            _, exp_max, exp_pars, exp_bent = walsh_n4_exact(tt_val)
            got_w = run_cli_json(["check-walsh", hex_tt], tdir / f"walsh_{hex_tt}.json")
            assert got_w["tt"] == tt_val
            assert got_w["max_abs"] == exp_max
            assert got_w["parseval_sum"] == exp_pars == 256
            assert got_w["is_bent"] == exp_bent

        k3_exp = classify_lattice_exact(LATTICE_PRESETS["k3"])
        verify_packed_wire_roundtrip(
            tdir, 0, 6, (k3_exp["det"], k3_exp["signature"], k3_exp["b_plus"], k3_exp["b_minus"])
        )
        verify_packed_wire_roundtrip(tdir, 1, 1, (1, 1, -2, 14))

        for target in (
            "e8-separation",
            "k3-eleven-eighths",
            "rp2-torsion",
            "dim7-exotic",
            "trefoil-chiral",
            "e8-lie-unimodular",
            "perm-det-split",
            "chacha20-rfc8439",
            "rsa-factor-collapse",
            "collatz-27-goldbach",
        ):
            verify_hunt_lean_cert(target, tdir, lean_search)
        verify_emit_cert_lean("walsh-bent-parseval", tdir, lean_search)
        verify_emit_cert_lean("boolean-complexity", tdir, lean_search)

        # 9. Pillar 15: Rothaus-Dillon n=6 Bent C1..C4, Gowers U^3 blind spots & F_3^n Cap-Sets
        bent6_specs = {
            "c1": (0x8777788878887888, 2, 3, [(38, 80), (40, 66), (46, 82)], 898),
            "c2": (0x16BCDA70E64C2A80, 3, 4, [(8, 118), (10, 52), (12, 310), (6, 784)], 1412),
            "c3": (0xAD346EC461F8A208, 3, 4, [(2, 44), (22, 36), (4, 456), (30, 38)], 1666),
            "c4": (0x2A4CE9BC1970DA80, 3, 5, [(8, 16), (8, 52), (10, 18), (16, 42), (156, 1610)], 2954),
        }
        for cname, (tt, exp_deg, exp_mc, gates, out_mask) in bent6_specs.items():
            w, max_abs, pars, u2 = walsh_n_exact(6, tt)
            assert max_abs == 8 and all(abs(val) == 8 for val in w)
            assert pars == 4096 and u2 == 262144
            assert alg_deg_exact(6, tt) == exp_deg
            assert all(eval_mc_circuit_exact(6, gates, out_mask, x) == ((tt >> x) & 1) for x in range(64))
            got_b = run_cli_json(["check-bent6", "--class", cname], tdir / f"bent6_{cname}.json")
            assert got_b["is_bent"] == 1 and got_b["circuit_ok"] == 1
            assert got_b["alg_deg"] == exp_deg and got_b["mc_gates"] == exp_mc
            assert got_b["nonlinearity"] == 28 and got_b["parseval_sum"] == 4096 and got_b["u2_sum"] == 262144

        u3_pairs = [
            (0x0003996C, [(22, 32), (98, 16), (136, 106)], 316, 0x00CACAA0, [(56, 38), (8, 116), (78, 152), (56, 314)], 688),
            (0xF8887000, [(8, 16), (6, 98), (96, 132)], 320, 0x62E240C0, [(2, 20), (50, 70), (122, 138), (182, 262)], 710),
        ]
        for pid, (tt1, g1, o1, tt2, g2, o2) in enumerate(u3_pairs):
            w1, m1, _, _ = walsh_n_exact(5, tt1)
            w2, m2, _, _ = walsh_n_exact(5, tt2)
            assert sorted(abs(v) for v in w1) == sorted(abs(v) for v in w2)
            assert m1 == m2 == 12
            assert alg_deg_exact(5, tt1) == alg_deg_exact(5, tt2) == 4
            assert gowers_u3_exact(5, tt1) == gowers_u3_exact(5, tt2) == (102400, 7405568, 231424)
            assert all(eval_mc_circuit_exact(5, g1, o1, x) == ((tt1 >> x) & 1) for x in range(32))
            assert all(eval_mc_circuit_exact(5, g2, o2, x) == ((tt2 >> x) & 1) for x in range(32))
            got_u = run_cli_json(["check-u3-blindspot", "--pair", str(pid)], tdir / f"u3_pair_{pid}.json")
            assert got_u["blind_spot_verified"] == 1 and got_u["mc1"] == 3 and got_u["mc2"] == 4
            assert got_u["u2_1"] == 102400 and got_u["u3_1"] == 7405568 and got_u["u3_num1"] == 231424

        for dim_cs, exp_sz in ((3, 9), (4, 20), (5, 45)):
            got_cs = run_cli_json(["check-capset", "--n", str(dim_cs)], tdir / f"capset_{dim_cs}.json")
            assert got_cs["is_capset"] == 1 and got_cs["size"] == exp_sz
            pts = got_cs["points"]
            assert isinstance(pts, list) and len(pts) == exp_sz and is_capset_exact(dim_cs, pts)

    print(
        "[Oracle] PASS | 8 lattices + 6 complexes + 24 dim/pi1 + 4 knots + 20 Lie Cartans + "
        "5 perm/det + crypto(AES/ChaCha/Keccak/RSA) + NT + 25 frontier IDs + Walsh/MTH2 wire + "
        "Pillar 15(Bent6 C1..C4/Gowers U3/CapSet F3^3..5) + 12 Lean certs leanchecked (0 sorry, 0 axioms)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
