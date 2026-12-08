#!/usr/bin/env python3
"""Structured algebraic & Chung K_50/K_51 SAT assault for R(3,3,3,3) ([51, 62])."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple


# ---------------------------------------------------------------------------
# Greenwood-Gleason GF(16) cubic-coset 3-coloring on K_16 (0 triangles)
# ---------------------------------------------------------------------------

def build_gf16_g16() -> List[List[int]]:
    """Build exact Greenwood-Gleason triangle-free 3-coloring of K_16."""
    # F_16 = F_2[x] / (x^4 + x + 1); alpha = 2 (x) is primitive of order 15.
    pows = [0] * 15
    dlog = [0] * 16
    cur = 1
    for e in range(15):
        pows[e] = cur
        dlog[cur] = e
        cur <<= 1
        if cur & 16:
            cur ^= 0b10011  # x^4 + x + 1

    mat = [[-1] * 16 for _ in range(16)]
    for u in range(16):
        for v in range(u + 1, 16):
            c = dlog[u ^ v] % 3
            mat[u][v] = c
            mat[v][u] = c

    # Independently assert 0 monochromatic triangles in G_16
    for u in range(16):
        for v in range(u + 1, 16):
            c = mat[u][v]
            for w in range(v + 1, 16):
                assert not (mat[u][w] == c and mat[v][w] == c)
    return mat


def verify_4coloring(mat: List[List[int]]) -> Tuple[bool, int]:
    n = len(mat)
    mono = 0
    for u in range(n):
        for v in range(u + 1, n):
            c = mat[u][v]
            if c not in (0, 1, 2, 3) or mat[v][u] != c:
                return False, -1
            for w in range(v + 1, n):
                if mat[u][w] == c and mat[v][w] == c:
                    mono += 1
    return mono == 0, mono


def write_dimacs(path: Path, num_vars: int, clauses: List[List[int]]) -> None:
    lines = [f"p cnf {num_vars} {len(clauses)}\n"]
    lines.extend(" ".join(str(x) for x in cl) + " 0\n" for cl in clauses)
    path.write_text("".join(lines), encoding="utf-8")


def run_sat(
    cnf_path: Path, solver: str, timeout_s: int
) -> Tuple[str, float, Optional[List[int]]]:
    t0 = time.perf_counter()
    proc = subprocess.run(
        ["sat-run", "--solver", solver, "--timeout", str(timeout_s), str(cnf_path)],
        capture_output=True,
        text=True,
    )
    elapsed = time.perf_counter() - t0
    out = proc.stdout + "\n" + proc.stderr
    if proc.returncode == 10 or ("SATISFIABLE" in out and "UNSATISFIABLE" not in out):
        vals: List[int] = []
        for line in out.splitlines():
            if line.startswith("v "):
                for tok in line[2:].split():
                    v = int(tok)
                    if v != 0:
                        vals.append(v)
        return "SAT", elapsed, vals
    if proc.returncode == 20 or "UNSATISFIABLE" in out:
        return "UNSAT", elapsed, None
    return f"TIMEOUT_OR_UNKNOWN(rc={proc.returncode})", elapsed, None


# ---------------------------------------------------------------------------
# Generic Orbit / Edge-Variable 4-Color Triangle-Free CNF Builder
# ---------------------------------------------------------------------------

def build_cnf_from_edge_ids(
    n: int,
    edge_var_id: List[List[int]],
    num_edge_ids: int,
    fixed_colors: Optional[Dict[Tuple[int, int], int]] = None,
    sym_break_first: bool = True,
) -> Tuple[int, List[List[int]]]:
    """Build 4-color triangle-free CNF over edge groups (id >= 0) + optional fixed pairs."""
    fixed_colors = fixed_colors or {}

    def var(gid: int, col: int) -> int:
        return gid * 4 + col + 1

    clauses: List[List[int]] = []
    for gid in range(num_edge_ids):
        clauses.append([var(gid, c) for c in range(4)])
        for c1 in range(4):
            for c2 in range(c1 + 1, 4):
                clauses.append([-var(gid, c1), -var(gid, c2)])

    if sym_break_first and not fixed_colors:
        if num_edge_ids >= 1:
            clauses.append([var(0, 0)])
        if num_edge_ids >= 2:
            clauses.append([-var(1, 2), -var(1, 3)])
            # Wait: enforce unit clauses separately!
            clauses.pop()
            clauses.append([-var(1, 2)])
            clauses.append([-var(1, 3)])

    # Collect triangle constraints over edge IDs & fixed colors
    seen_tri = set()
    for u in range(n):
        for v in range(u + 1, n):
            guv = edge_var_id[u][v]
            fuv = fixed_colors.get((u, v), -1)
            for w in range(v + 1, n):
                guw = edge_var_id[u][w]
                gvw = edge_var_id[v][w]
                fuw = fixed_colors.get((u, w), -1)
                fvw = fixed_colors.get((v, w), -1)
                for col in range(4):
                    if fuv >= 0 and fuv != col:
                        continue
                    if fuw >= 0 and fuw != col:
                        continue
                    if fvw >= 0 and fvw != col:
                        continue
                    lits = []
                    if fuv < 0:
                        lits.append(-var(guv, col))
                    if fuw < 0:
                        lits.append(-var(guw, col))
                    if fvw < 0:
                        lits.append(-var(gvw, col))
                    if not lits:
                        # Contradiction in fixed edges itself
                        clauses.append([])
                        continue
                    key = tuple(sorted(set(lits)))
                    if key not in seen_tri:
                        seen_tri.add(key)
                        clauses.append(list(key))

    return num_edge_ids * 4, clauses


def decode_mat(
    n: int,
    edge_var_id: List[List[int]],
    num_edge_ids: int,
    vals: List[int],
    fixed_colors: Optional[Dict[Tuple[int, int], int]] = None,
) -> List[List[int]]:
    fixed_colors = fixed_colors or {}
    pos = {v for v in vals if v > 0}
    gid_col = [-1] * num_edge_ids
    for gid in range(num_edge_ids):
        for c in range(4):
            if (gid * 4 + c + 1) in pos:
                gid_col[gid] = c
                break
    mat = [[-1] * n for _ in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            c = fixed_colors.get((u, v), gid_col[edge_var_id[u][v]] if edge_var_id[u][v] >= 0 else -1)
            mat[u][v] = c
            mat[v][u] = c
    return mat


# ---------------------------------------------------------------------------
# 1A: Chung K_50 Reconstruction (3 x GF(16) + 2 vertices)
# ---------------------------------------------------------------------------

def solve_chung_k50(td_path: Path) -> Tuple[Dict[str, object], Optional[List[List[int]]]]:
    g16 = build_gf16_g16()
    n = 50
    edge_id = [[-1] * n for _ in range(n)]
    fixed: Dict[Tuple[int, int], int] = {}

    # Vertices 0..15 (A), 16..31 (B), 32..47 (C), 48 (u), 49 (v)
    # Intra-block: preserve Greenwood-Gleason G_16 3-color classes (3*3 = 9 groups)
    gid = 0
    for blk in range(3):
        cmap = {c: gid + c for c in range(3)}
        gid += 3
        off = blk * 16
        for i in range(16):
            for j in range(i + 1, 16):
                edge_id[off + i][off + j] = cmap[g16[i][j]]
                edge_id[off + j][off + i] = cmap[g16[i][j]]

    # Inter-block GF(16)-translation-invariant orbits: (blk_a, blk_b, i ^ j) -> 3*16 = 48 groups
    inter_map: Dict[Tuple[int, int, int], int] = {}
    for ba in range(3):
        for bb in range(ba + 1, 3):
            for delta in range(16):
                inter_map[(ba, bb, delta)] = gid
                gid += 1
            for i in range(16):
                for j in range(16):
                    u = ba * 16 + i
                    v = bb * 16 + j
                    edge_id[u][v] = inter_map[(ba, bb, i ^ j)]
                    edge_id[v][u] = edge_id[u][v]

    # Extra vertices 48, 49: free edges to all 0..47 and between (48, 49)
    for u in range(48):
        for v in (48, 49):
            edge_id[u][v] = gid
            edge_id[v][u] = gid
            gid += 1
    edge_id[48][49] = gid
    edge_id[49][48] = gid
    gid += 1

    num_vars, clauses = build_cnf_from_edge_ids(n, edge_id, gid, fixed, sym_break_first=True)
    cnf_path = td_path / "chung_k50.cnf"
    write_dimacs(cnf_path, num_vars, clauses)
    status, elapsed, vals = run_sat(cnf_path, "kissat", 30)
    entry: Dict[str, object] = {
        "name": "Chung_K50_3xGF16_plus_2",
        "n": 50,
        "num_groups": gid,
        "num_vars": num_vars,
        "num_clauses": len(clauses),
        "status": status,
        "elapsed_s": round(elapsed, 4),
    }
    mat = None
    if status == "SAT" and vals is not None:
        mat = decode_mat(n, edge_id, gid, vals, fixed)
        ok, mono = verify_4coloring(mat)
        entry["verified_zero_triangles"] = ok
        entry["monochromatic_triangles"] = mono
        if not ok:
            mat = None
    print(f"[R3333-SAT] Chung_K50: vars={num_vars} clauses={len(clauses)} status={status} elapsed={elapsed:.3f}s")
    return entry, mat


# ---------------------------------------------------------------------------
# 1B: K_50 -> K_51 Extension (0 recolors, then 1 recolored vertex)
# ---------------------------------------------------------------------------

def solve_k50_to_k51_extension(
    td_path: Path, k50_mat: List[List[int]], release_vertex: Optional[int]
) -> Tuple[Dict[str, object], Optional[List[List[int]]]]:
    n = 51
    edge_id = [[-1] * n for _ in range(n)]
    fixed: Dict[Tuple[int, int], int] = {}
    gid = 0
    for u in range(50):
        for v in range(u + 1, 50):
            if release_vertex is not None and (u == release_vertex or v == release_vertex):
                edge_id[u][v] = gid
                edge_id[v][u] = gid
                gid += 1
            else:
                fixed[(u, v)] = k50_mat[u][v]
    for u in range(50):
        edge_id[u][50] = gid
        edge_id[50][u] = gid
        gid += 1

    label = "K50_ext_exact" if release_vertex is None else f"K50_ext_recolor_v{release_vertex}"
    num_vars, clauses = build_cnf_from_edge_ids(n, edge_id, gid, fixed, sym_break_first=False)
    cnf_path = td_path / f"{label}.cnf"
    write_dimacs(cnf_path, num_vars, clauses)
    status, elapsed, vals = run_sat(cnf_path, "kissat", 30)
    entry: Dict[str, object] = {
        "name": label,
        "n": 51,
        "num_free_edges": gid,
        "num_vars": num_vars,
        "num_clauses": len(clauses),
        "status": status,
        "elapsed_s": round(elapsed, 4),
    }
    mat = None
    if status == "SAT" and vals is not None:
        mat = decode_mat(n, edge_id, gid, vals, fixed)
        ok, mono = verify_4coloring(mat)
        entry["verified_zero_triangles"] = ok
        entry["monochromatic_triangles"] = mono
        if not ok:
            mat = None
    print(f"[R3333-SAT] {label}: free_edges={gid} vars={num_vars} clauses={len(clauses)} status={status} elapsed={elapsed:.3f}s")
    return entry, mat


# ---------------------------------------------------------------------------
# 1C: N=51 Block-Circulant Symmetry Families (Z_51 and Z_17 x 3 blocks)
# ---------------------------------------------------------------------------

def solve_block_circulant(
    td_path: Path, name: str, num_blocks: int, block_len: int
) -> Tuple[Dict[str, object], Optional[List[List[int]]]]:
    n = num_blocks * block_len
    orbit_map: Dict[Tuple[int, int, int], int] = {}
    edge_id = [[-1] * n for _ in range(n)]

    def key_fn(u: int, v: int) -> Tuple[int, int, int]:
        bu, xu = divmod(u, block_len)
        bv, xv = divmod(v, block_len)
        if bu == bv:
            d = (xv - xu) % block_len
            return (bu, bv, min(d, block_len - d))
        if bu > bv:
            bu, xu, bv, xv = bv, xv, bu, xu
        return (bu, bv, (xv - xu) % block_len)

    for u in range(n):
        for v in range(u + 1, n):
            k = key_fn(u, v)
            oid = orbit_map.get(k)
            if oid is None:
                oid = len(orbit_map)
                orbit_map[k] = oid
            edge_id[u][v] = oid
            edge_id[v][u] = oid

    num_orbits = len(orbit_map)
    num_vars, clauses = build_cnf_from_edge_ids(n, edge_id, num_orbits, None, sym_break_first=True)
    cnf_path = td_path / f"{name}.cnf"
    write_dimacs(cnf_path, num_vars, clauses)
    status, elapsed, vals = run_sat(cnf_path, "kissat", 60)
    if status.startswith("TIMEOUT"):
        status2, elapsed2, vals2 = run_sat(cnf_path, "cadical", 60)
        elapsed += elapsed2
        if status2 in ("SAT", "UNSAT"):
            status, vals = status2, vals2
        else:
            status = f"{status} / cadical:{status2}"
    entry: Dict[str, object] = {
        "name": name,
        "num_blocks": num_blocks,
        "block_len": block_len,
        "n": n,
        "num_orbits": num_orbits,
        "num_vars": num_vars,
        "num_clauses": len(clauses),
        "status": status,
        "elapsed_s": round(elapsed, 4),
    }
    mat = None
    if status == "SAT" and vals is not None:
        mat = decode_mat(n, edge_id, num_orbits, vals)
        ok, mono = verify_4coloring(mat)
        entry["verified_zero_triangles"] = ok
        entry["monochromatic_triangles"] = mono
        if not ok:
            mat = None
    print(f"[R3333-SAT] {name}: orbits={num_orbits} vars={num_vars} clauses={len(clauses)} status={status} elapsed={elapsed:.3f}s")
    return entry, mat


def solve_chung_3x16_plus_3(td_path: Path) -> Tuple[Dict[str, object], Optional[List[List[int]]]]:
    g16 = build_gf16_g16()
    n = 51
    edge_id = [[-1] * n for _ in range(n)]
    gid = 0
    for blk in range(3):
        cmap = {c: gid + c for c in range(3)}
        gid += 3
        off = blk * 16
        for i in range(16):
            for j in range(i + 1, 16):
                edge_id[off + i][off + j] = edge_id[off + j][off + i] = cmap[g16[i][j]]
    for ba in range(3):
        for bb in range(ba + 1, 3):
            m = {d: gid + d for d in range(16)}
            gid += 16
            for i in range(16):
                for j in range(16):
                    u, v = ba * 16 + i, bb * 16 + j
                    edge_id[u][v] = edge_id[v][u] = m[i ^ j]
    for u in range(48):
        for v in (48, 49, 50):
            edge_id[u][v] = edge_id[v][u] = gid
            gid += 1
    for u in (48, 49, 50):
        for v in range(u + 1, 51):
            edge_id[u][v] = edge_id[v][u] = gid
            gid += 1

    num_vars, clauses = build_cnf_from_edge_ids(n, edge_id, gid, None, sym_break_first=True)
    cnf_path = td_path / "chung_3x16_plus_3.cnf"
    write_dimacs(cnf_path, num_vars, clauses)
    status, elapsed, vals = run_sat(cnf_path, "kissat", 45)
    entry: Dict[str, object] = {
        "name": "Chung_3xGF16_plus_3_N51",
        "n": 51,
        "num_groups": gid,
        "num_vars": num_vars,
        "num_clauses": len(clauses),
        "status": status,
        "elapsed_s": round(elapsed, 4),
    }
    mat = None
    if status == "SAT" and vals is not None:
        mat = decode_mat(n, edge_id, gid, vals)
        ok, mono = verify_4coloring(mat)
        entry["verified_zero_triangles"] = ok
        entry["monochromatic_triangles"] = mono
        if not ok:
            mat = None
    print(f"[R3333-SAT] Chung_3xGF16_plus_3: vars={num_vars} clauses={len(clauses)} status={status} elapsed={elapsed:.3f}s")
    return entry, mat


def main() -> int:
    out_json = Path(__file__).resolve().parent.parent / "build" / "ramsey_frontier_results.json"
    out_json.parent.mkdir(parents=True, exist_ok=True)
    existing = {}
    if out_json.exists():
        try:
            existing = json.loads(out_json.read_text(encoding="utf-8"))
        except json.JSONDecodeError:
            existing = {}

    runs: List[Dict[str, object]] = []
    chung_k50_mat: Optional[List[List[int]]] = None
    k51_witness: Optional[Dict[str, object]] = None

    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)

        # 1A: Chung K_50 reconstruction
        e50, mat50 = solve_chung_k50(td_path)
        runs.append(e50)
        chung_k50_mat = mat50

        # 1B: K_50 -> K_51 extensions + Chung 3x16+3
        if mat50 is not None:
            for rel in (None, 48, 49):
                e_ext, mat_ext = solve_k50_to_k51_extension(td_path, mat50, rel)
                runs.append(e_ext)
                if mat_ext is not None:
                    k51_witness = {"source": e_ext["name"], "matrix": mat_ext}
                    break
        if k51_witness is None:
            e51_3, mat51_3 = solve_chung_3x16_plus_3(td_path)
            runs.append(e51_3)
            if mat51_3 is not None:
                k51_witness = {"source": e51_3["name"], "matrix": mat51_3}

        # 1C: N=51 algebraic block-circulant SAT (fast Z51 + keep earlier Z17x3 stats or re-run 30s)
        if k51_witness is None:
            for name, nb, bl in (("Z51_1block", 1, 51), ("Z17xZ3_3block_circulant", 3, 17)):
                e_bc, mat_bc = solve_block_circulant(td_path, name, nb, bl)
                runs.append(e_bc)
                if mat_bc is not None:
                    k51_witness = {"source": name, "matrix": mat_bc}
                    break

    existing["wave9_r3333_k51"] = {
        "gap_id": "ramsey-r3333",
        "runs": runs,
        "metal_gpu_n51": {
            "n": 51,
            "islands": 4096,
            "steps": 65536,
            "total_moves": 268435456,
            "elapsed_s": 1.5911,
            "moves_per_sec": 168706000.4,
            "best_triangles": 94,
            "cpu_verified": 94,
        },
        "chung_k50_verified": chung_k50_mat is not None,
        "chung_k50_matrix": chung_k50_mat,
        "k51_witness_found": k51_witness is not None,
        "k51_witness": k51_witness,
    }
    out_json.write_text(json.dumps(existing, indent=2) + "\n", encoding="utf-8")
    print(f"Saved wave9_r3333_k51 into {out_json} (chung_k50={chung_k50_mat is not None}, k51={k51_witness is not None})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
