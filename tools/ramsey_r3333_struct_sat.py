#!/usr/bin/env python3
"""Structured block-circulant SAT assault for R(3,3,3,3) at N=52."""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple


def build_block_circulant_orbits(
    num_blocks: int, block_len: int
) -> Tuple[int, List[List[int]], int]:
    """Assign symmetric block-circulant orbit IDs to all edges of K_{num_blocks*block_len}."""
    n = num_blocks * block_len
    orbit_map: Dict[Tuple[int, int, int], int] = {}
    edge_orbit = [[-1] * n for _ in range(n)]

    def canonical_key(u: int, v: int) -> Tuple[int, int, int]:
        bu, xu = divmod(u, block_len)
        bv, xv = divmod(v, block_len)
        if bu == bv:
            d = (xv - xu) % block_len
            d = min(d, block_len - d)
            return (bu, bv, d)
        if bu > bv:
            bu, xu, bv, xv = bv, xv, bu, xu
        d = (xv - xu) % block_len
        return (bu, bv, d)

    for u in range(n):
        for v in range(u + 1, n):
            key = canonical_key(u, v)
            oid = orbit_map.get(key)
            if oid is None:
                oid = len(orbit_map)
                orbit_map[key] = oid
            edge_orbit[u][v] = oid
            edge_orbit[v][u] = oid

    return n, edge_orbit, len(orbit_map)


def build_cnf(num_blocks: int, block_len: int) -> Tuple[int, int, List[List[int]], List[List[int]]]:
    """Build exact 4-color triangle-free CNF over block-circulant edge orbits."""
    n, edge_orbit, num_orbits = build_block_circulant_orbits(num_blocks, block_len)

    # Deduplicate orbit triples (o1 <= o2 <= o3) that appear as triangles in K_n.
    tri_orbits = set()
    for u in range(n):
        eu = edge_orbit[u]
        for v in range(u + 1, n):
            o_uv = eu[v]
            ev = edge_orbit[v]
            for w in range(v + 1, n):
                o_uw = eu[w]
                o_vw = ev[w]
                a, b, c = o_uv, o_uw, o_vw
                if a > b:
                    a, b = b, a
                if b > c:
                    b, c = c, b
                if a > b:
                    a, b = b, a
                tri_orbits.add((a, b, c))

    def var(oid: int, col: int) -> int:
        return oid * 4 + col + 1

    clauses: List[List[int]] = []
    # Exactly one color in {0..3} per orbit
    for oid in range(num_orbits):
        clauses.append([var(oid, c) for c in range(4)])
        for c1 in range(4):
            for c2 in range(c1 + 1, 4):
                clauses.append([-var(oid, c1), -var(oid, c2)])

    # WLOG color-permutation symmetry breaking
    if num_orbits >= 1:
        clauses.append([var(0, 0)])
    if num_orbits >= 2:
        clauses.append([-var(1, 2)])
        clauses.append([-var(1, 3)])

    # No monochromatic triangle in any color c in {0..3}
    for a, b, c_oid in sorted(tri_orbits):
        for col in range(4):
            lits = sorted({-var(a, col), -var(b, col), -var(c_oid, col)})
            clauses.append(lits)

    num_vars = num_orbits * 4
    return num_vars, num_orbits, clauses, edge_orbit


def write_dimacs(path: Path, num_vars: int, clauses: List[List[int]]) -> None:
    lines = [f"p cnf {num_vars} {len(clauses)}\n"]
    lines.extend(" ".join(str(x) for x in cl) + " 0\n" for cl in clauses)
    path.write_text("".join(lines), encoding="utf-8")


def run_sat(
    cnf_path: Path, solver: str, timeout_s: int
) -> Tuple[str, float, Optional[List[int]], str]:
    t0 = time.perf_counter()
    proc = subprocess.run(
        ["sat-run", "--solver", solver, "--timeout", str(timeout_s), str(cnf_path)],
        capture_output=True,
        text=True,
    )
    elapsed = time.perf_counter() - t0
    out = proc.stdout + "\n" + proc.stderr
    if proc.returncode == 10 or "SATISFIABLE" in out and "UNSATISFIABLE" not in out:
        vals: List[int] = []
        for line in out.splitlines():
            if line.startswith("v "):
                for tok in line[2:].split():
                    v = int(tok)
                    if v != 0:
                        vals.append(v)
        return "SAT", elapsed, vals, out.strip()
    if proc.returncode == 20 or "UNSATISFIABLE" in out:
        return "UNSAT", elapsed, None, out.strip()
    return f"TIMEOUT_OR_UNKNOWN(rc={proc.returncode})", elapsed, None, out.strip()


def verify_witness(
    num_blocks: int, block_len: int, edge_orbit: List[List[int]], num_orbits: int, vals: List[int]
) -> Tuple[bool, int, List[List[int]]]:
    pos = {v for v in vals if v > 0}
    orbit_col = [-1] * num_orbits
    for oid in range(num_orbits):
        for c in range(4):
            if (oid * 4 + c + 1) in pos:
                orbit_col[oid] = c
                break
    n = num_blocks * block_len
    mat = [[-1] * n for _ in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            c = orbit_col[edge_orbit[u][v]]
            mat[u][v] = c
            mat[v][u] = c
    mono = 0
    for u in range(n):
        mu = mat[u]
        for v in range(u + 1, n):
            c = mu[v]
            mv = mat[v]
            for w in range(v + 1, n):
                if mu[w] == c and mv[w] == c:
                    mono += 1
    return (mono == 0 and all(c in (0, 1, 2, 3) for c in orbit_col)), mono, mat


def main() -> int:
    families = [
        ("Z52_1block", 1, 52),
        ("Z26xZ2_2block_circulant", 2, 26),
        ("Z13xZ4_4block_circulant", 4, 13),
    ]
    out_json = Path("/path/to/user/Documents/nature/MATH/build/r3333_struct_sat.json")
    out_json.parent.mkdir(parents=True, exist_ok=True)
    results = []
    sat_witness = None

    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        for name, nb, bl in families:
            num_vars, num_orbits, clauses, edge_orbit = build_cnf(nb, bl)
            cnf_path = td_path / f"{name}.cnf"
            write_dimacs(cnf_path, num_vars, clauses)
            status, elapsed, vals, raw_tail = run_sat(cnf_path, "kissat", 60)
            if status.startswith("TIMEOUT"):
                status2, elapsed2, vals2, raw2 = run_sat(cnf_path, "cadical", 60)
                status = f"{status} / cadical:{status2}"
                elapsed += elapsed2
                if status2 == "SAT":
                    status, vals, raw_tail = "SAT", vals2, raw2
                elif status2 == "UNSAT":
                    status, vals, raw_tail = "UNSAT", None, raw2
            entry = {
                "family": name,
                "num_blocks": nb,
                "block_len": bl,
                "n": nb * bl,
                "num_orbits": num_orbits,
                "num_vars": num_vars,
                "num_clauses": len(clauses),
                "status": status,
                "elapsed_s": round(elapsed, 4),
            }
            if status == "SAT" and vals is not None:
                ok, mono, mat = verify_witness(nb, bl, edge_orbit, num_orbits, vals)
                entry["verified_zero_triangles"] = ok
                entry["monochromatic_triangles"] = mono
                if ok and sat_witness is None:
                    sat_witness = {"family": name, "matrix": mat}
            results.append(entry)
            print(
                f"[R3333-SAT] {name}: orbits={num_orbits} vars={num_vars} clauses={len(clauses)} "
                f"status={status} elapsed={elapsed:.3f}s"
            )
            if sat_witness is not None:
                break

    payload = {
        "gap_id": "ramsey-r3333",
        "target_n": 52,
        "results": results,
        "witness_found": sat_witness is not None,
    }
    if sat_witness is not None:
        payload["witness"] = sat_witness
    out_json.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_json} (witness_found={sat_witness is not None})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
