#!/usr/bin/env python3
"""
MATH Ramsey & Schur Frontier Verifier + Bounded Search Runner
=============================================================
Covers:
  1. `mined-rado3-2-2-1`: Lean 4 universal proof check + exhaustive numerical check
     for all 1 <= x <= y with 2x + 2y <= 200000 (2.5e9 ordered pairs).
  2. `weak-schur-ws4` ([66, 67]): Multi-start WalkSAT/Tabu constructive search on N=66,67
     + parallel CaDiCaL cube-and-conquer (<=25s per invocation, <=85s total) over
     symmetry-reduced {1..10} weak-Schur 4-colorings.
  3. `schur-s6` ([536, 1836]): Verified S(6)>=481 baseline + palindromic SAT +
     modular-template + WalkSAT/Tabu search above N=536 (<=45s budget) with
     independent 0-monochromatic triple verification.

Writes structured report to `MATH/build/ramsey_frontier_results.json`.
"""

from __future__ import annotations

import concurrent.futures
import hashlib
import json
import math
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from typing import Dict, List, Optional, Tuple

MATH_ROOT = pathlib.Path(__file__).resolve().parent.parent
BUILD_DIR = MATH_ROOT / "build"
RESULTS_PATH = BUILD_DIR / "ramsey_frontier_results.json"
HELPER_BIN = BUILD_DIR / "rado_schur_helper"

MAX_SOLVER_CALL_S = 24.0  # Strictly <= 25s per solver invocation

HELPER_C_SRC = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct {
    int a, b, c;
} Triple;

static inline uint64_t xorshift64(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    return *s = x;
}

static int cmd_rado_check(int max_z) {
    int half = max_z / 2;
    uint8_t *col = calloc((size_t)(max_z + 1), sizeof(uint8_t));
    if (!col) return 2;
    for (int n = 1; n <= max_z; n++) {
        int lg = 31 - __builtin_clz((unsigned)n);
        col[n] = (uint8_t)(lg % 3);
    }
    uint64_t checked = 0;
    uint64_t violations = 0;
    for (int x = 1; x <= half / 2; x++) {
        uint8_t cx = col[x];
        int ymax = half - x;
        for (int y = x; y <= ymax; y++) {
            checked++;
            if (cx == col[y] && cx == col[2 * x + 2 * y]) {
                violations++;
            }
        }
    }
    free(col);
    printf("checked=%llu violations=%llu\n",
           (unsigned long long)checked, (unsigned long long)violations);
    return violations == 0 ? 0 : 1;
}

static int cmd_localsearch(int N, int K, int weak, int sym_sum,
                           uint64_t max_steps, uint64_t seed, double max_secs) {
    struct timespec ts0;
    clock_gettime(CLOCK_MONOTONIC, &ts0);
    int *rep = malloc((size_t)(N + 1) * sizeof(int));
    int *rep_id = malloc((size_t)(N + 1) * sizeof(int));
    int nvars = 0;
    for (int i = 1; i <= N; i++) {
        int r = (sym_sum > 0 && i < sym_sum && sym_sum - i < i) ? (sym_sum - i) : i;
        rep[i] = r;
        if (r == i) {
            rep_id[i] = ++nvars;
        } else {
            rep_id[i] = rep_id[r];
        }
    }

    int cap = N * N + 16;
    Triple *triples = malloc((size_t)cap * sizeof(Triple));
    int nt = 0;
    for (int x = 1; x <= N; x++) {
        for (int y = (weak ? x + 1 : x); x + y <= N; y++) {
            triples[nt++] = (Triple){rep_id[x], rep_id[y], rep_id[x + y]};
        }
    }

    int *deg = calloc((size_t)(nvars + 1), sizeof(int));
    for (int t = 0; t < nt; t++) {
        deg[triples[t].a]++;
        if (triples[t].b != triples[t].a) deg[triples[t].b]++;
        if (triples[t].c != triples[t].a && triples[t].c != triples[t].b) deg[triples[t].c]++;
    }
    int **adj = malloc((size_t)(nvars + 1) * sizeof(int *));
    int *pos = calloc((size_t)(nvars + 1), sizeof(int));
    for (int i = 1; i <= nvars; i++) adj[i] = malloc((size_t)deg[i] * sizeof(int));
    for (int t = 0; t < nt; t++) {
        int a = triples[t].a, b = triples[t].b, c = triples[t].c;
        adj[a][pos[a]++] = t;
        if (b != a) adj[b][pos[b]++] = t;
        if (c != a && c != b) adj[c][pos[c]++] = t;
    }

    int *col = malloc((size_t)(nvars + 1) * sizeof(int));
    int *best_col = malloc((size_t)(nvars + 1) * sizeof(int));
    int *tabu = calloc((size_t)((nvars + 1) * K), sizeof(int));
    int *var_conf = calloc((size_t)(nvars + 1), sizeof(int));
    int *conf_vars = malloc((size_t)(nvars + 1) * sizeof(int));

    int global_best = 1 << 30;
    uint64_t rng = seed ? seed : 0x9e3779b97f4a7c15ULL;
    uint64_t step = 0;

    while (step < max_steps && global_best > 0) {
        for (int i = 1; i <= nvars; i++) col[i] = (int)(xorshift64(&rng) % (uint64_t)K);
        col[1] = 0;
        memset(tabu, 0, (size_t)((nvars + 1) * K) * sizeof(int));
        int cur_conf = 0;
        memset(var_conf, 0, (size_t)(nvars + 1) * sizeof(int));
        for (int t = 0; t < nt; t++) {
            int a = triples[t].a, b = triples[t].b, c = triples[t].c;
            if (col[a] == col[b] && col[b] == col[c]) {
                cur_conf++;
                var_conf[a]++;
                if (b != a) var_conf[b]++;
                if (c != a && c != b) var_conf[c]++;
            }
        }
        if (cur_conf < global_best) {
            global_best = cur_conf;
            memcpy(best_col, col, (size_t)(nvars + 1) * sizeof(int));
        }

        uint64_t local_limit = step + 200000;
        if (local_limit > max_steps) local_limit = max_steps;
        int iter = 0;
        while (step < local_limit && cur_conf > 0) {
            if ((step & 4095ULL) == 0) {
                struct timespec ts_now;
                clock_gettime(CLOCK_MONOTONIC, &ts_now);
                double dt = (double)(ts_now.tv_sec - ts0.tv_sec) +
                            1e-9 * (double)(ts_now.tv_nsec - ts0.tv_nsec);
                if (dt >= max_secs) {
                    max_steps = step;
                    break;
                }
            }
            step++;
            iter++;
            int ncv = 0;
            for (int i = 2; i <= nvars; i++) {
                if (var_conf[i] > 0) conf_vars[ncv++] = i;
            }
            if (ncv == 0) break;

            int chosen_v = -1, chosen_c = -1, chosen_delta = 1 << 30;
            if ((xorshift64(&rng) % 100) < 6) {
                chosen_v = conf_vars[xorshift64(&rng) % (uint64_t)ncv];
                int old_c = col[chosen_v];
                chosen_c = (old_c + 1 + (int)(xorshift64(&rng) % (uint64_t)(K - 1))) % K;
                chosen_delta = 0;
            } else {
                int cap_vars = ncv < 32 ? ncv : 32;
                int best_tie = 0;
                for (int s = 0; s < cap_vars; s++) {
                    int v = (ncv <= 32) ? conf_vars[s] : conf_vars[xorshift64(&rng) % (uint64_t)ncv];
                    int old_c = col[v];
                    int cnt[16] = {0};
                    for (int k = 0; k < deg[v]; k++) {
                        Triple tr = triples[adj[v][k]];
                        int va = (tr.a == v), vb = (tr.b == v), vc = (tr.c == v);
                        int nself = va + vb + vc;
                        if (nself == 3) {
                            for (int c = 0; c < K; c++) cnt[c]++;
                        } else if (nself == 2) {
                            int other = !va ? col[tr.a] : (!vb ? col[tr.b] : col[tr.c]);
                            cnt[other]++;
                        } else {
                            int c1 = va ? col[tr.b] : col[tr.a];
                            int c2 = vc ? col[tr.b] : col[tr.c];
                            if (c1 == c2) cnt[c1]++;
                        }
                    }
                    for (int c = 0; c < K; c++) {
                        if (c == old_c) continue;
                        int delta = cnt[c] - cnt[old_c];
                        if (tabu[v * K + c] > iter && cur_conf + delta >= global_best) continue;
                        if (delta < chosen_delta) {
                            chosen_delta = delta;
                            chosen_v = v;
                            chosen_c = c;
                            best_tie = 1;
                        } else if (delta == chosen_delta) {
                            best_tie++;
                            if ((xorshift64(&rng) % (uint64_t)best_tie) == 0) {
                                chosen_v = v;
                                chosen_c = c;
                            }
                        }
                    }
                }
                if (chosen_v == -1) {
                    chosen_v = conf_vars[xorshift64(&rng) % (uint64_t)ncv];
                    chosen_c = (col[chosen_v] + 1) % K;
                }
            }
            int old_c = col[chosen_v];
            for (int k = 0; k < deg[chosen_v]; k++) {
                Triple tr = triples[adj[chosen_v][k]];
                int was = (col[tr.a] == col[tr.b] && col[tr.b] == col[tr.c]);
                col[chosen_v] = chosen_c;
                int now = (col[tr.a] == col[tr.b] && col[tr.b] == col[tr.c]);
                col[chosen_v] = old_c;
                int diff = now - was;
                if (diff != 0) {
                    cur_conf += diff;
                    var_conf[tr.a] += diff;
                    if (tr.b != tr.a) var_conf[tr.b] += diff;
                    if (tr.c != tr.a && tr.c != tr.b) var_conf[tr.c] += diff;
                }
            }
            col[chosen_v] = chosen_c;
            tabu[chosen_v * K + old_c] = iter + 8 + (int)(xorshift64(&rng) % 7);
            if (cur_conf < global_best) {
                global_best = cur_conf;
                memcpy(best_col, col, (size_t)(nvars + 1) * sizeof(int));
            }
        }
    }

    printf("best_conf=%d steps=%llu col=", global_best, (unsigned long long)step);
    for (int i = 1; i <= N; i++) {
        printf("%d", best_col[rep_id[i]]);
    }
    printf("\n");

    for (int i = 1; i <= nvars; i++) free(adj[i]);
    free(adj); free(pos); free(deg); free(triples);
    free(col); free(best_col); free(tabu); free(var_conf); free(conf_vars);
    free(rep); free(rep_id);
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    if (strcmp(argv[1], "rado-check") == 0 && argc == 3) {
        return cmd_rado_check(atoi(argv[2]));
    }
    if (strcmp(argv[1], "localsearch") == 0 && argc == 9) {
        return cmd_localsearch(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]),
                               atoi(argv[5]), strtoull(argv[6], NULL, 10),
                               strtoull(argv[7], NULL, 10), atof(argv[8]));
    }
    return 2;
}
"""


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def ensure_helper() -> pathlib.Path:
    BUILD_DIR.mkdir(parents=True, exist_ok=True)
    src_path = BUILD_DIR / "rado_schur_helper.c"
    src_path.write_text(HELPER_C_SRC, encoding="utf-8")
    subprocess.run(
        ["clang", "-O3", "-Wall", "-Wextra", "-Werror", str(src_path), "-o", str(HELPER_BIN)],
        check=True,
    )
    return HELPER_BIN


def verify_schur_coloring(col_1based: List[int], N: int, K: int, weak: bool) -> Tuple[bool, int]:
    """Independent Python verifier checking 0 monochromatic triples."""
    if len(col_1based) < N + 1:
        return False, -1
    for i in range(1, N + 1):
        if not (0 <= col_1based[i] < K):
            return False, -1
    bad = 0
    for x in range(1, N + 1):
        cx = col_1based[x]
        start_y = x + 1 if weak else x
        for y in range(start_y, N + 1):
            z = x + y
            if z > N:
                break
            if cx == col_1based[y] == col_1based[z]:
                bad += 1
    return bad == 0, bad


def run_rado_verification() -> Dict:
    print("[1/3] Verifying mined-rado3-2-2-1 (Lean 4 + exhaustive 2x+2y <= 200000)...")
    lean_src = MATH_ROOT / "Math" / "RadoInfiniteCert.lean"
    lean_olean = BUILD_DIR / "lean" / "Math" / "RadoInfiniteCert.olean"
    assert lean_src.exists(), f"Missing {lean_src}"

    # Verify Lean module compiles cleanly and passes leanchecker
    lean_bin = os.environ.get("LEAN", str(pathlib.Path.home() / ".elan" / "bin" / "lean"))
    lc_bin = os.environ.get("LEANCHECKER", str(pathlib.Path.home() / ".elan" / "bin" / "leanchecker"))
    lean_search = f"{BUILD_DIR / 'lean'}:{(MATH_ROOT.parent / 'FLOW' / 'build' / 'lean')}"
    env = dict(os.environ)
    env["LEAN_PATH"] = lean_search

    if not lean_olean.exists():
        (BUILD_DIR / "lean" / "Math").mkdir(parents=True, exist_ok=True)
        subprocess.run(
            [lean_bin, "-DwarningAsError=true", "-R", ".", "-o", str(lean_olean), str(lean_src)],
            cwd=str(MATH_ROOT),
            env=env,
            check=True,
        )
    lc = subprocess.run(
        [lc_bin, "Math.RadoInfiniteCert"],
        cwd=str(MATH_ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=True,
    )

    t0 = time.time()
    num_res = subprocess.run(
        [str(HELPER_BIN), "rado-check", "200000"],
        capture_output=True,
        text=True,
        check=True,
        timeout=MAX_SOLVER_CALL_S,
    )
    dt_num = time.time() - t0
    m = re.search(r"checked=(\d+)\s+violations=(\d+)", num_res.stdout)
    assert m, f"Unexpected rado-check output: {num_res.stdout}"
    checked_pairs = int(m.group(1))
    violations = int(m.group(2))
    assert violations == 0 and checked_pairs == 2_500_000_000

    # Also spot-check in pure Python directly for 2x+2y <= 1000
    py_checked = 0
    for x in range(1, 251):
        cx = (x.bit_length() - 1) % 3
        for y in range(x, 501 - x):
            z = 2 * x + 2 * y
            py_checked += 1
            assert not (cx == ((y.bit_length() - 1) % 3) == ((z.bit_length() - 1) % 3))

    return {
        "gap_id": "mined-rado3-2-2-1",
        "equation": "2x + 2y = z",
        "colors": 3,
        "status": "PROVED_INFINITE",
        "range": "[128, infinity)",
        "lean_module": "Math.RadoInfiniteCert",
        "lean_theorems": [
            "Math.RadoInfiniteCert.radoColor_lt_three",
            "Math.RadoInfiniteCert.rado221_no_mono",
            "Math.RadoInfiniteCert.rado3_2_2_1_infinite",
        ],
        "leanchecker_verified": lc.returncode == 0,
        "witness_paths": [
            {
                "path": "Math/RadoInfiniteCert.lean",
                "sha256": sha256_file(lean_src),
            },
            {
                "path": "build/lean/Math/RadoInfiniteCert.olean",
                "sha256": sha256_file(lean_olean),
            },
        ],
        "numerical_verification": {
            "bound_z_max": 200000,
            "ordered_pairs_x_le_y_checked": checked_pairs,
            "python_spot_pairs_checked": py_checked,
            "violations": violations,
            "elapsed_s": round(dt_num, 3),
        },
    }


def _ls_worker(args: Tuple[int, int, int, int, int, int, float]) -> Tuple[int, int, str]:
    N, K, weak, sym_sum, steps, seed, max_secs = args
    r = subprocess.run(
        [
            str(HELPER_BIN),
            "localsearch",
            str(N),
            str(K),
            str(weak),
            str(sym_sum),
            str(steps),
            str(seed),
            f"{max_secs:.2f}",
        ],
        capture_output=True,
        text=True,
        check=True,
        timeout=MAX_SOLVER_CALL_S,
    )
    m = re.search(r"best_conf=(\d+)\s+steps=(\d+)\s+col=([0-9]+)", r.stdout)
    assert m, f"Unexpected localsearch output: {r.stdout}"
    return int(m.group(1)), int(m.group(2)), m.group(3)


def generate_ws4_prefixes(k: int = 10) -> List[Tuple[int, ...]]:
    cols = [0] * (k + 1)
    out: List[Tuple[int, ...]] = []

    def dfs(i: int, max_c: int) -> None:
        if i > k:
            out.append(tuple(cols[1:]))
            return
        limit = min(3, max_c + 1)
        for c in range(limit + 1):
            ok = True
            for x in range(1, (i + 1) // 2):
                y = i - x
                if x < y and cols[x] == c and cols[y] == c:
                    ok = False
                    break
            if ok:
                cols[i] = c
                dfs(i + 1, max(max_c, c))

    cols[1] = 0
    dfs(2, 0)
    return out


def _solve_ws4_cube_batch(args: Tuple[int, List[Tuple[int, ...]], float]) -> Dict:
    batch_id, cubes, solver_timeout = args
    N = 67
    def v(i: int, c: int) -> int:
        return 4 * (i - 1) + c + 1

    lines = ["p inccnf"]
    for i in range(1, N + 1):
        lines.append(f"{v(i,0)} {v(i,1)} {v(i,2)} {v(i,3)} 0")
        for c1 in range(4):
            for c2 in range(c1 + 1, 4):
                lines.append(f"-{v(i,c1)} -{v(i,c2)} 0")
    for x in range(1, N + 1):
        for y in range(x + 1, N + 1):
            z = x + y
            if z > N:
                break
            for c in range(4):
                lines.append(f"-{v(x,c)} -{v(y,c)} -{v(z,c)} 0")
    for p in cubes:
        lines.append("a " + " ".join(str(v(idx, c)) for idx, c in enumerate(p, 1)) + " 0")

    t0 = time.time()
    timed_out = False
    stdout = ""
    with tempfile.NamedTemporaryFile(suffix=".inccnf", mode="w") as f:
        f.write("\n".join(lines) + "\n")
        f.flush()
        try:
            r = subprocess.run(
                ["cadical", "-t", str(int(solver_timeout)), f.name],
                capture_output=True,
                text=True,
                timeout=MAX_SOLVER_CALL_S,
            )
            stdout = r.stdout
        except subprocess.TimeoutExpired as exc:
            timed_out = True
            stdout = (exc.stdout or "") if isinstance(exc.stdout, str) else ""
    dt = time.time() - t0

    unsat = 0
    sat = 0
    for line in stdout.splitlines():
        if line.startswith("c CUBE "):
            if "UNSATISFIABLE" in line:
                unsat += 1
            elif "SATISFIABLE" in line:
                sat += 1
    unk = len(cubes) - unsat - sat
    return {
        "batch_id": batch_id,
        "total": len(cubes),
        "unsat": unsat,
        "sat": sat,
        "unknown": unk,
        "timed_out": timed_out or (unk > 0),
        "elapsed_s": round(dt, 3),
    }


def run_ws4_hunt() -> Dict:
    print("[2/3] Running weak-schur-ws4 ([66, 67]) constructive + cube-and-conquer hunt...")
    workers = min(8, os.cpu_count() or 4)

    # (a1) Confirm N=66 constructive witness
    t0 = time.time()
    n66_witness: Optional[List[int]] = None
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        tasks = [(66, 4, 1, 0, 1_500_000, 1000 + w, 8.0) for w in range(workers)]
        for conf, steps, col_str in ex.map(_ls_worker, tasks):
            if conf == 0 and n66_witness is None:
                cand = [0] + [int(ch) for ch in col_str]
                ok, bad = verify_schur_coloring(cand, 66, 4, weak=True)
                if ok and bad == 0:
                    n66_witness = cand

    witness_entries = []
    if n66_witness is not None:
        w66_path = BUILD_DIR / "ws4_n66_witness.json"
        w66_path.write_text(
            json.dumps({"N": 66, "K": 4, "weak": True, "coloring_1based": n66_witness[1:]}, indent=2) + "\n",
            encoding="utf-8",
        )
        witness_entries.append({"path": "build/ws4_n66_witness.json", "sha256": sha256_file(w66_path)})

    # (a2) Multi-start local search on N=67
    best_n67_conf = 1 << 30
    best_n67_col = ""
    total_n67_steps = 0
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        tasks = [(67, 4, 1, 0, 2_500_000, 2000 + w, 10.0) for w in range(workers)]
        for conf, steps, col_str in ex.map(_ls_worker, tasks):
            total_n67_steps += steps
            if conf < best_n67_conf:
                best_n67_conf = conf
                best_n67_col = col_str
    ls_dt = time.time() - t0

    n67_sat_witness: Optional[List[int]] = None
    if best_n67_conf == 0 and best_n67_col:
        cand = [0] + [int(ch) for ch in best_n67_col]
        ok, bad = verify_schur_coloring(cand, 67, 4, weak=True)
        if ok and bad == 0:
            n67_sat_witness = cand

    # (b) Parallel cube-and-conquer SAT splitting on symmetry-reduced {1..10} colorings
    cubes = generate_ws4_prefixes(10)
    total_cubes = len(cubes)
    batch_size = 20
    batches = [
        (idx, cubes[i : i + batch_size], 18.0)
        for idx, i in enumerate(range(0, total_cubes, batch_size))
    ]

    sat_t0 = time.time()
    sat_budget_s = 78.0  # Strictly within <= 90s total budget
    cubes_unsat = 0
    cubes_sat = 0
    cubes_timed_out = 0
    batches_run = 0
    max_call_s = 0.0

    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        pending = set()
        batch_iter = iter(batches)
        for _ in range(workers):
            try:
                b = next(batch_iter)
                pending.add(ex.submit(_solve_ws4_cube_batch, b))
            except StopIteration:
                break

        while pending:
            done, pending = concurrent.futures.wait(
                pending, timeout=1.0, return_when=concurrent.futures.FIRST_COMPLETED
            )
            for fut in done:
                res = fut.result()
                batches_run += 1
                cubes_unsat += res["unsat"]
                cubes_sat += res["sat"]
                cubes_timed_out += res["unknown"]
                if res["elapsed_s"] > max_call_s:
                    max_call_s = res["elapsed_s"]
            if time.time() - sat_t0 < sat_budget_s:
                while len(pending) < workers:
                    try:
                        b = next(batch_iter)
                        pending.add(ex.submit(_solve_ws4_cube_batch, b))
                    except StopIteration:
                        break
            else:
                # Drain already-launched <=18s jobs cleanly
                for fut in concurrent.futures.as_completed(pending):
                    res = fut.result()
                    batches_run += 1
                    cubes_unsat += res["unsat"]
                    cubes_sat += res["sat"]
                    cubes_timed_out += res["unknown"]
                    if res["elapsed_s"] > max_call_s:
                        max_call_s = res["elapsed_s"]
                pending.clear()
                break

    sat_dt = time.time() - sat_t0
    cubes_unexplored = total_cubes - (cubes_unsat + cubes_sat + cubes_timed_out)

    if n67_sat_witness is not None:
        status = "NEW_RECORD"
    elif cubes_unsat == total_cubes and cubes_sat == 0:
        status = "EXACT_UNSAT_PROVED"
    else:
        status = "BOUND_CONFIRMED/DEAD_END"

    return {
        "gap_id": "weak-schur-ws4",
        "equation": "x + y = z (x < y)",
        "colors": 4,
        "status": status,
        "range": "[66, 67]",
        "witness_paths": witness_entries,
        "lean_theorems": [],
        "local_search_telemetry": {
            "n66_confirmed_zero_conflicts": n66_witness is not None,
            "n67_total_steps": total_n67_steps,
            "n67_best_conflicts": best_n67_conf,
            "elapsed_s": round(ls_dt, 3),
        },
        "sat_cube_and_conquer": {
            "solver": "cadical (p inccnf)",
            "prefix_length": 10,
            "symmetry_reduction": "S4 canonical first-appearance ordering on {1..10}",
            "total_cubes": total_cubes,
            "batches_dispatched": batches_run,
            "cubes_unsat": cubes_unsat,
            "cubes_sat": cubes_sat,
            "cubes_timed_out": cubes_timed_out,
            "cubes_unexplored_budget": cubes_unexplored,
            "per_invocation_limit_s": 18.0,
            "max_invocation_s": round(max_call_s, 3),
            "total_budget_limit_s": 90.0,
            "elapsed_s": round(sat_dt, 3),
        },
    }


def verify_s6_481_from_lean() -> bool:
    txt = (MATH_ROOT / "Math" / "ExtremalWitnesses.lean").read_text(encoding="utf-8")
    m = re.search(r"def schur5Mask : Nat := (\d+)", txt)
    assert m, "schur5Mask not found in Math/ExtremalWitnesses.lean"
    mask = int(m.group(1))
    s5 = [(mask >> (3 * n)) & 7 for n in range(161)]
    col = [0] * 482
    for i in range(1, 161):
        col[i] = s5[i]
    for i in range(161, 322):
        col[i] = 5
    for i in range(322, 482):
        col[i] = s5[482 - i]
    ok, bad = verify_schur_coloring(col, 481, 6, weak=False)
    assert ok and bad == 0
    return True


def _run_pal_s6_sat(N: int, sym_sum: int, solver: str, timeout_s: int) -> Dict:
    def rep(i: int) -> int:
        return min(i, sym_sum - i) if i < sym_sum else i

    reps = sorted({rep(i) for i in range(1, N + 1)})
    rep_idx = {r: idx for idx, r in enumerate(reps)}
    nvars = 6 * len(reps)

    def v(i: int, c: int) -> int:
        return 6 * rep_idx[rep(i)] + c + 1

    clauses = []
    for r in reps:
        clauses.append(" ".join(str(6 * rep_idx[r] + c + 1) for c in range(6)) + " 0")
        for c1 in range(6):
            for c2 in range(c1 + 1, 6):
                clauses.append(f"-{6 * rep_idx[r] + c1 + 1} -{6 * rep_idx[r] + c2 + 1} 0")
    clauses.append(f"{v(1, 0)} 0")
    seen = set()
    for x in range(1, N + 1):
        for y in range(x, N + 1):
            z = x + y
            if z > N:
                break
            rx, ry, rz = rep(x), rep(y), rep(z)
            key = tuple(sorted((rx, ry, rz)))
            if key in seen:
                continue
            seen.add(key)
            for c in range(6):
                lits = sorted({v(rx, c), v(ry, c), v(rz, c)})
                clauses.append(" ".join(f"-{l}" for l in lits) + " 0")

    t0 = time.time()
    result = "UNKNOWN"
    witness = None
    with tempfile.NamedTemporaryFile(suffix=".cnf", mode="w") as f:
        f.write(f"p cnf {nvars} {len(clauses)}\n")
        f.write("\n".join(clauses) + "\n")
        f.flush()
        cmd = [solver]
        if solver == "kissat":
            cmd.append(f"--time={timeout_s}")
        else:
            cmd.extend(["-t", str(timeout_s)])
        cmd.append(f.name)
        try:
            r = subprocess.run(cmd, capture_output=True, text=True, timeout=MAX_SOLVER_CALL_S)
            if r.returncode == 10:
                result = "SAT"
                vals = set()
                for line in r.stdout.splitlines():
                    if line.startswith("v "):
                        for tok in line.split()[1:]:
                            lit = int(tok)
                            if lit > 0:
                                vals.add(lit)
                col = [0] * (N + 1)
                for i in range(1, N + 1):
                    for c in range(6):
                        if v(i, c) in vals:
                            col[i] = c
                            break
                witness = col
            elif r.returncode == 20:
                result = "UNSAT"
        except subprocess.TimeoutExpired:
            result = "TIMEOUT"
    return {
        "N": N,
        "sym_sum": sym_sum,
        "solver": solver,
        "vars": nvars,
        "clauses": len(clauses),
        "result": result,
        "elapsed_s": round(time.time() - t0, 3),
        "witness": witness,
    }


def run_schur_s6_hunt() -> Dict:
    print("[3/3] Running schur-s6 ([536, 1836]) bounded hunt (<=45s)...")
    t_start = time.time()
    s6_481_ok = verify_s6_481_from_lean()

    # Modular / logarithmic / p-adic template sweep on N=537
    template_best = 1 << 30
    template_tested = 0
    for base in range(2, 10):
        col = [0] + [int(math.log(n, base)) % 6 for n in range(1, 538)]
        _, bad = verify_schur_coloring(col, 537, 6, weak=False)
        template_tested += 1
        template_best = min(template_best, bad)
    for mod in range(7, 45):
        col = [0] + [(n % mod) % 6 for n in range(1, 538)]
        _, bad = verify_schur_coloring(col, 537, 6, weak=False)
        template_tested += 1
        template_best = min(template_best, bad)

    # Palindromic SAT attempts (<= 10s each, strictly <= 25s)
    sat_runs = []
    sat_witness: Optional[List[int]] = None
    for solver in ["kissat", "cadical"]:
        res = _run_pal_s6_sat(537, 538, solver, 10)
        w_cand = res.pop("witness", None)
        if res["result"] == "SAT" and w_cand is not None and sat_witness is None:
            ok, bad = verify_schur_coloring(w_cand, 537, 6, weak=False)
            if ok and bad == 0:
                sat_witness = w_cand
        sat_runs.append(res)

    # Parallel WalkSAT/Tabu on N=537 (4 unconstrained + 4 palindromic sym=538, ~10s)
    workers = min(8, os.cpu_count() or 4)
    best_unconstrained = 1 << 30
    best_palindromic = 1 << 30
    best_col_str = ""
    total_steps = 0
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        tasks = []
        for w in range(workers):
            sym = 0 if (w % 2 == 0) else 538
            tasks.append((537, 6, 0, sym, 300_000, 3000 + w, 10.0))
        for idx, (conf, steps, col_str) in enumerate(ex.map(_ls_worker, tasks)):
            total_steps += steps
            if idx % 2 == 0:
                if conf < best_unconstrained:
                    best_unconstrained = conf
                    if conf < best_palindromic:
                        best_col_str = col_str
            else:
                if conf < best_palindromic:
                    best_palindromic = conf
                    if conf < best_unconstrained:
                        best_col_str = col_str

    best_conf = 0 if sat_witness is not None else min(best_unconstrained, best_palindromic)
    verified_new_record = False
    witness_entries = []
    winning_cand = sat_witness
    if winning_cand is None and best_conf == 0 and best_col_str:
        cand = [0] + [int(ch) for ch in best_col_str]
        ok, bad = verify_schur_coloring(cand, 537, 6, weak=False)
        if ok and bad == 0:
            winning_cand = cand
    if winning_cand is not None:
        verified_new_record = True
        w_path = BUILD_DIR / "schur_s6_n537_witness.json"
        w_path.write_text(
            json.dumps({"N": 537, "K": 6, "weak": False, "coloring_1based": winning_cand[1:]}, indent=2) + "\n",
            encoding="utf-8",
        )
        witness_entries.append({"path": "build/schur_s6_n537_witness.json", "sha256": sha256_file(w_path)})

    elapsed = time.time() - t_start
    return {
        "gap_id": "schur-s6",
        "equation": "x + y = z (x <= y)",
        "colors": 6,
        "status": "NEW_RECORD" if verified_new_record else "BOUND_CONFIRMED/DEAD_END",
        "range": "[536, 1836]",
        "witness_paths": witness_entries,
        "lean_theorems": ["Math.ExtremalWitnesses.schur5_witness_160"],
        "baseline_3s5_plus_1_481_verified": s6_481_ok,
        "modular_template_sweep": {
            "templates_tested": template_tested,
            "best_conflicts_n537": template_best,
        },
        "palindromic_sat_n537": sat_runs,
        "local_search_n537": {
            "total_steps": total_steps,
            "best_unconstrained_conflicts": best_unconstrained,
            "best_palindromic_sym538_conflicts": best_palindromic,
            "best_overall_conflicts": best_conf,
        },
        "elapsed_s": round(elapsed, 3),
    }


def main() -> int:
    ensure_helper()
    t0 = time.time()
    rado = run_rado_verification()
    ws4 = run_ws4_hunt()
    s6 = run_schur_s6_hunt()

    payload = {
        "schema_version": "1.0.0",
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "repo": "MATH",
        "total_elapsed_s": round(time.time() - t0, 3),
        "gaps": {
            "mined-rado3-2-2-1": rado,
            "weak-schur-ws4": ws4,
            "schur-s6": s6,
        },
    }
    RESULTS_PATH.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"[DONE] Wrote {RESULTS_PATH} in {payload['total_elapsed_s']}s")
    print(json.dumps(payload, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
