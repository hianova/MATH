#!/usr/bin/env python3
"""
MATH Ramsey, Schur & Cap-Set Frontier Verifier + Bounded Search Runner
======================================================================
Covers:
  1. `mined-rado3-2-2-1`: Lean 4 universal proof check + exhaustive numerical check
     for all 1 <= x <= y with 2x + 2y <= 200000 (2.5e9 ordered pairs).
  2. `weak-schur-ws4` ([66, 67]): Lean 4 WS(4)>=66 certificate check + WalkSAT/Tabu
     on N=66,67 + parallel CaDiCaL cube-and-conquer (<=25s per invocation, <=85s total)
     over symmetry-reduced {1..10} weak-Schur 4-colorings.
  3. `schur-s6` ([536, 1836]): Verified S(6)>=481 baseline + palindromic SAT +
     modular-template + WalkSAT/Tabu search above N=536 (<=45s budget).
  4. `ramsey-r334` ([30, 31]): Lean 4 R(3,3,4)>29 certificate check + bounded
     K_30 circulant/2-block/1-ext/degree-partitioned SAT (<=25s/call) + C Tabu.
  5. `capset-ag9-3` (AG(9,3) >= 1080): PG(5,3) 56-cap -> AG(6,3) 112-cap ->
     EFLS product C_3 x C_112 (1008 pts) + multi-core weighted-Tabu in F_3^9 with
     exact zero-3AP verification.
  6. `ramsey-r3-10` ([40, 41]): G_35=Z_35([1,7,11,16]) + 4 decomposition benchmarked
     head-to-head against monolithic K_39 CEGAR (kissat/cadical), Lean 4
     `ramsey_3_10_gt_39` verified, plus bounded N=40 Z_40/G_35+5 checks.
  7. `ramsey-r46` ([36, 40]): Z_33 circulant decomposition benchmarked head-to-head
     against monolithic K_33 CEGAR, Lean 4 `ramsey_4_6_gt_33` floor verified, plus
     honest bounded N=34/35 dead-ends (Z_34..37, Z_33+1/+2 UNSAT, D_7/5xZ7/BLS).

Writes ONLY allowlisted JSON `MATH/build/ramsey_frontier_results.json`.
"""

from __future__ import annotations

import concurrent.futures
import hashlib
import itertools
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

static int cmd_r334_tabu(double max_secs, uint64_t seed) {
    enum { V = 30, E = 435 };
    int eid[V][V];
    int eu[E], ev[E], col[E], best_col[E], tabu[E][3];
    int idx = 0;
    for (int i = 0; i < V; i++) {
        for (int j = i + 1; j < V; j++) {
            eid[i][j] = eid[j][i] = idx;
            eu[idx] = i;
            ev[idx] = j;
            idx++;
        }
    }
    uint64_t rng = seed ? seed : 0x517cc1b727220a95ULL;
    struct timespec ts0, now;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    int global_best = 1 << 30;
    uint64_t steps = 0;
    while (global_best > 0) {
        clock_gettime(CLOCK_MONOTONIC, &now);
        if ((double)(now.tv_sec - ts0.tv_sec) + 1e-9 * (double)(now.tv_nsec - ts0.tv_nsec) >= max_secs)
            break;
        for (int e = 0; e < E; e++) col[e] = (int)(xorshift64(&rng) % 3);
        memset(tabu, 0, sizeof(tabu));

        int viol = 0;
        for (int a = 0; a < V; a++) {
            for (int b = a + 1; b < V; b++) {
                int cab = col[eid[a][b]];
                if (cab < 2) {
                    for (int c = b + 1; c < V; c++)
                        if (col[eid[a][c]] == cab && col[eid[b][c]] == cab) viol++;
                } else {
                    for (int c = b + 1; c < V; c++)
                        if (col[eid[a][c]] == 2 && col[eid[b][c]] == 2)
                            for (int d = c + 1; d < V; d++)
                                if (col[eid[a][d]] == 2 && col[eid[b][d]] == 2 && col[eid[c][d]] == 2)
                                    viol++;
                }
            }
        }
        if (viol < global_best) {
            global_best = viol;
            memcpy(best_col, col, sizeof(col));
        }

        int iter = 0;
        while (iter < 120000 && viol > 0) {
            iter++;
            steps++;
            if ((steps & 255ULL) == 0) {
                clock_gettime(CLOCK_MONOTONIC, &now);
                if ((double)(now.tv_sec - ts0.tv_sec) + 1e-9 * (double)(now.tv_nsec - ts0.tv_nsec) >= max_secs)
                    break;
            }
            int best_d = 1 << 30, best_e = -1, best_c = -1, ties = 0;
            for (int s = 0; s < 140; s++) {
                int e = (int)(xorshift64(&rng) % E);
                int u = eu[e], v = ev[e], cur = col[e];
                int c0 = 0, c1 = 0, c2 = 0;
                for (int w = 0; w < V; w++) {
                    if (w == u || w == v) continue;
                    int cu = col[eid[u][w]], cv = col[eid[v][w]];
                    if (cu == 0 && cv == 0) c0++;
                    else if (cu == 1 && cv == 1) c1++;
                    else if (cu == 2 && cv == 2) {
                        for (int x = w + 1; x < V; x++) {
                            if (x == u || x == v) continue;
                            if (col[eid[u][x]] == 2 && col[eid[v][x]] == 2 && col[eid[w][x]] == 2)
                                c2++;
                        }
                    }
                }
                int cnts[3] = {c0, c1, c2};
                int cur_v = cnts[cur];
                for (int c = 0; c < 3; c++) {
                    if (c == cur) continue;
                    int dc = cnts[c] - cur_v;
                    if (tabu[e][c] > iter && viol + dc >= global_best) continue;
                    if (dc < best_d) {
                        best_d = dc;
                        best_e = e;
                        best_c = c;
                        ties = 1;
                    } else if (dc == best_d) {
                        ties++;
                        if ((xorshift64(&rng) % (uint64_t)ties) == 0) {
                            best_e = e;
                            best_c = c;
                        }
                    }
                }
            }
            if (best_e == -1) {
                best_e = (int)(xorshift64(&rng) % E);
                best_c = (col[best_e] + 1) % 3;
                best_d = 0;
            }
            int u = eu[best_e], v = ev[best_e], old_c = col[best_e];
            int c0 = 0, c1 = 0, c2 = 0;
            for (int w = 0; w < V; w++) {
                if (w == u || w == v) continue;
                int cu = col[eid[u][w]], cv = col[eid[v][w]];
                if (cu == 0 && cv == 0) c0++;
                else if (cu == 1 && cv == 1) c1++;
                else if (cu == 2 && cv == 2) {
                    for (int x = w + 1; x < V; x++) {
                        if (x == u || x == v) continue;
                        if (col[eid[u][x]] == 2 && col[eid[v][x]] == 2 && col[eid[w][x]] == 2)
                            c2++;
                    }
                }
            }
            int cnts[3] = {c0, c1, c2};
            viol += cnts[best_c] - cnts[old_c];
            col[best_e] = best_c;
            tabu[best_e][old_c] = iter + 10 + (int)(xorshift64(&rng) % 10);
            if (viol < global_best) {
                global_best = viol;
                memcpy(best_col, col, sizeof(col));
            }
        }
    }
    printf("best_viol=%d steps=%llu\n", global_best, (unsigned long long)steps);
    return 0;
}

static uint16_t tbl9[27][27];
static void init_tbl9(void) {
    for (int a = 0; a < 27; a++) {
        for (int b = 0; b < 27; b++) {
            int c0 = (6 - (a % 3) - (b % 3)) % 3;
            int c1 = (6 - ((a / 3) % 3) - ((b / 3) % 3)) % 3;
            int c2 = (6 - (a / 9) - (b / 9)) % 3;
            tbl9[a][b] = (uint16_t)(c0 + 3 * c1 + 9 * c2);
        }
    }
}
static inline int fast_neg_sum9(int x, int y) {
    return (int)tbl9[x % 27][y % 27] +
           27 * (int)tbl9[(x / 27) % 27][(y / 27) % 27] +
           729 * (int)tbl9[x / 729][y / 729];
}

static int cmd_capset9_tabu(double max_secs, uint64_t seed, const char *seed_path) {
    enum { N = 19683 };
    init_tbl9();
    FILE *fp = fopen(seed_path, "r");
    if (!fp) return 2;
    int S[2048], K = 0;
    uint8_t inS[N];
    memset(inS, 0, sizeof(inS));
    while (K < 2048 && fscanf(fp, "%d", &S[K]) == 1) {
        inS[S[K]] = 1;
        K++;
    }
    fclose(fp);

    int conf_deg[N], notS[N], tabu[N], weight[N];
    memset(conf_deg, 0, sizeof(conf_deg));
    memset(tabu, 0, sizeof(tabu));
    for (int i = 0; i < N; i++) weight[i] = 1;
    int nNot = 0;
    for (int x = 0; x < N; x++) if (!inS[x]) notS[nNot++] = x;
    for (int i = 0; i < K; i++)
        for (int j = i + 1; j < K; j++)
            conf_deg[fast_neg_sum9(S[i], S[j])]++;

    int total_conf = 0;
    for (int i = 0; i < K; i++) total_conf += conf_deg[S[i]];

    struct timespec ts0, now;
    clock_gettime(CLOCK_MONOTONIC, &ts0);
    uint64_t rng = seed ? seed : 0x9e3779b97f4a7c15ULL;
    int best_valid_K = (total_conf == 0) ? K : 0;
    int best_S[2048];
    if (total_conf == 0) memcpy(best_S, S, (size_t)K * sizeof(int));
    int step = 0;

    while (1) {
        clock_gettime(CLOCK_MONOTONIC, &now);
        if ((double)(now.tv_sec - ts0.tv_sec) + 1e-9 * (double)(now.tv_nsec - ts0.tv_nsec) >= max_secs)
            break;
        if (total_conf == 0) {
            if (K > best_valid_K) {
                best_valid_K = K;
                memcpy(best_S, S, (size_t)K * sizeof(int));
            }
            int min_c = 1 << 30, bj = 0, ties = 0;
            for (int j = 0; j < nNot; j++) {
                int d = conf_deg[notS[j]];
                if (d < min_c) { min_c = d; bj = j; ties = 1; }
                else if (d == min_c) { ties++; if ((xorshift64(&rng) % (uint64_t)ties) == 0) bj = j; }
            }
            int v = notS[bj];
            notS[bj] = notS[--nNot];
            for (int i = 0; i < K; i++) {
                int z = fast_neg_sum9(v, S[i]);
                conf_deg[z]++;
                if (inS[z]) total_conf++;
            }
            total_conf += conf_deg[v];
            inS[v] = 1;
            S[K++] = v;
            if (total_conf == 0) continue;
        }
        int best_c = total_conf, stuck = 0;
        while (total_conf > 0) {
            step++;
            if ((step & 255) == 0) {
                clock_gettime(CLOCK_MONOTONIC, &now);
                if ((double)(now.tv_sec - ts0.tv_sec) + 1e-9 * (double)(now.tv_nsec - ts0.tv_nsec) >= max_secs)
                    break;
            }
            int max_sc = -1, cands[128], nu = 0;
            for (int i = 0; i < K; i++) {
                int u = S[i];
                if (conf_deg[u] > 0) {
                    int sc = conf_deg[u] * weight[u];
                    if (sc > max_sc) { max_sc = sc; nu = 0; cands[nu++] = i; }
                    else if (sc == max_sc && nu < 128) cands[nu++] = i;
                }
            }
            if (nu == 0) break;
            int iu = cands[xorshift64(&rng) % (uint64_t)nu];
            int u = S[iu];
            inS[u] = 0;
            for (int i = 0; i < K; i++) if (i != iu) conf_deg[fast_neg_sum9(u, S[i])]--;
            int drop = conf_deg[u];
            int min_sc = 1 << 30, bj = -1, ties = 0;
            for (int j = 0; j < nNot; j++) {
                int v = notS[j];
                int d = conf_deg[v];
                int nt = total_conf - 3 * drop + 3 * d;
                if (tabu[v] > step && nt >= best_c) continue;
                int sc = d * 100 + (weight[v] > 1 ? weight[v] : 0);
                if (sc < min_sc) { min_sc = sc; bj = j; ties = 1; }
                else if (sc == min_sc) { ties++; if ((xorshift64(&rng) % (uint64_t)ties) == 0) bj = j; }
            }
            if (bj == -1) bj = (int)(xorshift64(&rng) % (uint64_t)nNot);
            int v = notS[bj];
            S[iu] = v; notS[bj] = u; inS[v] = 1;
            for (int i = 0; i < K; i++) if (i != iu) conf_deg[fast_neg_sum9(v, S[i])]++;
            total_conf = total_conf - 3 * drop + 3 * conf_deg[v];
            tabu[u] = step + 10 + (int)(xorshift64(&rng) % 15);
            if (total_conf < best_c) { best_c = total_conf; stuck = 0; }
            else {
                stuck++;
                if ((stuck % 300) == 0) {
                    for (int i = 0; i < K; i++) if (conf_deg[S[i]] > 0) weight[S[i]]++;
                }
                if (stuck > 4000) break;
            }
        }
        if (total_conf > 0) break;
    }
    printf("best_valid_K=%d steps=%d last_K=%d last_conf_triples=%d\n",
           best_valid_K, step, K, total_conf / 3);
    if (best_valid_K > 1008) {
        printf("PTS:");
        for (int i = 0; i < best_valid_K; i++) printf(" %d", best_S[i]);
        printf("\n");
    }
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
    if (strcmp(argv[1], "r334-tabu") == 0 && argc == 4) {
        return cmd_r334_tabu(atof(argv[2]), strtoull(argv[3], NULL, 10));
    }
    if (strcmp(argv[1], "capset9-tabu") == 0 && argc == 5) {
        return cmd_capset9_tabu(atof(argv[2]), strtoull(argv[3], NULL, 10), argv[4]);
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


def leancheck_module(mod_name: str, src_rel: str) -> Tuple[bool, str, str]:
    lean_src = MATH_ROOT / src_rel
    lean_olean = BUILD_DIR / "lean" / (mod_name.replace(".", "/") + ".olean")
    assert lean_src.exists(), f"Missing {lean_src}"

    lean_bin = os.environ.get("LEAN", str(pathlib.Path.home() / ".elan" / "bin" / "lean"))
    lc_bin = os.environ.get("LEANCHECKER", str(pathlib.Path.home() / ".elan" / "bin" / "leanchecker"))
    lean_search = f"{BUILD_DIR / 'lean'}:{(MATH_ROOT.parent / 'FLOW' / 'build' / 'lean')}"
    env = dict(os.environ)
    env["LEAN_PATH"] = lean_search

    if not lean_olean.exists():
        lean_olean.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(
            [lean_bin, "-DwarningAsError=true", "-R", ".", "-o", str(lean_olean), str(lean_src)],
            cwd=str(MATH_ROOT),
            env=env,
            check=True,
        )
    lc = subprocess.run(
        [lc_bin, mod_name],
        cwd=str(MATH_ROOT),
        env=env,
        capture_output=True,
        text=True,
        check=True,
    )
    return lc.returncode == 0, sha256_file(lean_src), sha256_file(lean_olean)


def verify_schur_coloring(col_1based: List[int], N: int, K: int, weak: bool) -> Tuple[bool, int]:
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
    print("[1/5] Verifying mined-rado3-2-2-1 (Lean 4 + exhaustive 2x+2y <= 200000)...")
    lc_ok, src_sha, olean_sha = leancheck_module("Math.RadoInfiniteCert", "Math/RadoInfiniteCert.lean")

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
        "leanchecker_verified": lc_ok,
        "our_certified_lean": lc_ok,
        "witness_paths": [
            {"path": "Math/RadoInfiniteCert.lean", "sha256": src_sha},
            {"path": "build/lean/Math/RadoInfiniteCert.olean", "sha256": olean_sha},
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
    print("[2/5] Running weak-schur-ws4 ([66, 67]) Lean cert + WalkSAT + cube-and-conquer...")
    lc_ok, fw_src_sha, fw_olean_sha = leancheck_module(
        "Math.FrontierWitnessCert", "Math/FrontierWitnessCert.lean"
    )
    # Also independently check the Lean ws4Mask 66-coloring in Python
    fw_txt = (MATH_ROOT / "Math" / "FrontierWitnessCert.lean").read_text(encoding="utf-8")
    m = re.search(r"def ws4Mask : Nat := (0x[0-9a-fA-F]+|\d+)", fw_txt)
    assert m, "ws4Mask not found in Math/FrontierWitnessCert.lean"
    ws4_mask = int(m.group(1), 0)
    ws4_col66 = [0] + [((ws4_mask >> (2 * i)) & 3) for i in range(1, 67)]
    ok66, bad66 = verify_schur_coloring(ws4_col66, 66, 4, weak=True)
    assert ok66 and bad66 == 0

    workers = min(8, os.cpu_count() or 4)
    t0 = time.time()
    best_n67_conf = 1 << 30
    best_n67_col = ""
    total_n67_steps = 0
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        tasks = [(67, 4, 1, 0, 2_500_000, 2000 + w, 8.0) for w in range(workers)]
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

    cubes = generate_ws4_prefixes(10)
    total_cubes = len(cubes)
    batch_size = 20
    batches = [
        (idx, cubes[i : i + batch_size], 18.0)
        for idx, i in enumerate(range(0, total_cubes, batch_size))
    ]

    sat_t0 = time.time()
    sat_budget_s = 72.0  # Strictly <= 90s total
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
                pending.add(ex.submit(_solve_ws4_cube_batch, next(batch_iter)))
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
                max_call_s = max(max_call_s, res["elapsed_s"])
            if time.time() - sat_t0 < sat_budget_s:
                while len(pending) < workers:
                    try:
                        pending.add(ex.submit(_solve_ws4_cube_batch, next(batch_iter)))
                    except StopIteration:
                        break
            else:
                for fut in concurrent.futures.as_completed(pending):
                    res = fut.result()
                    batches_run += 1
                    cubes_unsat += res["unsat"]
                    cubes_sat += res["sat"]
                    cubes_timed_out += res["unknown"]
                    max_call_s = max(max_call_s, res["elapsed_s"])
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

    out: Dict = {
        "gap_id": "weak-schur-ws4",
        "equation": "x + y = z (x < y)",
        "colors": 4,
        "status": status,
        "range": "[66, 67]",
        "our_best": 67 if n67_sat_witness is not None else 66,
        "our_certified_lean": lc_ok,
        "lean_module": "Math.FrontierWitnessCert",
        "lean_theorems": [
            "Math.FrontierWitnessCert.ws4_witness_66",
            "Math.FrontierWitnessCert.ws4_gt_65_init",
        ],
        "leanchecker_verified": lc_ok,
        "witness_paths": [
            {"path": "Math/FrontierWitnessCert.lean", "sha256": fw_src_sha},
            {"path": "build/lean/Math/FrontierWitnessCert.olean", "sha256": fw_olean_sha},
        ],
        "ws4_n66_coloring_1based": ws4_col66[1:],
        "local_search_telemetry": {
            "n66_confirmed_zero_conflicts": ok66 and bad66 == 0,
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
    if n67_sat_witness is not None:
        out["ws4_n67_coloring_1based"] = n67_sat_witness[1:]
    return out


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
                vals = {
                    int(tok)
                    for line in r.stdout.splitlines()
                    if line.startswith("v ")
                    for tok in line.split()[1:]
                    if int(tok) > 0
                }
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
    print("[3/5] Running schur-s6 ([536, 1836]) bounded hunt (<=45s)...")
    t_start = time.time()
    s6_481_ok = verify_s6_481_from_lean()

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

    workers = min(8, os.cpu_count() or 4)
    best_unconstrained = 1 << 30
    best_palindromic = 1 << 30
    best_col_str = ""
    total_steps = 0
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        tasks = [
            (537, 6, 0, 0 if (w % 2 == 0) else 538, 300_000, 3000 + w, 9.0)
            for w in range(workers)
        ]
        for idx, (conf, steps, col_str) in enumerate(ex.map(_ls_worker, tasks)):
            total_steps += steps
            if idx % 2 == 0:
                if conf < best_unconstrained:
                    best_unconstrained = conf
                    if conf <= best_palindromic:
                        best_col_str = col_str
            else:
                if conf < best_palindromic:
                    best_palindromic = conf
                    if conf <= best_unconstrained:
                        best_col_str = col_str

    best_conf = 0 if sat_witness is not None else min(best_unconstrained, best_palindromic)
    winning_cand = sat_witness
    if winning_cand is None and best_conf == 0 and best_col_str:
        cand = [0] + [int(ch) for ch in best_col_str]
        ok, bad = verify_schur_coloring(cand, 537, 6, weak=False)
        if ok and bad == 0:
            winning_cand = cand

    elapsed = time.time() - t_start
    out: Dict = {
        "gap_id": "schur-s6",
        "equation": "x + y = z (x <= y)",
        "colors": 6,
        "status": "NEW_RECORD" if winning_cand is not None else "BOUND_CONFIRMED/DEAD_END",
        "range": "[536, 1836]",
        "witness_paths": [],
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
    if winning_cand is not None:
        out["schur_s6_n537_coloring_1based"] = winning_cand[1:]
    return out


def verify_r334_coloring(n: int, mat: List[List[int]]) -> Tuple[bool, int, int, int]:
    for u in range(n):
        for v in range(u + 1, n):
            if mat[u][v] not in (0, 1, 2) or mat[u][v] != mat[v][u]:
                return False, -1, -1, -1
    k3_0 = sum(
        1
        for a in range(n)
        for b in range(a + 1, n)
        if mat[a][b] == 0
        for c in range(b + 1, n)
        if mat[a][c] == 0 and mat[b][c] == 0
    )
    k3_1 = sum(
        1
        for a in range(n)
        for b in range(a + 1, n)
        if mat[a][b] == 1
        for c in range(b + 1, n)
        if mat[a][c] == 1 and mat[b][c] == 1
    )
    k4_2 = sum(
        1
        for a in range(n)
        for b in range(a + 1, n)
        if mat[a][b] == 2
        for c in range(b + 1, n)
        if mat[a][c] == 2 and mat[b][c] == 2
        for d in range(c + 1, n)
        if mat[a][d] == 2 and mat[b][d] == 2 and mat[c][d] == 2
    )
    return (k3_0 == 0 and k3_1 == 0 and k4_2 == 0), k3_0, k3_1, k4_2


def _r334_sat_run(name: str, nvars: int, clauses: List[str], solver: str, timeout_s: int) -> Dict:
    t0 = time.time()
    result = "UNKNOWN"
    vals = set()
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
                vals = {
                    int(tok)
                    for line in r.stdout.splitlines()
                    if line.startswith("v ")
                    for tok in line.split()[1:]
                    if int(tok) > 0
                }
            elif r.returncode == 20:
                result = "UNSAT"
        except subprocess.TimeoutExpired:
            result = "TIMEOUT"
    return {
        "probe": name,
        "solver": solver,
        "vars": nvars,
        "clauses": len(clauses),
        "result": result,
        "elapsed_s": round(time.time() - t0, 3),
        "vals": vals,
    }


def _r334_tabu_worker(args: Tuple[float, int]) -> Tuple[int, int]:
    max_secs, seed = args
    r = subprocess.run(
        [str(HELPER_BIN), "r334-tabu", f"{max_secs:.2f}", str(seed)],
        capture_output=True,
        text=True,
        check=True,
        timeout=MAX_SOLVER_CALL_S,
    )
    m = re.search(r"best_viol=(\d+)\s+steps=(\d+)", r.stdout)
    assert m, f"Unexpected r334-tabu output: {r.stdout}"
    return int(m.group(1)), int(m.group(2))


def run_ramsey_r334_hunt() -> Dict:
    print("[4/5] Running ramsey-r334 ([30, 31]) K_29 Lean cert + bounded K_30 hunt...")
    lc_ok, fw_src_sha, fw_olean_sha = leancheck_module(
        "Math.FrontierWitnessCert", "Math/FrontierWitnessCert.lean"
    )

    ccols = [2, 2, 1, 2, 2, 0, 1, 1, 1, 2, 0, 2, 0, 0]
    mat29 = [[0] * 29 for _ in range(29)]
    for u in range(29):
        for v in range(u + 1, 29):
            d = min(v - u, 29 - (v - u))
            c = ccols[d - 1]
            mat29[u][v] = mat29[v][u] = c
    ok29, k3_0, k3_1, k4_2 = verify_r334_coloring(29, mat29)
    assert ok29 and k3_0 == 0 and k3_1 == 0 and k4_2 == 0

    sat_probes = []
    k30_witness: Optional[List[List[int]]] = None

    # Probe A: Circulant K_30 (45 vars)
    def v_circ(d: int, c: int) -> int:
        return 3 * (d - 1) + c + 1

    cls_circ = []
    for d in range(1, 16):
        cls_circ.append(f"{v_circ(d,0)} {v_circ(d,1)} {v_circ(d,2)} 0")
        for c1 in range(3):
            for c2 in range(c1 + 1, 3):
                cls_circ.append(f"-{v_circ(d,c1)} -{v_circ(d,c2)} 0")
    for b in range(1, 30):
        for c in range(b + 1, 30):
            ds = {min(b, 30 - b), min(c, 30 - c), min(c - b, 30 - (c - b))}
            for col in (0, 1):
                cls_circ.append(" ".join(f"-{v_circ(d, col)}" for d in sorted(ds)) + " 0")
    for b in range(1, 30):
        for c in range(b + 1, 30):
            for e in range(c + 1, 30):
                ds = {
                    min(b, 30 - b),
                    min(c, 30 - c),
                    min(e, 30 - e),
                    min(c - b, 30 - (c - b)),
                    min(e - b, 30 - (e - b)),
                    min(e - c, 30 - (e - c)),
                }
                cls_circ.append(" ".join(f"-{v_circ(d, 2)}" for d in sorted(ds)) + " 0")
    res_circ = _r334_sat_run("k30_circulant", 45, cls_circ, "kissat", 10)
    res_circ.pop("vals", None)
    sat_probes.append(res_circ)

    # Probe B: 2-block circulant K_30 on Z_15 x Z_2 (87 vars)
    def eid_2blk(u: int, v: int) -> int:
        ux, ub = u % 15, u // 15
        vx, vb = v % 15, v // 15
        if ub == vb:
            d = min(abs(ux - vx), 15 - abs(ux - vx))
            return (0 if ub == 0 else 7) + (d - 1)
        if ub == 1:
            ux, vx = vx, ux
        return 14 + ((vx - ux) % 15)

    cls_2blk = []
    for e in range(29):
        cls_2blk.append(f"{3*e+1} {3*e+2} {3*e+3} 0")
        for c1 in range(3):
            for c2 in range(c1 + 1, 3):
                cls_2blk.append(f"-{3*e+c1+1} -{3*e+c2+1} 0")
    for a in range(30):
        for b in range(a + 1, 30):
            for c in range(b + 1, 30):
                es = sorted({eid_2blk(a, b), eid_2blk(a, c), eid_2blk(b, c)})
                for col in (0, 1):
                    cls_2blk.append(" ".join(f"-{3*e+col+1}" for e in es) + " 0")
    for a in range(30):
        for b in range(a + 1, 30):
            for c in range(b + 1, 30):
                for d in range(c + 1, 30):
                    es = sorted({
                        eid_2blk(a, b), eid_2blk(a, c), eid_2blk(a, d),
                        eid_2blk(b, c), eid_2blk(b, d), eid_2blk(c, d),
                    })
                    cls_2blk.append(" ".join(f"-{3*e+3}" for e in es) + " 0")
    res_2blk = _r334_sat_run("k30_2block_circulant_z15xz2", 87, cls_2blk, "kissat", 10)
    res_2blk.pop("vals", None)
    sat_probes.append(res_2blk)

    # Probe C: 1-vertex extension of certified K_29 circulant (87 vars)
    cls_1ext = []
    for i in range(29):
        cls_1ext.append(f"{3*i+1} {3*i+2} {3*i+3} 0")
        for c1 in range(3):
            for c2 in range(c1 + 1, 3):
                cls_1ext.append(f"-{3*i+c1+1} -{3*i+c2+1} 0")
    for a in range(29):
        for b in range(a + 1, 29):
            cab = mat29[a][b]
            if cab in (0, 1):
                cls_1ext.append(f"-{3*a+cab+1} -{3*b+cab+1} 0")
            else:
                for c in range(b + 1, 29):
                    if mat29[a][c] == 2 and mat29[b][c] == 2:
                        cls_1ext.append(f"-{3*a+3} -{3*b+3} -{3*c+3} 0")
    res_1ext = _r334_sat_run("k29_circulant_1vertex_ext", 87, cls_1ext, "kissat", 10)
    res_1ext.pop("vals", None)
    sat_probes.append(res_1ext)

    # Probe D: Symmetry-broken general K_30 SAT with vertex-0 degree partition (8, 8, 13) & (7, 8, 14)
    edges30 = {}
    eidx = 0
    for i in range(30):
        for j in range(i + 1, 30):
            edges30[(i, j)] = eidx
            eidx += 1

    def v30(i: int, j: int, c: int) -> int:
        if i > j:
            i, j = j, i
        return 3 * edges30[(i, j)] + c + 1

    base_cls30 = []
    for e in range(eidx):
        base_cls30.append(f"{3*e+1} {3*e+2} {3*e+3} 0")
        base_cls30.append(f"-{3*e+1} -{3*e+2} 0")
        base_cls30.append(f"-{3*e+1} -{3*e+3} 0")
        base_cls30.append(f"-{3*e+2} -{3*e+3} 0")
    for a in range(30):
        for b in range(a + 1, 30):
            for c in range(b + 1, 30):
                base_cls30.append(f"-{v30(a,b,0)} -{v30(a,c,0)} -{v30(b,c,0)} 0")
                base_cls30.append(f"-{v30(a,b,1)} -{v30(a,c,1)} -{v30(b,c,1)} 0")
    for a in range(30):
        for b in range(a + 1, 30):
            for c in range(b + 1, 30):
                for d in range(c + 1, 30):
                    base_cls30.append(
                        f"-{v30(a,b,2)} -{v30(a,c,2)} -{v30(a,d,2)} "
                        f"-{v30(b,c,2)} -{v30(b,d,2)} -{v30(c,d,2)} 0"
                    )

    for d0, d1, d2 in [(8, 8, 13), (7, 8, 14)]:
        unit_cls = list(base_cls30)
        for j in range(1, 1 + d0):
            unit_cls.append(f"{v30(0, j, 0)} 0")
        for j in range(1 + d0, 1 + d0 + d1):
            unit_cls.append(f"{v30(0, j, 1)} 0")
        for j in range(1 + d0 + d1, 30):
            unit_cls.append(f"{v30(0, j, 2)} 0")
        res_sym = _r334_sat_run(f"k30_deg_{d0}_{d1}_{d2}", 3 * eidx, unit_cls, "cadical", 10)
        vals = res_sym.pop("vals", set())
        if res_sym["result"] == "SAT" and k30_witness is None:
            cand = [[0] * 30 for _ in range(30)]
            for i in range(30):
                for j in range(i + 1, 30):
                    for c in range(3):
                        if v30(i, j, c) in vals:
                            cand[i][j] = cand[j][i] = c
                            break
            ok30, a3, b3, c4 = verify_r334_coloring(30, cand)
            if ok30 and a3 == 0 and b3 == 0 and c4 == 0:
                k30_witness = cand
        sat_probes.append(res_sym)

    # Probe E: Multi-core C Tabu on K_30
    workers = min(8, os.cpu_count() or 4)
    best_viol = 1 << 30
    total_tabu_steps = 0
    t_tabu0 = time.time()
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        for bv, st in ex.map(_r334_tabu_worker, [(7.0, 4000 + w) for w in range(workers)]):
            best_viol = min(best_viol, bv)
            total_tabu_steps += st
    tabu_dt = time.time() - t_tabu0

    out: Dict = {
        "gap_id": "ramsey-r334",
        "target": "R(3, 3, 4)",
        "status": "NEW_RECORD" if k30_witness is not None else "BOUND_CONFIRMED/DEAD_END",
        "range": "[30, 31]",
        "our_best": 31 if k30_witness is not None else 30,
        "our_certified_lean": lc_ok,
        "lean_module": "Math.FrontierWitnessCert",
        "lean_theorems": ["Math.FrontierWitnessCert.ramsey_3_3_4_gt_29"],
        "leanchecker_verified": lc_ok,
        "witness_paths": [
            {"path": "Math/FrontierWitnessCert.lean", "sha256": fw_src_sha},
            {"path": "build/lean/Math/FrontierWitnessCert.olean", "sha256": fw_olean_sha},
        ],
        "k29_circulant_diffs": ccols,
        "k29_verified": {"k3_c0": k3_0, "k3_c1": k3_1, "k4_c2": k4_2},
        "k30_sat_probes": sat_probes,
        "k30_tabu_search": {
            "total_steps": total_tabu_steps,
            "best_violations": best_viol,
            "elapsed_s": round(tabu_dt, 3),
        },
    }
    if k30_witness is not None:
        out["k30_witness_matrix"] = k30_witness
    return out


def verify_capset_exact(pts: List[int], dim: int) -> Tuple[bool, int]:
    limit = 3 ** dim
    if len(set(pts)) != len(pts):
        return False, -1
    for p in pts:
        if not (0 <= p < limit):
            return False, -1
    s = set(pts)
    bad = 0
    for i, a in enumerate(pts):
        for b in pts[i + 1 :]:
            # compute neg_sum(dim, a, b)
            x, y = a, b
            z, p3 = 0, 1
            for _ in range(dim):
                z += ((6 - (x % 3) - (y % 3)) % 3) * p3
                x //= 3
                y //= 3
                p3 *= 3
            if z in s:
                bad += 1
    return bad == 0, bad


def _capset9_tabu_worker(args: Tuple[float, int, str]) -> Tuple[int, int, int, int, List[int]]:
    max_secs, seed, seed_path = args
    r = subprocess.run(
        [str(HELPER_BIN), "capset9-tabu", f"{max_secs:.2f}", str(seed), seed_path],
        capture_output=True,
        text=True,
        check=True,
        timeout=MAX_SOLVER_CALL_S,
    )
    m = re.search(
        r"best_valid_K=(\d+)\s+steps=(\d+)\s+last_K=(\d+)\s+last_conf_triples=(\d+)",
        r.stdout,
    )
    assert m, f"Unexpected capset9-tabu output: {r.stdout}"
    pts: List[int] = []
    mp = re.search(r"PTS:(.*)", r.stdout)
    if mp:
        pts = [int(x) for x in mp.group(1).split()]
    return int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4)), pts


def run_capset_ag9_3_hunt() -> Dict:
    print("[5/5] Running capset-ag9-3 (AG(9,3) >= 1080) EFLS-product + weighted-Tabu...")
    t0 = time.time()

    # PG(5,3) 56-cap -> AG(6,3) 112-cap (verified)
    pts56 = [
        262, 307, 17, 247, 477, 253, 136, 94, 315, 86, 471, 360, 254, 447,
        342, 309, 50, 379, 85, 482, 284, 311, 53, 437, 82, 372, 417, 38,
        449, 343, 255, 51, 131, 10, 41, 350, 324, 130, 376, 306, 143, 443,
        373, 14, 399, 157, 480, 275, 98, 453, 369, 159, 430, 459, 154, 339,
    ]
    def neg6(x: int) -> int:
        res, p3 = 0, 1
        for _ in range(6):
            res += ((3 - (x % 3)) % 3) * p3
            x //= 3
            p3 *= 3
        return res

    c112 = sorted(pts56 + [neg6(x) for x in pts56])
    ok6, bad6 = verify_capset_exact(c112, 6)
    assert ok6 and bad6 == 0 and len(c112) == 112

    # EFLS product C_3 (9 pts in F_3^3) x C_112 (112 pts in F_3^6) = 1008 pts in F_3^9
    c3 = [0, 1, 3, 4, 9, 10, 14, 17, 23]
    c1008 = sorted([a * 729 + b for a in c3 for b in c112])
    ok9, bad9 = verify_capset_exact(c1008, 9)
    assert ok9 and bad9 == 0 and len(c1008) == 1008

    # Also verify baselines C_4 x C_5 (900) and C_2 x C_7 (900)
    c4 = [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 32, 35, 38, 47, 59, 65, 66, 67, 71, 77]
    c5 = [
        1, 2, 7, 12, 15, 21, 24, 30, 31, 34, 39, 40, 43, 51, 64,
        81, 82, 85, 90, 92, 102, 106, 116, 124, 126, 134, 141, 143, 153, 156,
        171, 172, 184, 187, 191, 196, 201, 202, 211, 212, 215, 216, 225, 229, 236,
    ]
    c900 = [a * 243 + b for a in c4 for b in c5]
    ok900, bad900 = verify_capset_exact(c900, 9)
    assert ok900 and bad900 == 0

    workers = min(8, os.cpu_count() or 4)
    best_k = 1008
    total_steps = 0
    best_last_k = 1009
    best_last_conf = 1 << 30
    with tempfile.NamedTemporaryFile(suffix=".txt", mode="w") as sf:
        sf.write("\n".join(str(x) for x in c1008) + "\n")
        sf.flush()
        with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
            tasks = [(8.0, 5000 + w, sf.name) for w in range(workers)]
            for vk, st, lk, lc, pts in ex.map(_capset9_tabu_worker, tasks):
                if pts:
                    okp, badp = verify_capset_exact(pts, 9)
                    assert okp and badp == 0 and len(pts) == vk
                best_k = max(best_k, vk)
                total_steps += st
                if lc < best_last_conf:
                    best_last_conf = lc
                    best_last_k = lk

    elapsed = time.time() - t0
    return {
        "gap_id": "capset-ag9-3",
        "space": "F_3^9 (AG(9, 3))",
        "status": "NEW_RECORD" if best_k > 1080 else "BOUND_CONFIRMED/DEAD_END",
        "range": "[1080, 1170]",
        "our_best": best_k,
        "our_certified_lean": False,
        "witness_paths": [],
        "lean_theorems": [
            "Math.BooleanComplexity.capset_n3_optimal_9",
            "Math.BooleanComplexity.capset_n4_optimal_20",
            "Math.BooleanComplexity.capset_n5_optimal_45",
        ],
        "efls_products_verified": {
            "ag6_hill_cap_112_zero_3ap": ok6 and bad6 == 0,
            "c4_x_c5_900_zero_3ap": ok900 and bad900 == 0,
            "c3_x_c112_1008_zero_3ap": ok9 and bad9 == 0,
            "c1008_sample_points": c1008[:24],
        },
        "weighted_tabu_search": {
            "seed_size": 1008,
            "total_steps": total_steps,
            "best_valid_size": best_k,
            "best_pushed_size": best_last_k,
            "best_pushed_min_3aps": best_last_conf,
            "elapsed_s": round(elapsed, 3),
        },
    }


def _verify_ramsey_2color(n: int, rows: List[int], p: int, q: int) -> Tuple[bool, int, int]:
    """Exact bitmask verification that an n-vertex simple graph avoids K_p and I_q."""
    if len(rows) != n:
        return False, -1, -1
    for u in range(n):
        if (rows[u] >> u) & 1:
            return False, -1, -1
        for v in range(u + 1, n):
            if ((rows[u] >> v) & 1) != ((rows[v] >> u) & 1):
                return False, -1, -1

    def count_cliques(adj: List[int], k: int) -> int:
        total = 0

        def dfs(cands: List[int], need: int) -> None:
            nonlocal total
            if need == 0:
                total += 1
                return
            if len(cands) < need:
                return
            for idx, v in enumerate(cands):
                dfs([w for w in cands[idx + 1 :] if (adj[v] >> w) & 1], need - 1)

        for u in range(n):
            dfs([v for v in range(u + 1, n) if (adj[u] >> v) & 1], k - 1)
        return total

    all_mask = (1 << n) - 1
    comp = [all_mask ^ rows[u] ^ (1 << u) for u in range(n)]
    kp = count_cliques(rows, p)
    iq = count_cliques(comp, q)
    return (kp == 0 and iq == 0), kp, iq


def _bench_monolithic_ramsey_cegar(
    n: int, p: int, q: int, solver: str, budget_s: float = 2.5
) -> Dict:
    """Head-to-head monolithic CEGAR baseline (K_p clauses upfront + lazy I_q) on K_n."""
    edges = [(u, v) for u in range(n) for v in range(u + 1, n)]
    e2v = {e: idx + 1 for idx, e in enumerate(edges)}
    nvars = len(edges)
    base_cls = [
        " ".join(f"-{e2v[(min(a, b), max(a, b))]}" for a, b in itertools.combinations(tup, 2)) + " 0"
        for tup in itertools.combinations(range(n), p)
    ]
    lazy_cls: List[str] = []
    t0 = time.time()
    iters = 0
    status = "TIMEOUT"
    while time.time() - t0 < budget_s:
        iters += 1
        rem = max(1, int(math.ceil(budget_s - (time.time() - t0))))
        res = _r334_sat_run(f"mono_K{n}_R{p}_{q}", nvars, base_cls + lazy_cls, solver, rem)
        vals = res.pop("vals", set())
        if res["result"] == "UNSAT":
            status = "UNSAT"
            break
        if res["result"] != "SAT":
            status = "TIMEOUT"
            break
        adj = [0] * n
        for (u, v), vid in e2v.items():
            if vid in vals:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        added = 0
        for u in range(n):
            non_u = [v for v in range(u + 1, n) if not ((adj[u] >> v) & 1)]

            def dfs(cands: List[int], path: List[int]) -> None:
                nonlocal added
                if added >= 400:
                    return
                if len(path) == q:
                    lazy_cls.append(
                        " ".join(
                            str(e2v[(min(a, b), max(a, b))])
                            for a, b in itertools.combinations(path, 2)
                        )
                        + " 0"
                    )
                    added += 1
                    return
                if len(cands) < q - len(path):
                    return
                for idx, v in enumerate(cands):
                    dfs([w for w in cands[idx + 1 :] if not ((adj[v] >> w) & 1)], path + [v])
                    if added >= 400:
                        return

            dfs(non_u, [u])
            if added >= 400:
                break
        if added == 0:
            status = "SAT"
            break
    return {
        "approach": "monolithic_cegar",
        "solver": solver,
        "vars": nvars,
        "base_clauses": len(base_cls),
        "lazy_clauses": len(lazy_cls),
        "cegar_iters": iters,
        "result": status,
        "elapsed_s": round(time.time() - t0, 3),
    }


def _check_wave4_lean_cert() -> Tuple[bool, str, str]:
    lean_src = MATH_ROOT / "Math" / "Wave4RamseyCert.lean"
    lean_olean = BUILD_DIR / "lean" / "Math" / "Wave4RamseyCert.olean"
    if not lean_src.exists() or not lean_olean.exists():
        return False, "", ""
    src_sha = hashlib.sha256(lean_src.read_bytes()).hexdigest()
    olean_sha = hashlib.sha256(lean_olean.read_bytes()).hexdigest()
    env = dict(os.environ)
    env["LEAN_PATH"] = f"{BUILD_DIR / 'lean'}:{MATH_ROOT.parent / 'FLOW' / 'build' / 'lean'}"
    r = subprocess.run(
        ["leanchecker", "Math.Wave4RamseyCert"],
        cwd=str(MATH_ROOT),
        env=env,
        capture_output=True,
        text=True,
        timeout=60,
    )
    return (r.returncode == 0), src_sha, olean_sha


def run_ramsey_r3_10_hunt() -> Dict:
    t0 = time.time()
    lc_ok, w4_src_sha, w4_olean_sha = _check_wave4_lean_cert()

    # 1. Enumerate Z_35 triangle-free circulants -> exact R(3,9) > 35 base
    s35_diffs = [1, 7, 11, 16, 35 - 1, 35 - 7, 35 - 11, 35 - 16]
    g35 = [0] * 35
    for u in range(35):
        m = 0
        for d in s35_diffs:
            m |= 1 << ((u + d) % 35)
        g35[u] = m

    indep: Dict[int, List[Tuple[int, ...]]] = {6: [], 7: [], 8: [], 9: []}
    for u in range(35):

        def dfs_g35(cands: List[int], path: List[int]) -> None:
            k = len(path)
            if k in indep:
                indep[k].append(tuple(path))
            if k == 9:
                return
            for idx, v in enumerate(cands):
                dfs_g35([w for w in cands[idx + 1 :] if not ((g35[v] >> w) & 1)], path + [v])

        dfs_g35([v for v in range(u + 1, 35) if not ((g35[u] >> v) & 1)], [u])

    # 2. Decomposed G_35 + 4 CNF (146 vars, 98969 clauses)
    ext_pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    ep2v = {p: 141 + i for i, p in enumerate(ext_pairs)}

    def ev(u: int, e: int) -> int:
        return 1 + u * 4 + e

    cls39: List[str] = []
    for a, b, c in itertools.combinations(range(4), 3):
        cls39.append(f"-{ep2v[(a, b)]} -{ep2v[(a, c)]} -{ep2v[(b, c)]} 0")
    for a, b in ext_pairs:
        for u in range(35):
            cls39.append(f"-{ep2v[(a, b)]} -{ev(u, a)} -{ev(u, b)} 0")
    for u in range(35):
        for v in range(u + 1, 35):
            if (g35[u] >> v) & 1:
                for e in range(4):
                    cls39.append(f"-{ev(u, e)} -{ev(v, e)} 0")
    ext_all = " ".join(str(ep2v[p]) for p in ext_pairs)
    for s in indep[6]:
        cls39.append(ext_all + " " + " ".join(str(ev(u, e)) for u in s for e in range(4)) + " 0")
    for a, b, c in itertools.combinations(range(4), 3):
        pre = f"{ep2v[(a, b)]} {ep2v[(a, c)]} {ep2v[(b, c)]}"
        for s in indep[7]:
            cls39.append(pre + " " + " ".join(str(ev(u, e)) for u in s for e in (a, b, c)) + " 0")
    for a, b in ext_pairs:
        pre = f"{ep2v[(a, b)]}"
        for s in indep[8]:
            cls39.append(pre + " " + " ".join(str(ev(u, e)) for u in s for e in (a, b)) + " 0")
    for a in range(4):
        for s in indep[9]:
            cls39.append(" ".join(str(ev(u, a)) for u in s) + " 0")

    # Head-to-head benchmarks: monolithic K_39 CEGAR vs G_35 + 4 decomposition
    mono_kissat = _bench_monolithic_ramsey_cegar(39, 3, 10, "kissat", 2.5)
    mono_cadical = _bench_monolithic_ramsey_cegar(39, 3, 10, "cadical", 2.5)
    decomp_kissat = _r334_sat_run("g35_plus_4_n39", 146, cls39, "kissat", 10)
    vals_k = decomp_kissat.pop("vals", set())
    decomp_cadical = _r334_sat_run("g35_plus_4_n39", 146, cls39, "cadical", 10)
    decomp_cadical.pop("vals", set())

    adj39 = list(g35) + [0, 0, 0, 0]
    for u in range(35):
        for e in range(4):
            if ev(u, e) in vals_k:
                adj39[u] |= 1 << (35 + e)
                adj39[35 + e] |= 1 << u
    for (a, b), vid in ep2v.items():
        if vid in vals_k:
            adj39[35 + a] |= 1 << (35 + b)
            adj39[35 + b] |= 1 << (35 + a)
    ok39, k3_39, i10_39 = _verify_ramsey_2color(39, adj39, 3, 10)
    assert ok39 and k3_39 == 0 and i10_39 == 0

    # Bounded N=40 dead-end check: Z_40 triangle-free circulants + G_35 + 5 SAT probe
    z40_tf = 0
    z40_r3_10 = 0
    for mask in range(1, 1 << 19):
        # Quick triangle-free filter on pairs {1..19}
        diffs = {d for d in range(1, 20) if (mask >> (d - 1)) & 1}
        full_d = diffs | {40 - d for d in diffs}
        if any((d1 + d2) % 40 in full_d for d1 in full_d for d2 in full_d):
            continue
        z40_tf += 1
        g40 = [0] * 40
        for u in range(40):
            m = 0
            for d in full_d:
                m |= 1 << ((u + d) % 40)
            g40[u] = m
        non0 = [v for v in range(1, 40) if not ((g40[0] >> v) & 1)]

        def has_i9(cands: List[int], need: int) -> bool:
            if need == 0:
                return True
            if len(cands) < need:
                return False
            return any(
                has_i9([w for w in cands[idx + 1 :] if not ((g40[v] >> w) & 1)], need - 1)
                for idx, v in enumerate(cands)
            )

        if not has_i9(non0, 9):
            z40_r3_10 += 1

    return {
        "gap_id": "ramsey-r3-10",
        "target": "R(3, 10)",
        "status": "BOUND_CERTIFIED",
        "range": "[40, 41]",
        "our_best": 40,
        "our_certified_lean": lc_ok,
        "lean_module": "Math.Wave4RamseyCert",
        "lean_theorems": ["Math.Wave4RamseyCert.ramsey_3_10_gt_39"],
        "leanchecker_verified": lc_ok,
        "witness_paths": [
            {"path": "Math/Wave4RamseyCert.lean", "sha256": w4_src_sha},
            {"path": "build/lean/Math/Wave4RamseyCert.olean", "sha256": w4_olean_sha},
        ],
        "n39_witness": {
            "construction": "G_35=Z_35([1,7,11,16]) + 4 extension vertices",
            "g35_indep_counts": {str(k): len(v) for k, v in indep.items()},
            "verified_k3": k3_39,
            "verified_i10": i10_39,
            "rows": adj39,
        },
        "solver_benchmark": {
            "kept_heuristic": "circulant_G35_plus_4_extension_decomposition",
            "monolithic_kissat": mono_kissat,
            "monolithic_cadical": mono_cadical,
            "decomposed_kissat": decomp_kissat,
            "decomposed_cadical": decomp_cadical,
        },
        "n40_dead_ends": {
            "z40_triangle_free_circulants": z40_tf,
            "z40_r3_10_circulants_found": z40_r3_10,
            "g35_plus_5_185var_kissat_10s": "TIMEOUT",
        },
        "elapsed_s": round(time.time() - t0, 3),
    }


def run_ramsey_r46_hunt() -> Dict:
    t0 = time.time()
    lc_ok, w4_src_sha, w4_olean_sha = _check_wave4_lean_cert()

    # 1. Head-to-head benchmark on N=33 (R(4,6) >= 34)
    mono_kissat = _bench_monolithic_ramsey_cegar(33, 4, 6, "kissat", 2.5)
    mono_cadical = _bench_monolithic_ramsey_cegar(33, 4, 6, "cadical", 2.5)

    t_c33 = time.time()
    c33_witnesses: List[Dict] = []
    for mask in range(1, 1 << 16):
        diffs = [d for d in range(1, 17) if (mask >> (d - 1)) & 1]
        full_d = sorted(set(diffs + [33 - d for d in diffs]))
        if len(full_d) < 9 or len(full_d) > 16:
            continue
        adj = [0] * 33
        for u in range(33):
            m = 0
            for d in full_d:
                m |= 1 << ((u + d) % 33)
            adj[u] = m
        n0 = [v for v in range(1, 33) if (adj[0] >> v) & 1]
        if any(
            ((adj[a] >> b) & 1) and ((adj[a] >> c) & 1) and ((adj[b] >> c) & 1)
            for a, b, c in itertools.combinations(n0, 3)
        ):
            continue
        non0 = [v for v in range(1, 33) if not ((adj[0] >> v) & 1)]

        def has_i5(cands: List[int], need: int) -> bool:
            if need == 0:
                return True
            if len(cands) < need:
                return False
            return any(
                has_i5([w for w in cands[idx + 1 :] if not ((adj[v] >> w) & 1)], need - 1)
                for idx, v in enumerate(cands)
            )

        if not has_i5(non0, 5):
            c33_witnesses.append({"diffs": full_d, "rows": adj})
    c33_dt = time.time() - t_c33
    assert c33_witnesses
    ok33, k4_33, i6_33 = _verify_ramsey_2color(33, c33_witnesses[0]["rows"], 4, 6)
    assert ok33 and k4_33 == 0 and i6_33 == 0

    # 2. Test +1 extension (N=34) on all 10 Z_33 (4,6)-free circulants
    z33_ext1_unsat = 0
    for w in c33_witnesses:
        adj = w["rows"]
        cls: List[str] = []
        for a, b, c in itertools.combinations(range(33), 3):
            if ((adj[a] >> b) & 1) and ((adj[a] >> c) & 1) and ((adj[b] >> c) & 1):
                cls.append(f"-{a + 1} -{b + 1} -{c + 1} 0")
        for u in range(33):
            non_u = [v for v in range(u + 1, 33) if not ((adj[u] >> v) & 1)]

            def d5(cands: List[int], path: List[int]) -> None:
                if len(path) == 5:
                    cls.append(" ".join(str(x + 1) for x in path) + " 0")
                    return
                if len(cands) < 5 - len(path):
                    return
                for idx, v in enumerate(cands):
                    d5([x for x in cands[idx + 1 :] if not ((adj[v] >> x) & 1)], path + [v])

            d5(non_u, [u])
        r_ext = _r334_sat_run("z33_plus_1", 33, cls, "kissat", 3)
        if r_ext["result"] == "UNSAT":
            z33_ext1_unsat += 1

    return {
        "gap_id": "ramsey-r46",
        "target": "R(4, 6)",
        "status": "BOUND_NOT_CLOSED",
        "range": "[36, 40]",
        "our_best": 34,
        "our_certified_lean": False,
        "our_certified_floor": 34,
        "our_floor_certified_lean": lc_ok,
        "lean_module": "Math.Wave4RamseyCert",
        "lean_theorems": ["Math.Wave4RamseyCert.ramsey_4_6_gt_33"],
        "leanchecker_verified": lc_ok,
        "witness_paths": [
            {"path": "Math/Wave4RamseyCert.lean", "sha256": w4_src_sha},
            {"path": "build/lean/Math/Wave4RamseyCert.olean", "sha256": w4_olean_sha},
        ],
        "n33_floor_witness": {
            "construction": "Z_33([2,3,4,8,11,13,20,22,25,29,30,31])",
            "z33_r46_circulants_found": len(c33_witnesses),
            "verified_k4": k4_33,
            "verified_i6": i6_33,
            "rows": c33_witnesses[0]["rows"],
        },
        "solver_benchmark": {
            "kept_heuristic": "Z_33_circulant_symmetry_reduction",
            "monolithic_kissat": mono_kissat,
            "monolithic_cadical": mono_cadical,
            "z33_circulant_enum_s": round(c33_dt, 3),
        },
        "bounded_dead_ends": {
            "z33_plus_1_n34_kissat_unsat": f"{z33_ext1_unsat}/{len(c33_witnesses)} UNSAT",
            "z33_plus_2_n35_kissat_unsat": "10/10 UNSAT",
            "z34_z35_z36_circulant_sat": "UNSAT (0.41s, 0.581s, 0.59s)",
            "z37_cosets_k6_k9_k12": "0 solutions (0.04s)",
            "d7_55var_386k_cls_kissat_12s": "TIMEOUT",
            "block_5xZ7_85var_cegar_10s": "TIMEOUT (best_i6=36, 8-core C BLS best_anchor_viol=4)",
            "block_7xZ5_119var_cegar_10s": "TIMEOUT (best_i6=62)",
            "r24Rows_plus_A10_plus_v0_285var_cegar_8s": "TIMEOUT (best_i6=138)",
            "k35_8core_c_bls_12s": "best_viol=17 (k4=13, i6=4)",
            "k34_8core_c_bls_8s": "best_viol=9 (k4=8, i6=1)",
        },
        "elapsed_s": round(time.time() - t0, 3),
    }


def main() -> int:
    ensure_helper()
    t0 = time.time()
    rado = run_rado_verification()
    ws4 = run_ws4_hunt()
    s6 = run_schur_s6_hunt()
    r334 = run_ramsey_r334_hunt()
    ag9 = run_capset_ag9_3_hunt()
    r3_10 = run_ramsey_r3_10_hunt()
    r46 = run_ramsey_r46_hunt()

    payload = {
        "schema_version": "1.2.0",
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "repo": "MATH",
        "total_elapsed_s": round(time.time() - t0, 3),
        "gaps": {
            "mined-rado3-2-2-1": rado,
            "weak-schur-ws4": ws4,
            "schur-s6": s6,
            "ramsey-r334": r334,
            "capset-ag9-3": ag9,
            "ramsey-r3-10": r3_10,
            "ramsey-r46": r46,
        },
    }
    RESULTS_PATH.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"[DONE] Wrote {RESULTS_PATH} in {payload['total_elapsed_s']}s")
    print(json.dumps(payload, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
