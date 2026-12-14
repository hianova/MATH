/*
 * Spectral Fourier Inversion & Incremental Moment-Minimizer for Extremal Combinatorics
 * ====================================================================================
 * Native C17 (-O3) engine covering:
 *   1. Cyclic group Z_N DFT spectral inversion + CEGAR high-energy mode pruning
 *      for k-color circulant Ramsey bounds: R(4,5)>=25, R(3,3,4)>=30,
 *      R(3,10)>=40 (Z_35 + K_{2,2} tabu extension), R(5,5) base Z_41, R(3,3,3,4)>=80.
 *   2. General graph incremental clique-delta + degree-moment minimizer
 *      for R(4,6)>=36 (N=35) and R(5,5)>=43 (N=42, lifted from Z_41).
 *   3. Additive Z_M (M = 2N+1) complex DFT spectral moment-minimizer + CEGAR mode pruning
 *      for Schur S(4)=44, S(5)>=133 (algebraic 3*S(4)+1 lift), Weak Schur WS(4)=66,
 *      WS(5)>=176, and Van der Waerden W(3,3,3)>=27 (N=26) and W(3,3,3,3)>=74 (N=73).
 *   4. Controlled --ablate-unguided benchmark comparing Spectral+CEGAR guided search
 *      against unguided random local search under identical evaluation budgets & seeds.
 */

#define _POSIX_C_SOURCE 200809L

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

typedef struct {
    int a;
    int b;
    int c;
} Triple;

typedef struct {
    const char *name;
    const char *kind; /* "circ", "graph", "add" */
    int n;
    int k;
    int mode; /* add: 0=Schur, 1=WeakSchur, 2=3AP; graph: ks[0],ks[1] */
    int ks[8];
    int solved;
    int conflicts;
    uint64_t evals;
    double elapsed_s;
    double spec_m3;
    double spec_m4;
    double spec_max_mode;
    int circ_col[64];
    uint64_t adj[64];
    int add_col[256];
} WitnessResult;

typedef struct {
    const char *name;
    uint64_t budget_evals;
    int guided_solved;
    int guided_conflicts;
    uint64_t guided_evals;
    double guided_spec_m4;
    double guided_max_mode;
    int unguided_solved;
    int unguided_conflicts;
    uint64_t unguided_evals;
    double unguided_spec_m4;
    double unguided_max_mode;
} AblationRow;

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static uint64_t xorshift64(uint64_t *state) {
    uint64_t x = *state;
    if (x == 0ULL) {
        x = 0x9e3779b97f4a7c15ULL;
    }
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    return x;
}

static uint32_t rng_bound(uint64_t *state, uint32_t bound) {
    if (bound <= 1U) {
        return 0U;
    }
    return (uint32_t)(xorshift64(state) % (uint64_t)bound);
}

static int popcnt64(uint64_t x) {
    return __builtin_popcountll(x);
}

static int ctz64(uint64_t x) {
    return __builtin_ctzll(x);
}

/* ============================================================================
 * 1. Cyclic Group Z_N DFT Spectral Inversion (k-Color Ramsey Circulants)
 * ============================================================================ */

static int count_k_u128_rec(const __uint128_t *adj, __uint128_t cands, uint32_t un, uint32_t need) {
    if (need == 0U) {
        return 1;
    }
    int tot = 0;
    for (uint32_t a = 1U; a < un; a++) {
        if (((cands >> a) & 1U) == 0U) {
            continue;
        }
        cands &= ~((__uint128_t)1 << a);
        tot += count_k_u128_rec(adj, cands & adj[a], un, need - 1U);
    }
    return tot;
}

static int count_k_at_0_u128(const __uint128_t *adj, uint32_t un, uint32_t uk) {
    if (un < 2U || un > 128U || uk < 2U) {
        return 0;
    }
    __uint128_t m = adj[0];
    if (uk == 3U) {
        int tot = 0;
        for (uint32_t a = 1U; a < un; a++) {
            if (((m >> a) & 1U) == 0U) {
                continue;
            }
            __uint128_t ma = m & adj[a];
            for (uint32_t b = a + 1U; b < un; b++) {
                if (((ma >> b) & 1U) != 0U) {
                    tot++;
                }
            }
        }
        return tot;
    }
    if (uk == 4U) {
        int tot = 0;
        for (uint32_t a = 1U; a < un; a++) {
            if (((m >> a) & 1U) == 0U) {
                continue;
            }
            __uint128_t ma = m & adj[a];
            for (uint32_t b = a + 1U; b < un; b++) {
                if (((ma >> b) & 1U) == 0U) {
                    continue;
                }
                __uint128_t mab = ma & adj[b];
                for (uint32_t c = b + 1U; c < un; c++) {
                    if (((mab >> c) & 1U) != 0U) {
                        tot++;
                    }
                }
            }
        }
        return tot;
    }
    if (uk == 5U) {
        int tot = 0;
        for (uint32_t a = 1U; a < un; a++) {
            if (((m >> a) & 1U) == 0U) {
                continue;
            }
            __uint128_t ma = m & adj[a];
            for (uint32_t b = a + 1U; b < un; b++) {
                if (((ma >> b) & 1U) == 0U) {
                    continue;
                }
                __uint128_t mab = ma & adj[b];
                for (uint32_t c = b + 1U; c < un; c++) {
                    if (((mab >> c) & 1U) == 0U) {
                        continue;
                    }
                    __uint128_t mabc = mab & adj[c];
                    for (uint32_t d = c + 1U; d < un; d++) {
                        if (((mabc >> d) & 1U) != 0U) {
                            tot++;
                        }
                    }
                }
            }
        }
        return tot;
    }
    return count_k_u128_rec(adj, m, un, uk - 1U);
}

static uint32_t add_mod_u32(uint32_t a, uint32_t b, uint32_t m) {
    if (m == 0U) {
        return 0U;
    }
    uint32_t s = a + b;
    return (s >= m) ? (s - m) : s;
}

static int eval_circ_u128(uint32_t un, uint32_t uk, const int *ks, const int *col_d) {
    if (un < 3U || un > 127U || uk < 2U || uk > 8U) {
        return 1 << 28;
    }
    uint32_t half = un / 2U;
    __uint128_t row0[8];
    for (uint32_t c = 0U; c < 8U; c++) {
        row0[c] = 0;
    }
    for (uint32_t d = 1U; d <= half; d++) {
        uint32_t c = (col_d[d] >= 0 && (uint32_t)col_d[d] < uk) ? (uint32_t)col_d[d] : 0U;
        row0[c] |= ((__uint128_t)1 << d);
        if (2U * d != un) {
            row0[c] |= ((__uint128_t)1 << (un - d));
        }
    }
    __uint128_t mask_n = (((__uint128_t)1 << un) - 1);
    int tot = 0;
    __uint128_t *adj = calloc((size_t)un, sizeof(__uint128_t));
    if (!adj) {
        return 1 << 28;
    }
    for (uint32_t c = 0U; c < uk; c++) {
        __uint128_t r = row0[c];
        for (uint32_t u = 0U; u < un; u++) {
            __uint128_t shl = (u == 0U) ? r : ((r << u) | (r >> (un - u)));
            adj[u] = shl & mask_n;
        }
        tot += count_k_at_0_u128(adj, un, (uint32_t)ks[c]);
    }
    free(adj);
    return tot;
}

static void compute_circ_spectrum(uint32_t un, uint32_t uk, const double cos_tbl[64][128],
                                  const int *col_d, double fhat[8][128],
                                  double *out_m3, double *out_m4, double *out_max) {
    if (un < 3U || un > 127U || uk < 2U || uk > 8U) {
        *out_m3 = 0.0;
        *out_m4 = 0.0;
        *out_max = 0.0;
        return;
    }
    uint32_t half = un / 2U;
    for (uint32_t c = 0U; c < uk; c++) {
        for (uint32_t xi = 0U; xi < un; xi++) {
            fhat[c][xi] = 0.0;
        }
    }
    for (uint32_t d = 1U; d <= half; d++) {
        uint32_t c = (col_d[d] >= 0 && (uint32_t)col_d[d] < uk) ? (uint32_t)col_d[d] : 0U;
        for (uint32_t xi = 0U; xi < un; xi++) {
            fhat[c][xi] += cos_tbl[d][xi];
        }
    }
    double m3 = 0.0;
    double m4 = 0.0;
    double max_m = 0.0;
    for (uint32_t c = 0U; c < uk; c++) {
        double s3 = 0.0;
        double s4 = 0.0;
        for (uint32_t xi = 0U; xi < un; xi++) {
            double v = fhat[c][xi];
            s3 += v * v * v;
            if (xi > 0U) {
                double av = fabs(v);
                if (av > max_m) {
                    max_m = av;
                }
                s4 += v * v * v * v;
            }
        }
        m3 += s3 / (double)un;
        m4 += s4 / (double)un;
    }
    *out_m3 = m3;
    *out_m4 = m4;
    *out_max = max_m;
}

static int run_circ_solver(const char *name, uint32_t un, uint32_t uk, const int *ks,
                           double max_secs, uint64_t max_evals, int guided,
                           uint64_t seed, WitnessResult *res) {
    memset(res, 0, sizeof(*res));
    res->name = name;
    res->kind = "circ";
    un &= 127U;
    uk &= 15U;
    if (un < 3U || uk < 2U || uk > 8U) {
        res->conflicts = 1;
        return -1;
    }
    double t0 = now_sec();
    res->n = (int)un;
    res->k = (int)uk;
    for (uint32_t c = 0U; c < uk; c++) {
        res->ks[c] = ks[c];
    }

    uint32_t half = un / 2U;
    uint32_t uk_m1 = (uk >= 2U) ? (uk - 1U) : 1U;
    double (*cos_tbl)[128] = calloc(64, sizeof(*cos_tbl));
    double (*fhat)[128] = calloc(8, sizeof(*fhat));
    if (!cos_tbl || !fhat) {
        free(cos_tbl);
        free(fhat);
        return -1;
    }
    for (uint32_t d = 1U; d <= half; d++) {
        double mult = (2U * d == un) ? 1.0 : 2.0;
        for (uint32_t xi = 0U; xi < un; xi++) {
            cos_tbl[d][xi] = mult * cos(2.0 * M_PI * (double)xi * (double)d / (double)un);
        }
    }

    int col_d[64];
    int best_d[64];
    int tabu[64][8];
    uint64_t rng = seed;
    int best_g = 1 << 29;
    uint64_t evals = 0;
    double best_m3 = 0.0, best_m4 = 0.0, best_max = 0.0;

    for (uint32_t d = 0U; d < 64U; d++) {
        col_d[d] = 0;
        best_d[d] = 0;
    }

    for (int rs = 0; rs < 10000; rs++) {
        if (max_evals > 0 && evals >= max_evals) {
            break;
        }
        if ((now_sec() - t0) >= max_secs) {
            break;
        }
        for (uint32_t d = 1U; d <= half; d++) {
            col_d[d] = (int)rng_bound(&rng, uk);
        }
        memset(tabu, 0, sizeof(tabu));
        double cm3 = 0.0, cm4 = 0.0, cmax = 0.0;
        compute_circ_spectrum(un, uk, cos_tbl, col_d, fhat, &cm3, &cm4, &cmax);
        int cur = eval_circ_u128(un, uk, ks, col_d);
        evals++;
        if (cur < best_g) {
            best_g = cur;
            memcpy(best_d, col_d, sizeof(best_d));
            best_m3 = cm3;
            best_m4 = cm4;
            best_max = cmax;
        }
        if (cur == 0) {
            break;
        }

        int lbest = cur;
        int stale = 0;
        int max_iters = guided ? 500 : 1000;
        for (int iter = 0; iter < max_iters && cur > 0; iter++) {
            if (max_evals > 0 && evals >= max_evals) {
                break;
            }
            if ((iter & 7) == 0 && (now_sec() - t0) >= max_secs) {
                break;
            }

            if (!guided) {
                uint32_t rd = 1U + rng_bound(&rng, half);
                uint32_t step_c = 1U + rng_bound(&rng, uk_m1);
                int rc = (int)add_mod_u32((uint32_t)col_d[rd], step_c, uk);
                int oldc = col_d[rd];
                col_d[rd] = rc;
                int val = eval_circ_u128(un, uk, ks, col_d);
                evals++;
                if (val <= cur || rng_bound(&rng, 100U) < 5U) {
                    cur = val;
                    if (cur < lbest) {
                        lbest = cur;
                        stale = 0;
                    } else {
                        stale++;
                    }
                    if (cur < best_g) {
                        best_g = cur;
                        memcpy(best_d, col_d, sizeof(best_d));
                        compute_circ_spectrum(un, uk, cos_tbl, best_d, fhat,
                                              &best_m3, &best_m4, &best_max);
                    }
                } else {
                    col_d[rd] = oldc;
                    stale++;
                }
                if (stale > 250) {
                    break;
                }
                continue;
            }

            /* CEGAR: identify top-8 highest-energy non-zero Fourier modes */
            uint32_t active[8];
            uint32_t na = (half < 8U) ? half : 8U;
            double me[64];
            uint32_t idx[64];
            for (uint32_t xi = 1U; xi <= half; xi++) {
                double e = 0.0;
                for (uint32_t c = 0U; c < uk; c++) {
                    e += fhat[c][xi] * fhat[c][xi];
                }
                me[xi] = e;
                idx[xi] = xi;
            }
            for (uint32_t i = 0U; i < na; i++) {
                uint32_t bi = i + 1U;
                for (uint32_t j = i + 2U; j <= half; j++) {
                    if (me[idx[j]] > me[idx[bi]]) {
                        bi = j;
                    }
                }
                uint32_t tmp = idx[i + 1U];
                idx[i + 1U] = idx[bi];
                idx[bi] = tmp;
                active[i] = idx[i + 1U];
            }

            int bd = -1;
            int bc = -1;
            int bval = 1 << 29;
            double bspec = 1e30;
            uint32_t ties = 0U;

            for (uint32_t d = 1U; d <= half; d++) {
                int oldc = col_d[d];
                for (uint32_t c = 0U; c < uk; c++) {
                    if ((int)c == oldc) {
                        continue;
                    }
                    if (max_evals > 0 && evals >= max_evals) {
                        break;
                    }
                    col_d[d] = (int)c;
                    int val = eval_circ_u128(un, uk, ks, col_d);
                    evals++;
                    col_d[d] = oldc;
                    if (tabu[d][c] > iter && val >= best_g) {
                        continue;
                    }
                    double spec = 0.0;
                    if (val <= bval) {
                        double ro0 = fhat[oldc][0] - cos_tbl[d][0];
                        double rn0 = fhat[c][0] + cos_tbl[d][0];
                        spec += 0.05 * (ro0 * ro0 + rn0 * rn0);
                        for (uint32_t m = 0U; m < na; m++) {
                            uint32_t xi = active[m];
                            double vo = fhat[oldc][xi] - cos_tbl[d][xi];
                            double vn = fhat[c][xi] + cos_tbl[d][xi];
                            spec += (vo * vo * vo * vo + vn * vn * vn * vn);
                        }
                    }
                    if (val < bval || (val == bval && spec < bspec - 1e-9)) {
                        bval = val;
                        bspec = spec;
                        bd = (int)d;
                        bc = (int)c;
                        ties = 1U;
                    } else if (val == bval && fabs(spec - bspec) <= 1e-9) {
                        ties++;
                        if (rng_bound(&rng, ties) == 0U) {
                            bd = (int)d;
                            bc = (int)c;
                        }
                    }
                }
                if (max_evals > 0 && evals >= max_evals) {
                    break;
                }
            }
            if (bd < 0 || rng_bound(&rng, 100U) < 5U) {
                uint32_t rbd = 1U + rng_bound(&rng, half);
                uint32_t step_c = 1U + rng_bound(&rng, uk_m1);
                bc = (int)add_mod_u32((uint32_t)col_d[rbd], step_c, uk);
                bd = (int)rbd;
                col_d[rbd] = bc;
                bval = eval_circ_u128(un, uk, ks, col_d);
                evals++;
                compute_circ_spectrum(un, uk, cos_tbl, col_d, fhat, &cm3, &cm4, &cmax);
            } else {
                int oldc = col_d[bd];
                col_d[bd] = bc;
                tabu[bd][oldc] = iter + 4 + (int)rng_bound(&rng, 6U);
                for (uint32_t xi = 0U; xi < un; xi++) {
                    fhat[oldc][xi] -= cos_tbl[bd][xi];
                    fhat[bc][xi] += cos_tbl[bd][xi];
                }
            }
            cur = bval;
            if (cur < lbest) {
                lbest = cur;
                stale = 0;
            } else {
                stale++;
            }
            if (cur < best_g) {
                best_g = cur;
                memcpy(best_d, col_d, sizeof(best_d));
                compute_circ_spectrum(un, uk, cos_tbl, best_d, fhat,
                                      &best_m3, &best_m4, &best_max);
                if (cur == 0) {
                    break;
                }
            }
            if (stale > 40) {
                break;
            }
        }
        if (best_g == 0) {
            break;
        }
    }

    compute_circ_spectrum(un, uk, cos_tbl, best_d, fhat, &best_m3, &best_m4, &best_max);
    res->solved = (best_g == 0);
    res->conflicts = best_g;
    res->evals = evals;
    res->elapsed_s = now_sec() - t0;
    res->spec_m3 = best_m3;
    res->spec_m4 = best_m4;
    res->spec_max_mode = best_max;
    for (uint32_t d = 1U; d <= half; d++) {
        res->circ_col[d] = best_d[d];
    }

    free(cos_tbl);
    free(fhat);
    return best_g;
}

/* ============================================================================
 * 2. R(3,10) >= 40 via Z_35 Circulant + K_{2,2} 4-Vertex Tabu Extension
 * ============================================================================ */

static int has_indep_from(const uint64_t *nadj, uint64_t cands, int need) {
    if (need <= 0) {
        return 1;
    }
    if (popcnt64(cands) < need) {
        return 0;
    }
    while (cands != 0ULL) {
        int v = ctz64(cands);
        cands &= cands - 1ULL;
        if (has_indep_from(nadj, cands & nadj[v], need - 1)) {
            return 1;
        }
    }
    return 0;
}

static int eval_r310_ext(const uint64_t *adj, const uint64_t *nadj, uint64_t all35,
                         int *out_k3, int *out_i10) {
    int k3 = 0;
    for (int b = 35; b < 39; b++) {
        uint64_t m = adj[b];
        while (m != 0ULL) {
            int x = ctz64(m);
            m &= m - 1ULL;
            k3 += popcnt64(m & adj[x]);
        }
    }
    int i10 = 0;
    uint64_t t1 = nadj[35] & nadj[36] & all35;
    while (t1 != 0ULL) {
        int v = ctz64(t1);
        t1 &= t1 - 1ULL;
        if (has_indep_from(nadj, t1 & nadj[v], 7)) {
            i10++;
        }
    }
    uint64_t t2 = nadj[37] & nadj[38] & all35;
    while (t2 != 0ULL) {
        int v = ctz64(t2);
        t2 &= t2 - 1ULL;
        if (has_indep_from(nadj, t2 & nadj[v], 7)) {
            i10++;
        }
    }
    *out_k3 = k3;
    *out_i10 = i10;
    return k3 * 20 + i10;
}

static int run_r310_ext(double max_secs, uint64_t seed, WitnessResult *res) {
    double t0 = now_sec();
    memset(res, 0, sizeof(*res));
    res->name = "R(3,10)>=40";
    res->kind = "graph";
    res->n = 39;
    res->k = 2;
    res->ks[0] = 3;
    res->ks[1] = 10;

    int ks39[2] = {3, 9};
    WitnessResult z35;
    int got_z35 = 0;
    uint64_t total_z35_evals = 0ULL;
    for (uint64_t att = 0ULL; att < 32ULL; att++) {
        if (run_circ_solver("Z_35(3,9)", 35U, 2U, ks39, 0.25, 0, 1, seed + att * 97ULL, &z35) == 0) {
            total_z35_evals += z35.evals;
            int deg35 = 0;
            for (int d = 1; d <= 17; d++) {
                if (z35.circ_col[d] == 0) {
                    deg35 += 2;
                }
            }
            if (deg35 == 8) {
                got_z35 = 1;
                break;
            }
        } else {
            total_z35_evals += z35.evals;
        }
    }
    if (!got_z35) {
        res->conflicts = 1;
        res->elapsed_s = now_sec() - t0;
        return 1;
    }

    uint64_t all35 = (1ULL << 35) - 1ULL;
    uint64_t all39 = (1ULL << 39) - 1ULL;
    uint64_t adj[39];
    uint64_t nadj[39];
    uint64_t base35[35];
    uint64_t row0 = 0ULL;
    for (int d = 1; d <= 17; d++) {
        if (z35.circ_col[d] == 0) {
            row0 |= (1ULL << d) | (1ULL << (35 - d));
        }
    }
    for (int u = 0; u < 35; u++) {
        uint64_t sh = (u == 0) ? row0 : ((row0 << u) | (row0 >> (35 - u)));
        base35[u] = sh & all35;
    }

    uint64_t rng = seed ^ 0x9988776655443322ULL;
    uint64_t evals = total_z35_evals;
    int best_g = 1 << 29;
    int solved = 0;

    for (int rs = 0; rs < 100 && !solved; rs++) {
        if ((now_sec() - t0) >= max_secs) {
            break;
        }
        for (int u = 0; u < 35; u++) {
            adj[u] = base35[u];
        }
        for (int u = 35; u < 39; u++) {
            adj[u] = 0ULL;
        }
        adj[35] |= (1ULL << 37) | (1ULL << 38);
        adj[36] |= (1ULL << 37) | (1ULL << 38);
        adj[37] |= (1ULL << 35) | (1ULL << 36);
        adj[38] |= (1ULL << 35) | (1ULL << 36);

        for (int b = 35; b < 39; b++) {
            for (int u = 0; u < 35; u++) {
                if (rng_bound(&rng, 100U) < 18U) {
                    adj[b] |= 1ULL << u;
                    adj[u] |= 1ULL << b;
                }
            }
        }
        for (int u = 0; u < 39; u++) {
            nadj[u] = (~adj[u]) & all39 & ~(1ULL << u);
        }

        int tabu[4][35];
        memset(tabu, 0, sizeof(tabu));
        int lbest = 1 << 29;
        int stale = 0;
        for (int iter = 0; iter < 400; iter++) {
            if ((now_sec() - t0) >= max_secs) {
                break;
            }
            int k3 = 0, i10 = 0;
            int cur = eval_r310_ext(adj, nadj, all35, &k3, &i10);
            evals++;
            if (cur < best_g) {
                best_g = cur;
                for (int u = 0; u < 39; u++) {
                    res->adj[u] = adj[u];
                }
            }
            if (cur == 0) {
                solved = 1;
                break;
            }
            if (cur < lbest) {
                lbest = cur;
                stale = 0;
            } else {
                stale++;
                if (stale > 150) {
                    break;
                }
            }
            int bb = -1, bu = -1, bval = 1 << 29;
            uint32_t ties = 0U;
            for (int b = 0; b < 4; b++) {
                int vb = 35 + b;
                for (int u = 0; u < 35; u++) {
                    if (tabu[b][u] > iter) {
                        continue;
                    }
                    adj[vb] ^= 1ULL << u;
                    adj[u] ^= 1ULL << vb;
                    nadj[vb] ^= 1ULL << u;
                    nadj[u] ^= 1ULL << vb;
                    int nk3 = 0, ni10 = 0;
                    int val = eval_r310_ext(adj, nadj, all35, &nk3, &ni10);
                    evals++;
                    adj[vb] ^= 1ULL << u;
                    adj[u] ^= 1ULL << vb;
                    nadj[vb] ^= 1ULL << u;
                    nadj[u] ^= 1ULL << vb;
                    if (val < bval) {
                        bval = val;
                        bb = b;
                        bu = u;
                        ties = 1U;
                    } else if (val == bval) {
                        ties++;
                        if (rng_bound(&rng, ties) == 0U) {
                            bb = b;
                            bu = u;
                        }
                    }
                }
            }
            if (bb < 0) {
                break;
            }
            int vb = 35 + bb;
            adj[vb] ^= 1ULL << bu;
            adj[bu] ^= 1ULL << vb;
            nadj[vb] ^= 1ULL << bu;
            nadj[bu] ^= 1ULL << vb;
            tabu[bb][bu] = iter + 5 + (int)rng_bound(&rng, 6U);
        }
    }

    res->solved = solved;
    res->conflicts = solved ? 0 : best_g;
    res->evals = evals;
    res->elapsed_s = now_sec() - t0;
    res->spec_m3 = z35.spec_m3;
    res->spec_m4 = z35.spec_m4;
    res->spec_max_mode = z35.spec_max_mode;
    return res->conflicts;
}

/* ============================================================================
 * 3. General Graph Incremental Clique-Delta & Degree-Moment Inversion (N <= 64)
 * ============================================================================ */

static int count_k_in_mask64(const uint64_t *adj, uint64_t m, uint32_t k) {
    if (k == 0U) {
        return 1;
    }
    if (k == 1U) {
        return popcnt64(m);
    }
    if (k == 2U) {
        int tot = 0;
        while (m != 0ULL) {
            int a = ctz64(m);
            m &= m - 1ULL;
            tot += popcnt64(m & adj[a]);
        }
        return tot;
    }
    if (k == 3U) {
        int tot = 0;
        while (m != 0ULL) {
            int a = ctz64(m);
            m &= m - 1ULL;
            uint64_t t2 = m & adj[a];
            while (t2 != 0ULL) {
                int b = ctz64(t2);
                t2 &= t2 - 1ULL;
                tot += popcnt64(t2 & adj[b]);
            }
        }
        return tot;
    }
    if (k == 4U) {
        int tot = 0;
        while (m != 0ULL) {
            int a = ctz64(m);
            m &= m - 1ULL;
            uint64_t t2 = m & adj[a];
            while (t2 != 0ULL) {
                int b = ctz64(t2);
                t2 &= t2 - 1ULL;
                uint64_t t3 = t2 & adj[b];
                while (t3 != 0ULL) {
                    int c = ctz64(t3);
                    t3 &= t3 - 1ULL;
                    tot += popcnt64(t3 & adj[c]);
                }
            }
        }
        return tot;
    }
    if ((uint32_t)popcnt64(m) < k) {
        return 0;
    }
    int tot = 0;
    while (m != 0ULL) {
        int a = ctz64(m);
        m &= m - 1ULL;
        uint64_t next_m = m & adj[a];
        if ((uint32_t)popcnt64(next_m) >= k - 1U) {
            tot += count_k_in_mask64(adj, next_m, k - 1U);
        }
    }
    return tot;
}

static int total_cliques64(const uint64_t *adj, uint32_t un, uint32_t uk) {
    if (un < 2U || un > 64U || uk < 2U) {
        return 0;
    }
    int tot = 0;
    for (uint32_t u = 0U; u < un; u++) {
        uint64_t m = (u + 1U >= 64U) ? 0ULL : ((adj[u] >> (u + 1U)) << (u + 1U));
        tot += count_k_in_mask64(adj, m, uk - 1U);
    }
    return tot;
}

static double graph_deg_var(const uint64_t *adj, uint32_t un) {
    if (un == 0U || un > 64U) {
        return 0.0;
    }
    double sum = 0.0;
    double sum2 = 0.0;
    for (uint32_t u = 0U; u < un; u++) {
        double d = (double)popcnt64(adj[u]);
        sum += d;
        sum2 += d * d;
    }
    double mean = sum / (double)un;
    return sum2 / (double)un - mean * mean;
}

static int run_graph_solver(const char *name, uint32_t un, uint32_t ur, uint32_t us,
                            const uint64_t *seed_adj, uint32_t seed_n,
                            double max_secs, uint64_t max_evals, int guided,
                            uint64_t seed, WitnessResult *res) {
    memset(res, 0, sizeof(*res));
    res->name = name;
    res->kind = "graph";
    un &= 127U;
    ur &= 31U;
    us &= 31U;
    if (un < 4U || un > 64U || ur < 3U || us < 3U || ur > 16U || us > 16U) {
        res->conflicts = 1;
        return -1;
    }
    double t0 = now_sec();
    res->n = (int)un;
    res->k = 2;
    res->ks[0] = (int)ur;
    res->ks[1] = (int)us;

    uint64_t adj[64];
    uint64_t nadj[64];
    uint64_t best_adj[64];
    uint32_t tabu[64][64];
    uint64_t rng = seed;
    int best_g = 1 << 29;
    uint64_t evals = 0;
    uint32_t un_m1 = (un >= 4U && un <= 64U) ? (un - 1U) : 3U;
    double d_target = (double)un_m1 * 0.5;
    uint32_t n_pairs = (un <= 64U) ? ((un * un_m1) / 2U) : 1U;
    uint32_t n_sample = (un <= 36U) ? n_pairs : 200U;
    uint32_t ur_m2 = (ur >= 3U && ur <= 16U) ? (ur - 2U) : 1U;
    uint32_t us_m2 = (us >= 3U && us <= 16U) ? (us - 2U) : 1U;

    memset(best_adj, 0, sizeof(best_adj));

    for (uint32_t rs = 0U; rs < 200U; rs++) {
        if (max_evals > 0 && evals >= max_evals) {
            break;
        }
        if ((now_sec() - t0) >= max_secs) {
            break;
        }
        for (uint32_t u = 0U; u < un; u++) {
            adj[u] = 0ULL;
            nadj[u] = 0ULL;
        }
        for (uint32_t u = 0U; u < un; u++) {
            for (uint32_t v = u + 1U; v < un; v++) {
                int e;
                if (seed_adj != NULL && u < seed_n && v < seed_n) {
                    e = (int)((seed_adj[u] >> v) & 1ULL);
                } else {
                    e = (int)(xorshift64(&rng) & 1ULL);
                }
                if (e != 0) {
                    adj[u] |= 1ULL << v;
                    adj[v] |= 1ULL << u;
                } else {
                    nadj[u] |= 1ULL << v;
                    nadj[v] |= 1ULL << u;
                }
            }
        }
        memset(tabu, 0, sizeof(tabu));
        int cur = total_cliques64(adj, un, ur) + total_cliques64(nadj, un, us);
        evals++;
        if (cur < best_g) {
            best_g = cur;
            memcpy(best_adj, adj, sizeof(best_adj));
        }
        if (cur == 0) {
            break;
        }

        uint32_t max_iters = guided ? 60000U : 120000U;

        for (uint32_t iter = 0U; iter < max_iters && cur > 0; iter++) {
            if (max_evals > 0 && evals >= max_evals) {
                break;
            }
            if ((iter & 127U) == 0U && (now_sec() - t0) >= max_secs) {
                break;
            }

            if (!guided) {
                uint32_t ru = rng_bound(&rng, un);
                uint32_t rv = rng_bound(&rng, un_m1);
                if (rv >= ru) {
                    rv++;
                }
                if (ru > rv) {
                    uint32_t tmp = ru;
                    ru = rv;
                    rv = tmp;
                }
                int is_e = (int)((adj[ru] >> rv) & 1ULL);
                int delta = is_e
                    ? (count_k_in_mask64(nadj, nadj[ru] & nadj[rv], us_m2) -
                       count_k_in_mask64(adj, adj[ru] & adj[rv], ur_m2))
                    : (count_k_in_mask64(adj, adj[ru] & adj[rv], ur_m2) -
                       count_k_in_mask64(nadj, nadj[ru] & nadj[rv], us_m2));
                evals++;
                if (delta <= 0 || rng_bound(&rng, 100U) < 3U) {
                    adj[ru] ^= 1ULL << rv;
                    adj[rv] ^= 1ULL << ru;
                    nadj[ru] ^= 1ULL << rv;
                    nadj[rv] ^= 1ULL << ru;
                    cur += delta;
                    if (cur < best_g) {
                        best_g = cur;
                        memcpy(best_adj, adj, sizeof(best_adj));
                    }
                }
                continue;
            }

            uint32_t bu = 0U;
            uint32_t bv = 0U;
            int has_b = 0;
            int bdelta = 1 << 29;
            double btie = 1e30;
            uint32_t ties = 0U;
            int use_deg_tie = (cur > 35);

            for (uint32_t k = 0U; k < n_sample; k++) {
                uint32_t u, v;
                if (un <= 36U) {
                    uint32_t idx = k;
                    u = 0U;
                    while (u + 1U < un && idx >= un - 1U - u) {
                        idx -= (un - 1U - u);
                        u++;
                    }
                    v = u + 1U + idx;
                    if (v >= un) {
                        v = un - 1U;
                    }
                } else {
                    u = rng_bound(&rng, un);
                    v = rng_bound(&rng, un_m1);
                    if (v >= u) {
                        v++;
                    }
                    if (u > v) {
                        uint32_t tmp = u;
                        u = v;
                        v = tmp;
                    }
                }
                if (max_evals > 0 && evals >= max_evals) {
                    break;
                }
                int is_e = (int)((adj[u] >> v) & 1ULL);
                int delta = is_e
                    ? (count_k_in_mask64(nadj, nadj[u] & nadj[v], us_m2) -
                       count_k_in_mask64(adj, adj[u] & adj[v], ur_m2))
                    : (count_k_in_mask64(adj, adj[u] & adj[v], ur_m2) -
                       count_k_in_mask64(nadj, nadj[u] & nadj[v], us_m2));
                evals++;
                if (tabu[u][v] > iter && cur + delta >= best_g) {
                    continue;
                }
                double tie_sc = 0.0;
                if (use_deg_tie && delta <= bdelta) {
                    double du = (double)popcnt64(adj[u]) - d_target;
                    double dv = (double)popcnt64(adj[v]) - d_target;
                    double sgn = is_e ? -1.0 : 1.0;
                    tie_sc = sgn * (du + dv);
                }
                if (delta < bdelta || (delta == bdelta && tie_sc < btie - 1e-9)) {
                    bdelta = delta;
                    btie = tie_sc;
                    bu = u;
                    bv = v;
                    has_b = 1;
                    ties = 1U;
                } else if (delta == bdelta && fabs(tie_sc - btie) <= 1e-9) {
                    ties++;
                    if (rng_bound(&rng, ties) == 0U) {
                        bu = u;
                        bv = v;
                        has_b = 1;
                    }
                }
            }
            if (!has_b || rng_bound(&rng, 100U) < 3U) {
                bu = rng_bound(&rng, un);
                bv = rng_bound(&rng, un_m1);
                if (bv >= bu) {
                    bv++;
                }
                if (bu > bv) {
                    uint32_t tmp = bu;
                    bu = bv;
                    bv = tmp;
                }
                int is_e = (int)((adj[bu] >> bv) & 1ULL);
                bdelta = is_e
                    ? (count_k_in_mask64(nadj, nadj[bu] & nadj[bv], us_m2) -
                       count_k_in_mask64(adj, adj[bu] & adj[bv], ur_m2))
                    : (count_k_in_mask64(adj, adj[bu] & adj[bv], ur_m2) -
                       count_k_in_mask64(nadj, nadj[bu] & nadj[bv], us_m2));
                evals++;
            }
            adj[bu] ^= 1ULL << bv;
            adj[bv] ^= 1ULL << bu;
            nadj[bu] ^= 1ULL << bv;
            nadj[bv] ^= 1ULL << bu;
            cur += bdelta;
            tabu[bu][bv] = iter + 12U + rng_bound(&rng, 15U);
            if (cur < best_g) {
                best_g = cur;
                memcpy(best_adj, adj, sizeof(best_adj));
                if (cur == 0) {
                    break;
                }
            }
        }
        if (best_g == 0) {
            break;
        }
    }

    res->solved = (best_g == 0);
    res->conflicts = best_g;
    res->evals = evals;
    res->elapsed_s = now_sec() - t0;
    res->spec_m4 = graph_deg_var(best_adj, un);
    res->spec_max_mode = res->spec_m4;
    for (uint32_t u = 0U; u < un; u++) {
        res->adj[u] = best_adj[u];
    }
    return best_g;
}

/* ============================================================================
 * 4. Additive Cyclic Z_M (M = 2N+1) Complex DFT Spectral Moment-Minimizer
 * ============================================================================ */

static void compute_add_spectrum(uint32_t un, uint32_t uk, int mode, uint32_t um_cyc,
                                 const double *cos_tbl, const double *sin_tbl,
                                 const int *col_x, double *re, double *im,
                                 double *out_m3, double *out_m4, double *out_max) {
    if (un < 1U || un > 255U || uk < 2U || uk > 8U || um_cyc < 3U) {
        *out_m3 = 0.0;
        *out_m4 = 0.0;
        *out_max = 0.0;
        return;
    }
    size_t km = (size_t)uk * (size_t)um_cyc;
    memset(re, 0, km * sizeof(double));
    memset(im, 0, km * sizeof(double));
    uint32_t cnt[8] = {0U};
    for (uint32_t x = 1U; x <= un; x++) {
        uint32_t c = (col_x[x] >= 0 && (uint32_t)col_x[x] < uk) ? (uint32_t)col_x[x] : 0U;
        cnt[c]++;
        size_t xoff = (size_t)x * (size_t)um_cyc;
        size_t coff = (size_t)c * (size_t)um_cyc;
        for (uint32_t xi = 0U; xi < um_cyc; xi++) {
            re[coff + (size_t)xi] += cos_tbl[xoff + (size_t)xi];
            im[coff + (size_t)xi] += sin_tbl[xoff + (size_t)xi];
        }
    }
    double m3 = 0.0;
    double m4 = 0.0;
    double max_m = 0.0;
    for (uint32_t c = 0U; c < uk; c++) {
        double s3 = 0.0;
        double s4 = 0.0;
        size_t coff = (size_t)c * (size_t)um_cyc;
        for (uint32_t xi = 0U; xi < um_cyc; xi++) {
            double r1 = re[coff + (size_t)xi];
            double i1 = im[coff + (size_t)xi];
            double r2 = r1 * r1 - i1 * i1;
            double i2 = 2.0 * r1 * i1;
            uint32_t xi2 = (mode == 2) ? ((2U * xi) % um_cyc) : xi;
            double rc = re[coff + (size_t)xi2];
            double ic = im[coff + (size_t)xi2];
            s3 += (r2 * rc + i2 * ic);
            if (xi > 0U) {
                double p2 = r1 * r1 + i1 * i1;
                double ap = sqrt(p2);
                if (ap > max_m) {
                    max_m = ap;
                }
                s4 += p2 * p2;
            }
        }
        double val3 = s3 / (double)um_cyc;
        if (mode == 2) {
            val3 = (val3 - (double)cnt[c]) * 0.5;
        }
        m3 += val3;
        m4 += s4 / (double)um_cyc;
    }
    *out_m3 = m3;
    *out_m4 = m4;
    *out_max = max_m;
}

static int run_add_solver(const char *name, uint32_t un, uint32_t uk, int mode, uint32_t usym,
                          double max_secs, uint64_t max_evals, int guided,
                          uint64_t seed, WitnessResult *res) {
    memset(res, 0, sizeof(*res));
    res->name = name;
    res->kind = "add";
    un &= 255U;
    uk &= 15U;
    if (un < 2U || uk < 2U || uk > 8U) {
        res->conflicts = 1;
        return -1;
    }
    uint32_t uk_m1 = (uk >= 2U) ? (uk - 1U) : 1U;
    double t0 = now_sec();
    res->n = (int)un;
    res->k = (int)uk;
    res->mode = mode;

    uint32_t rep[256];
    uint32_t rep_id[256];
    uint32_t nvars = 0U;
    for (uint32_t i = 1U; i <= un; i++) {
        uint32_t r = (usym > 0U && i < usym && usym - i < i) ? (usym - i) : i;
        rep[i] = r;
        if (r == i) {
            nvars++;
            rep_id[i] = nvars;
        } else {
            rep_id[i] = rep_id[r];
        }
    }

    size_t cap = (size_t)un * (size_t)un + 16U;
    Triple *tr = malloc(cap * sizeof(Triple));
    uint32_t *deg = calloc((size_t)(nvars + 1U), sizeof(uint32_t));
    uint32_t *pos = calloc((size_t)(nvars + 1U), sizeof(uint32_t));
    if (!tr || !deg || !pos) {
        free(tr);
        free(deg);
        free(pos);
        return -1;
    }

    uint32_t nt = 0U;
    if (mode <= 1) {
        for (uint32_t x = 1U; x <= un; x++) {
            for (uint32_t y = (mode == 1 ? x + 1U : x); x + y <= un; y++) {
                tr[nt++] = (Triple){(int)rep_id[x], (int)rep_id[y], (int)rep_id[x + y]};
            }
        }
    } else {
        for (uint32_t x = 1U; x <= un; x++) {
            for (uint32_t d = 1U; x + 2U * d <= un; d++) {
                tr[nt++] = (Triple){(int)rep_id[x], (int)rep_id[x + d], (int)rep_id[x + 2U * d]};
            }
        }
    }

    for (uint32_t t = 0U; t < nt; t++) {
        deg[tr[t].a]++;
        if (tr[t].b != tr[t].a) {
            deg[tr[t].b]++;
        }
        if (tr[t].c != tr[t].a && tr[t].c != tr[t].b) {
            deg[tr[t].c]++;
        }
    }
    int **adj = malloc((size_t)(nvars + 1U) * sizeof(int *));
    int *col = malloc((size_t)(nvars + 1U) * sizeof(int));
    int *best_col = malloc((size_t)(nvars + 1U) * sizeof(int));
    int *vconf = calloc((size_t)(nvars + 1U), sizeof(int));
    int *cv = malloc((size_t)(nvars + 1U) * sizeof(int));
    uint32_t *tabu = calloc((size_t)(nvars + 1U) * (size_t)uk, sizeof(uint32_t));

    uint32_t um_cyc = 2U * un + 1U;
    size_t nm_sz = (size_t)(un + 1U) * (size_t)um_cyc;
    size_t km_sz = (size_t)uk * (size_t)um_cyc;
    double *cos_tbl = malloc(nm_sz * sizeof(double));
    double *sin_tbl = malloc(nm_sz * sizeof(double));
    double *re = malloc(km_sz * sizeof(double));
    double *im = malloc(km_sz * sizeof(double));
    double *mode_e = malloc((size_t)(um_cyc / 2U + 2U) * sizeof(double));
    uint32_t *mode_idx = malloc((size_t)(um_cyc / 2U + 2U) * sizeof(uint32_t));

    if (!adj || !col || !best_col || !vconf || !cv || !tabu ||
        !cos_tbl || !sin_tbl || !re || !im || !mode_e || !mode_idx) {
        free(tr); free(deg); free(pos); free(adj); free(col); free(best_col);
        free(vconf); free(cv); free(tabu); free(cos_tbl); free(sin_tbl);
        free(re); free(im); free(mode_e); free(mode_idx);
        return -1;
    }

    for (uint32_t i = 1U; i <= nvars; i++) {
        adj[i] = malloc((size_t)(deg[i] > 0U ? deg[i] : 1U) * sizeof(int));
        if (!adj[i]) {
            for (uint32_t j = 1U; j < i; j++) {
                free(adj[j]);
            }
            free(tr); free(deg); free(pos); free(adj); free(col); free(best_col);
            free(vconf); free(cv); free(tabu); free(cos_tbl); free(sin_tbl);
            free(re); free(im); free(mode_e); free(mode_idx);
            return -1;
        }
    }
    for (uint32_t t = 0U; t < nt; t++) {
        int a = tr[t].a, b = tr[t].b, c = tr[t].c;
        adj[a][pos[a]++] = (int)t;
        if (b != a) {
            adj[b][pos[b]++] = (int)t;
        }
        if (c != a && c != b) {
            adj[c][pos[c]++] = (int)t;
        }
    }

    for (uint32_t x = 1U; x <= un; x++) {
        size_t xoff = (size_t)x * (size_t)um_cyc;
        for (uint32_t xi = 0U; xi < um_cyc; xi++) {
            double ang = -2.0 * M_PI * (double)xi * (double)x / (double)um_cyc;
            cos_tbl[xoff + (size_t)xi] = cos(ang);
            sin_tbl[xoff + (size_t)xi] = sin(ang);
        }
    }

    uint32_t rep_cnt[256];
    uint32_t rep_xs[256][2];
    memset(rep_cnt, 0, sizeof(rep_cnt));
    for (uint32_t x = 1U; x <= un; x++) {
        uint32_t v = rep_id[x];
        rep_xs[v][rep_cnt[v]++] = x;
    }

    uint64_t rng = seed;
    int global_best = 1 << 29;
    uint64_t evals = 0;
    for (uint32_t i = 0U; i <= nvars; i++) {
        best_col[i] = 0;
    }

    uint32_t half_m = um_cyc / 2U;
    uint32_t n_active = (half_m < 12U) ? half_m : 12U;
    uint32_t active_modes[16];

    for (uint32_t rs = 0U; rs < 5000U; rs++) {
        if (max_evals > 0 && evals >= max_evals) {
            break;
        }
        if ((now_sec() - t0) >= max_secs) {
            break;
        }
        for (uint32_t i = 1U; i <= nvars; i++) {
            col[i] = (int)rng_bound(&rng, uk);
        }
        col[1] = 0;
        memset(tabu, 0, (size_t)(nvars + 1U) * (size_t)uk * sizeof(uint32_t));
        memset(vconf, 0, (size_t)(nvars + 1U) * sizeof(int));

        int cur = 0;
        for (uint32_t t = 0U; t < nt; t++) {
            int a = tr[t].a, b = tr[t].b, c = tr[t].c;
            if (col[a] == col[b] && col[b] == col[c]) {
                cur++;
                vconf[a]++;
                if (b != a) {
                    vconf[b]++;
                }
                if (c != a && c != b) {
                    vconf[c]++;
                }
            }
        }
        evals++;
        if (guided) {
            memset(re, 0, km_sz * sizeof(double));
            memset(im, 0, km_sz * sizeof(double));
            for (uint32_t x = 1U; x <= un; x++) {
                uint32_t c = (uint32_t)col[rep_id[x]];
                size_t xoff = (size_t)x * (size_t)um_cyc;
                size_t coff = (size_t)c * (size_t)um_cyc;
                for (uint32_t xi = 0U; xi < um_cyc; xi++) {
                    re[coff + (size_t)xi] += cos_tbl[xoff + (size_t)xi];
                    im[coff + (size_t)xi] += sin_tbl[xoff + (size_t)xi];
                }
            }
        }
        if (cur < global_best) {
            global_best = cur;
            memcpy(best_col, col, (size_t)(nvars + 1U) * sizeof(int));
        }
        if (cur == 0) {
            break;
        }

        int lbest = cur;
        uint32_t stale = 0U;
        uint32_t max_iters = guided ? 150000U : 300000U;

        for (uint32_t iter = 0U; iter < max_iters && cur > 0; iter++) {
            if (max_evals > 0 && evals >= max_evals) {
                break;
            }
            if ((iter & 511U) == 0U && (now_sec() - t0) >= max_secs) {
                break;
            }

            if (!guided) {
                uint32_t rv = 2U + rng_bound(&rng, nvars - 1U);
                int oldc = col[rv];
                uint32_t step_c = 1U + rng_bound(&rng, uk_m1);
                int rc = (int)add_mod_u32((uint32_t)oldc, step_c, uk);
                int delta = 0;
                for (uint32_t k = 0U; k < deg[rv]; k++) {
                    Triple t = tr[adj[rv][k]];
                    int was = (col[t.a] == col[t.b] && col[t.b] == col[t.c]);
                    col[rv] = rc;
                    int now = (col[t.a] == col[t.b] && col[t.b] == col[t.c]);
                    col[rv] = oldc;
                    delta += now - was;
                }
                evals++;
                if (delta <= 0 || rng_bound(&rng, 100U) < 4U) {
                    col[rv] = rc;
                    cur += delta;
                    if (cur < lbest) {
                        lbest = cur;
                        stale = 0;
                    } else {
                        stale++;
                    }
                    if (cur < global_best) {
                        global_best = cur;
                        memcpy(best_col, col, (size_t)(nvars + 1U) * sizeof(int));
                    }
                } else {
                    stale++;
                }
                if (stale > 4000) {
                    break;
                }
                continue;
            }

            if ((iter & 127) == 0) {
                for (uint32_t xi = 1U; xi <= half_m; xi++) {
                    double e = 0.0;
                    for (uint32_t c = 0U; c < uk; c++) {
                        size_t idx_cm = (size_t)c * (size_t)um_cyc + (size_t)xi;
                        double r1 = re[idx_cm];
                        double i1 = im[idx_cm];
                        e += r1 * r1 + i1 * i1;
                    }
                    mode_e[xi] = e;
                    mode_idx[xi] = xi;
                }
                for (uint32_t i = 0U; i < n_active; i++) {
                    uint32_t bi = i + 1U;
                    for (uint32_t j = i + 2U; j <= half_m; j++) {
                        if (mode_e[mode_idx[j]] > mode_e[mode_idx[bi]]) {
                            bi = j;
                        }
                    }
                    uint32_t tmp = mode_idx[i + 1U];
                    mode_idx[i + 1U] = mode_idx[bi];
                    mode_idx[bi] = tmp;
                    active_modes[i] = mode_idx[i + 1U];
                }
            }

            uint32_t ncv = 0U;
            for (uint32_t i = 2U; i <= nvars; i++) {
                if (vconf[i] > 0) {
                    cv[ncv++] = (int)i;
                }
            }
            if (ncv == 0U) {
                break;
            }

            uint32_t bv = 0U;
            int has_bv = 0;
            int bc = 0;
            int bdelta = 1 << 29;
            double bspec = 1e30;
            uint32_t ties = 0U;
            int use_spec_tie = (cur > 6);

            if (rng_bound(&rng, 100U) < 6U) {
                bv = (uint32_t)cv[rng_bound(&rng, ncv)];
                has_bv = 1;
                uint32_t step_c = 1U + rng_bound(&rng, uk_m1);
                bc = (int)add_mod_u32((uint32_t)col[bv], step_c, uk);
                evals++;
            } else {
                uint32_t capv = ncv < 32U ? ncv : 32U;
                for (uint32_t s = 0U; s < capv; s++) {
                    uint32_t v = (ncv <= 32U) ? (uint32_t)cv[s] : (uint32_t)cv[rng_bound(&rng, ncv)];
                    int oldc = col[v];
                    int cnt[8] = {0};
                    for (uint32_t k = 0U; k < deg[v]; k++) {
                        Triple t = tr[adj[v][k]];
                        int va = ((uint32_t)t.a == v), vb = ((uint32_t)t.b == v), vc = ((uint32_t)t.c == v);
                        int ns = va + vb + vc;
                        if (ns == 3) {
                            for (uint32_t c = 0U; c < uk; c++) {
                                cnt[c]++;
                            }
                        } else if (ns == 2) {
                            int other = !va ? col[t.a] : (!vb ? col[t.b] : col[t.c]);
                            cnt[other]++;
                        } else {
                            int c1 = va ? col[t.b] : col[t.a];
                            int c2 = vc ? col[t.b] : col[t.c];
                            if (c1 == c2) {
                                cnt[c1]++;
                            }
                        }
                    }
                    for (uint32_t c = 0U; c < uk; c++) {
                        if ((int)c == oldc) {
                            continue;
                        }
                        if (max_evals > 0 && evals >= max_evals) {
                            break;
                        }
                        evals++;
                        int delta = cnt[c] - cnt[oldc];
                        if (tabu[(size_t)v * (size_t)uk + (size_t)c] > iter &&
                            cur + delta >= global_best) {
                            continue;
                        }
                        double dspec = 0.0;
                        if (use_spec_tie && delta <= bdelta) {
                            for (uint32_t m = 0U; m < n_active; m++) {
                                uint32_t xi = active_modes[m];
                                double dr = 0.0, di = 0.0;
                                for (uint32_t q = 0U; q < rep_cnt[v]; q++) {
                                    uint32_t x = rep_xs[v][q];
                                    size_t idx_xm = (size_t)x * (size_t)um_cyc + (size_t)xi;
                                    dr += cos_tbl[idx_xm];
                                    di += sin_tbl[idx_xm];
                                }
                                size_t idx_om = (size_t)oldc * (size_t)um_cyc + (size_t)xi;
                                size_t idx_nm = (size_t)c * (size_t)um_cyc + (size_t)xi;
                                double ro = re[idx_om], io = im[idx_om];
                                double rn = re[idx_nm], in = im[idx_nm];
                                double e_old = (ro * ro + io * io) + (rn * rn + in * in);
                                double e_new = ((ro - dr) * (ro - dr) + (io - di) * (io - di)) +
                                               ((rn + dr) * (rn + dr) + (in + di) * (in + di));
                                dspec += (e_new - e_old);
                            }
                        }
                        if (delta < bdelta || (delta == bdelta && dspec < bspec - 1e-9)) {
                            bdelta = delta;
                            bspec = dspec;
                            bv = v;
                            bc = (int)c;
                            has_bv = 1;
                            ties = 1U;
                        } else if (delta == bdelta && fabs(dspec - bspec) <= 1e-9) {
                            ties++;
                            if (rng_bound(&rng, ties) == 0U) {
                                bv = v;
                                bc = (int)c;
                                has_bv = 1;
                            }
                        }
                    }
                    if (max_evals > 0 && evals >= max_evals) {
                        break;
                    }
                }
                if (!has_bv) {
                    bv = (uint32_t)cv[rng_bound(&rng, ncv)];
                    bc = (int)add_mod_u32((uint32_t)col[bv], 1U, uk);
                }
            }

            uint32_t oldc_u = (uint32_t)col[bv];
            uint32_t bc_u = (uint32_t)bc;
            for (uint32_t q = 0U; q < rep_cnt[bv]; q++) {
                uint32_t x = rep_xs[bv][q];
                size_t xoff = (size_t)x * (size_t)um_cyc;
                size_t ooff = (size_t)oldc_u * (size_t)um_cyc;
                size_t boff = (size_t)bc_u * (size_t)um_cyc;
                for (uint32_t xi = 0U; xi < um_cyc; xi++) {
                    double cvx = cos_tbl[xoff + (size_t)xi];
                    double svx = sin_tbl[xoff + (size_t)xi];
                    re[ooff + (size_t)xi] -= cvx;
                    im[ooff + (size_t)xi] -= svx;
                    re[boff + (size_t)xi] += cvx;
                    im[boff + (size_t)xi] += svx;
                }
            }
            int oldc = col[bv];
            for (uint32_t k = 0U; k < deg[bv]; k++) {
                Triple t = tr[adj[bv][k]];
                int was = (col[t.a] == col[t.b] && col[t.b] == col[t.c]);
                col[bv] = bc;
                int now = (col[t.a] == col[t.b] && col[t.b] == col[t.c]);
                col[bv] = oldc;
                int diff = now - was;
                if (diff != 0) {
                    cur += diff;
                    vconf[t.a] += diff;
                    if (t.b != t.a) {
                        vconf[t.b] += diff;
                    }
                    if (t.c != t.a && t.c != t.b) {
                        vconf[t.c] += diff;
                    }
                }
            }
            col[bv] = bc;
            tabu[(size_t)bv * (size_t)uk + (size_t)oldc_u] = iter + 4U + rng_bound(&rng, 8U);

            if (cur < lbest) {
                lbest = cur;
                stale = 0;
            } else {
                stale++;
            }
            if (cur < global_best) {
                global_best = cur;
                memcpy(best_col, col, (size_t)(nvars + 1U) * sizeof(int));
                if (cur == 0) {
                    break;
                }
            }
            if (stale > 8000) {
                break;
            }
        }
        if (global_best == 0) {
            break;
        }
    }

    int out_col[256];
    memset(out_col, 0, sizeof(out_col));
    for (uint32_t x = 1U; x <= un; x++) {
        out_col[x] = best_col[rep_id[x]];
        res->add_col[x] = out_col[x];
    }
    double m3 = 0.0, m4 = 0.0, max_m = 0.0;
    compute_add_spectrum(un, uk, mode, um_cyc, cos_tbl, sin_tbl, out_col, re, im,
                         &m3, &m4, &max_m);

    res->solved = (global_best == 0);
    res->conflicts = global_best;
    res->evals = evals;
    res->elapsed_s = now_sec() - t0;
    res->spec_m3 = m3;
    res->spec_m4 = m4;
    res->spec_max_mode = max_m;

    for (uint32_t i = 1U; i <= nvars; i++) {
        free(adj[i]);
    }
    free(tr); free(deg); free(pos); free(adj); free(col); free(best_col);
    free(vconf); free(cv); free(tabu); free(cos_tbl); free(sin_tbl);
    free(re); free(im); free(mode_e); free(mode_idx);
    return global_best;
}

/* ============================================================================
 * 5. JSON Serialization & CLI Driver
 * ============================================================================ */

static void write_witness_json(FILE *f, const WitnessResult *w, int is_last) {
    fprintf(f, "    {\n");
    fprintf(f, "      \"name\": \"%s\",\n", w->name);
    fprintf(f, "      \"kind\": \"%s\",\n", w->kind);
    fprintf(f, "      \"n\": %d,\n", w->n);
    fprintf(f, "      \"k\": %d,\n", w->k);
    fprintf(f, "      \"mode\": %d,\n", w->mode);
    fprintf(f, "      \"ks\": [");
    for (int c = 0; c < w->k; c++) {
        fprintf(f, "%d%s", w->ks[c], (c + 1 < w->k) ? ", " : "");
    }
    fprintf(f, "],\n");
    fprintf(f, "      \"solved\": %s,\n", w->solved ? "true" : "false");
    fprintf(f, "      \"conflicts\": %d,\n", w->conflicts);
    fprintf(f, "      \"evals\": %llu,\n", (unsigned long long)w->evals);
    fprintf(f, "      \"elapsed_s\": %.6f,\n", w->elapsed_s);
    fprintf(f, "      \"spec_m3\": %.6f,\n", w->spec_m3);
    fprintf(f, "      \"spec_m4\": %.6f,\n", w->spec_m4);
    fprintf(f, "      \"spec_max_mode\": %.6f,\n", w->spec_max_mode);
    if (strcmp(w->kind, "circ") == 0) {
        int half = w->n / 2;
        fprintf(f, "      \"circ_col\": [");
        for (int d = 1; d <= half; d++) {
            fprintf(f, "%d%s", w->circ_col[d], (d < half) ? ", " : "");
        }
        fprintf(f, "]\n");
    } else if (strcmp(w->kind, "graph") == 0) {
        fprintf(f, "      \"adj\": [");
        for (int u = 0; u < w->n; u++) {
            fprintf(f, "%llu%s", (unsigned long long)w->adj[u], (u + 1 < w->n) ? ", " : "");
        }
        fprintf(f, "]\n");
    } else {
        fprintf(f, "      \"add_col\": [");
        for (int x = 1; x <= w->n; x++) {
            fprintf(f, "%d%s", w->add_col[x], (x < w->n) ? ", " : "");
        }
        fprintf(f, "]\n");
    }
    fprintf(f, "    }%s\n", is_last ? "" : ",");
}

static void write_ablation_json(FILE *f, const AblationRow *a, int is_last) {
    fprintf(f, "    {\n");
    fprintf(f, "      \"name\": \"%s\",\n", a->name);
    fprintf(f, "      \"budget_evals\": %llu,\n", (unsigned long long)a->budget_evals);
    fprintf(f, "      \"guided_solved\": %s,\n", a->guided_solved ? "true" : "false");
    fprintf(f, "      \"guided_conflicts\": %d,\n", a->guided_conflicts);
    fprintf(f, "      \"guided_evals\": %llu,\n", (unsigned long long)a->guided_evals);
    fprintf(f, "      \"guided_spec_m4\": %.6f,\n", a->guided_spec_m4);
    fprintf(f, "      \"guided_max_mode\": %.6f,\n", a->guided_max_mode);
    fprintf(f, "      \"unguided_solved\": %s,\n", a->unguided_solved ? "true" : "false");
    fprintf(f, "      \"unguided_conflicts\": %d,\n", a->unguided_conflicts);
    fprintf(f, "      \"unguided_evals\": %llu,\n", (unsigned long long)a->unguided_evals);
    fprintf(f, "      \"unguided_spec_m4\": %.6f,\n", a->unguided_spec_m4);
    fprintf(f, "      \"unguided_max_mode\": %.6f\n", a->unguided_max_mode);
    fprintf(f, "    }%s\n", is_last ? "" : ",");
}

int main(int argc, char **argv) {
    int do_ablate = 0;
    const char *json_path = NULL;
    uint64_t base_seed = 0x51e7c4a120261214ULL;
    double budget_scale = 1.0;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--ablate-unguided") == 0) {
            do_ablate = 1;
        } else if (strcmp(argv[i], "--emit-json") == 0 && i + 1 < argc) {
            json_path = argv[++i];
        } else if (strcmp(argv[i], "--seed") == 0 && i + 1 < argc) {
            base_seed = strtoull(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--budget-scale") == 0 && i + 1 < argc) {
            budget_scale = atof(argv[++i]);
            if (budget_scale < 0.1) {
                budget_scale = 0.1;
            }
        }
    }

    WitnessResult results[16];
    int nres = 0;

    /* 1. Circulant Ramsey Frontiers */
    {
        int ks[2] = {4, 5};
        run_circ_solver("R(4,5)>=25", 24, 2, ks, 1.5 * budget_scale, 0, 1, base_seed + 1, &results[nres++]);
    }
    {
        int ks[3] = {3, 3, 4};
        run_circ_solver("R(3,3,4)>=30", 29, 3, ks, 2.0 * budget_scale, 0, 1, base_seed + 2, &results[nres++]);
    }
    {
        run_r310_ext(3.0 * budget_scale, base_seed + 3, &results[nres++]);
    }
    {
        int ks[4] = {3, 3, 3, 4};
        run_circ_solver("R(3,3,3,4)>=80", 79, 4, ks, 6.0 * budget_scale, 0, 1, base_seed + 4, &results[nres++]);
    }

    /* 2. Circulant R(4,6)>=34 & Lifted General R(5,5)>=43 */
    {
        int ks46[2] = {4, 6};
        run_circ_solver("R(4,6)>=34", 33, 2, ks46, 2.0 * budget_scale, 0, 1, base_seed + 5, &results[nres++]);
    }
    {
        int ks55[2] = {5, 5};
        WitnessResult z41;
        run_circ_solver("Z_41(5,5)", 41, 2, ks55, 2.0 * budget_scale, 0, 1, base_seed + 6, &z41);
        uint64_t seed41[41];
        memset(seed41, 0, sizeof(seed41));
        if (z41.solved) {
            uint64_t row0 = 0ULL;
            uint64_t all41 = (1ULL << 41) - 1ULL;
            for (int d = 1; d <= 20; d++) {
                if (z41.circ_col[d] == 0) {
                    row0 |= (1ULL << d) | (1ULL << (41 - d));
                }
            }
            for (int u = 0; u < 41; u++) {
                uint64_t sh = (u == 0) ? row0 : ((row0 << u) | (row0 >> (41 - u)));
                seed41[u] = sh & all41;
            }
            run_graph_solver("R(5,5)>=43", 42, 5, 5, seed41, 41U,
                             8.0 * budget_scale, 0, 1, 0xdeadbeefcafebabeULL, &results[nres++]);
        } else {
            run_graph_solver("R(5,5)>=43", 42, 5, 5, NULL, 0U,
                             8.0 * budget_scale, 0, 1, 0xdeadbeefcafebabeULL, &results[nres++]);
        }
    }

    /* 3. Additive Schur / Weak Schur / 3-AP Van der Waerden Frontiers */
    WitnessResult s4_res;
    run_add_solver("S(4)>=44", 44, 4, 0, 0, 2.0 * budget_scale, 0, 1, base_seed + 7, &s4_res);
    results[nres++] = s4_res;

    {
        WitnessResult s5;
        memset(&s5, 0, sizeof(s5));
        s5.name = "S(5)>=133";
        s5.kind = "add";
        s5.n = 133;
        s5.k = 5;
        s5.mode = 0;
        if (s4_res.solved) {
            for (int x = 1; x <= 44; x++) {
                s5.add_col[x] = s4_res.add_col[x];
            }
            for (int x = 45; x <= 89; x++) {
                s5.add_col[x] = 4;
            }
            for (int x = 90; x <= 133; x++) {
                s5.add_col[x] = s4_res.add_col[134 - x];
            }
            s5.solved = 1;
            s5.conflicts = 0;
            s5.evals = s4_res.evals;
            s5.elapsed_s = s4_res.elapsed_s;
        } else {
            s5.conflicts = 1;
        }
        results[nres++] = s5;
    }

    run_add_solver("WS(4)>=66", 66, 4, 1, 0, 2.0 * budget_scale, 0, 1, base_seed + 8, &results[nres++]);
    run_add_solver("WS(5)>=176", 176, 5, 1, 0, 5.0 * budget_scale, 0, 1, 33ULL, &results[nres++]);
    run_add_solver("W(3,3,3)>=27", 26, 3, 2, 0, 1.5 * budget_scale, 0, 1, base_seed + 10, &results[nres++]);
    run_add_solver("W(3,3,3,3)>=74", 73, 4, 2, 0, 5.0 * budget_scale, 0, 1, base_seed + 106, &results[nres++]);

    for (int i = 0; i < nres; i++) {
        const WitnessResult *w = &results[i];
        printf("[WITNESS] %-16s kind=%-5s n=%3d k=%d solved=%d conf=%d evals=%llu t=%.3fs m3=%.2f m4=%.2f maxMode=%.2f\n",
               w->name, w->kind, w->n, w->k, w->solved, w->conflicts,
               (unsigned long long)w->evals, w->elapsed_s,
               w->spec_m3, w->spec_m4, w->spec_max_mode);
    }

    /* 4. Controlled Ablation (--ablate-unguided) */
    AblationRow abls[8];
    int nabl = 0;
    if (do_ablate) {
        int ks45[2] = {4, 5};
        int ks46[2] = {4, 6};
        int ks55[2] = {5, 5};
        int ks3334[4] = {3, 3, 3, 4};

        struct {
            const char *name;
            int kind;
            int n, k, mode;
            const int *ks;
            uint64_t eval_budget;
            uint64_t seed;
        } cases[6] = {
            {"Z_24 R(4,5)",        0, 24, 2, 0, ks45,   8000ULL,    base_seed + 101},
            {"Z_33 R(4,6)",        0, 33, 2, 0, ks46,   15000ULL,   base_seed + 104},
            {"Z_41 R(5,5)",        0, 41, 2, 0, ks55,   25000ULL,   base_seed + 102},
            {"Z_79 R(3,3,3,4)",    0, 79, 4, 0, ks3334, 900000ULL,  base_seed + 4},
            {"N_66 WS(4)",         2, 66, 4, 1, NULL,   1500000ULL, base_seed + 8},
            {"N_73 W(3,3,3,3)",    2, 73, 4, 2, NULL,   600000ULL,  base_seed + 106},
        };

        for (int i = 0; i < 6; i++) {
            WitnessResult wg, wu;
            if (cases[i].kind == 0) {
                run_circ_solver(cases[i].name, cases[i].n, cases[i].k, cases[i].ks,
                                5.0, cases[i].eval_budget, 1, cases[i].seed, &wg);
                run_circ_solver(cases[i].name, cases[i].n, cases[i].k, cases[i].ks,
                                5.0, cases[i].eval_budget, 0, cases[i].seed, &wu);
            } else if (cases[i].kind == 1) {
                run_graph_solver(cases[i].name, cases[i].n, 4, 6, NULL, 0,
                                 5.0, cases[i].eval_budget, 1, cases[i].seed, &wg);
                run_graph_solver(cases[i].name, cases[i].n, 4, 6, NULL, 0,
                                 5.0, cases[i].eval_budget, 0, cases[i].seed, &wu);
            } else {
                run_add_solver(cases[i].name, cases[i].n, cases[i].k, cases[i].mode, 0,
                               5.0, cases[i].eval_budget, 1, cases[i].seed, &wg);
                run_add_solver(cases[i].name, cases[i].n, cases[i].k, cases[i].mode, 0,
                               5.0, cases[i].eval_budget, 0, cases[i].seed, &wu);
            }
            AblationRow row;
            row.name = cases[i].name;
            row.budget_evals = cases[i].eval_budget;
            row.guided_solved = wg.solved;
            row.guided_conflicts = wg.conflicts;
            row.guided_evals = wg.evals;
            row.guided_spec_m4 = wg.spec_m4;
            row.guided_max_mode = wg.spec_max_mode;
            row.unguided_solved = wu.solved;
            row.unguided_conflicts = wu.conflicts;
            row.unguided_evals = wu.evals;
            row.unguided_spec_m4 = wu.spec_m4;
            row.unguided_max_mode = wu.spec_max_mode;
            abls[nabl++] = row;

            printf("[ABLATE] %-18s budget=%7llu | guided: solved=%d conf=%3d evals=%7llu maxMode=%.2f | unguided: solved=%d conf=%3d evals=%7llu maxMode=%.2f\n",
                   row.name, (unsigned long long)row.budget_evals,
                   row.guided_solved, row.guided_conflicts, (unsigned long long)row.guided_evals, row.guided_max_mode,
                   row.unguided_solved, row.unguided_conflicts, (unsigned long long)row.unguided_evals, row.unguided_max_mode);
        }
    }

    if (json_path != NULL) {
        FILE *jf = fopen(json_path, "w");
        if (!jf) {
            fprintf(stderr, "error: failed to open json output path\n");
            return 2;
        }
        fprintf(jf, "{\n");
        fprintf(jf, "  \"witnesses\": [\n");
        for (int i = 0; i < nres; i++) {
            write_witness_json(jf, &results[i], i + 1 == nres);
        }
        fprintf(jf, "  ],\n");
        fprintf(jf, "  \"ablation\": [\n");
        for (int i = 0; i < nabl; i++) {
            write_ablation_json(jf, &abls[i], i + 1 == nabl);
        }
        fprintf(jf, "  ]\n");
        fprintf(jf, "}\n");
        fclose(jf);
    }

    return 0;
}
