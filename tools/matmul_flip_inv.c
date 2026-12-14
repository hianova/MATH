/* SPDX-License-Identifier: MIT */
/*
 * matmul_flip_inv.c — Bit-Packed F_2 Flip-Graph + CEGAR Pruning + Adelic Hensel Lifter
 *
 * Self-contained native -O3 C17 engine for exact matrix multiplication tensor inversion:
 *   1. Bit-packed F_2 (64-bit word ops) Flip-Graph search (flip / reduce / plus)
 *   2. Bilinear factor-overlap/collision potential + 2-step reduce lookahead
 *   3. CEGAR dead-branch feature-mask pruning + Zobrist state-hash cycle filter
 *   4. Guided vs. Unguided (--ablate-unguided) comparison under identical seed & flip budget
 *   5. Adelic Hensel Lifting (F_2 -> Z/2^k Z -> Z) with coefficient height minimization
 *      and multi-prime consistency checks (p in {2, 3, 5, 7})
 *   6. Exact brute-force triple-sum verification over all (m*n)*(n*p)*(m*p) entries
 */

#include <inttypes.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MF_MAX_DIM 20U
#define MF_MAX_RANK 64U
#define MF_MAX_EQS 4096U
#define MF_MAX_VARS (MF_MAX_RANK * 3U * MF_MAX_DIM)
#define MF_VAR_WORDS ((MF_MAX_VARS + 63U) / 64U)
#define MF_EQ_WORDS ((MF_MAX_EQS + 63U) / 64U)
#define MF_HASH_SIZE 65536U
#define MF_POOL_SIZE 32U
#define MF_WALKERS 1U
#define MF_COEFF_BOUND INT64_C(32768)

typedef struct {
    uint32_t m;
    uint32_t n;
    uint32_t p;
    uint32_t na;
    uint32_t nb;
    uint32_t nc;
    uint32_t rank;
    uint64_t f[3][MF_MAX_RANK];
} f2_scheme_t;

typedef struct {
    uint32_t m;
    uint32_t n;
    uint32_t p;
    uint32_t na;
    uint32_t nb;
    uint32_t nc;
    uint32_t rank;
    int64_t f[3][MF_MAX_RANK][MF_MAX_DIM];
    int64_t max_abs;
    uint32_t nonzero_count;
    uint32_t lift_k;
    bool valid;
} z_scheme_t;

typedef struct {
    uint32_t idx_a;
    uint32_t idx_b;
    uint8_t mode;
    uint8_t dir;
} flip_move_t;

typedef struct {
    uint32_t best_rank;
    uint32_t start_rank;
    uint64_t flips_used;
    uint64_t flips_to_best;
    uint64_t cands_evaluated;
    uint64_t cands_pruned;
    uint64_t reduces;
    uint64_t plus_moves;
    double elapsed_ms;
    bool exact_ok;
} search_stats_t;

typedef struct {
    uint64_t rng_state;
    uint64_t visited[MF_HASH_SIZE];
    uint32_t visited_gen[MF_HASH_SIZE];
    uint32_t cur_gen;
    uint32_t feat_viol[256];
    uint32_t feat_good[256];
    uint64_t cegar_prune_mask;
    uint64_t window_feats[128];
    uint32_t window_len;
    uint32_t window_pos;
} search_ctx_t;

/* -------------------------------------------------------------------------- */
/* Bit & PRNG Primitives (Zero UB / NSW-0)                                    */
/* -------------------------------------------------------------------------- */

static uint32_t popcnt64(uint64_t x) {
    x = x - ((x >> 1U) & UINT64_C(0x5555555555555555));
    x = (x & UINT64_C(0x3333333333333333)) + ((x >> 2U) & UINT64_C(0x3333333333333333));
    x = (x + (x >> 4U)) & UINT64_C(0x0F0F0F0F0F0F0F0F);
    return (uint32_t)((x * UINT64_C(0x0101010101010101)) >> 56U);
}

static uint64_t splitmix64(uint64_t x) {
    x += UINT64_C(0x9E3779B97F4A7C15);
    x = (x ^ (x >> 30U)) * UINT64_C(0xBF58476D1CE4E5B9);
    x = (x ^ (x >> 27U)) * UINT64_C(0x94D049BB133111EB);
    return x ^ (x >> 31U);
}

static uint64_t rng_next(uint64_t *state) {
    uint64_t z = *state + UINT64_C(0x9E3779B97F4A7C15);
    *state = z;
    return splitmix64(z);
}

static uint64_t now_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return 0U;
    }
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

static uint32_t target_entry(uint32_t m, uint32_t n, uint32_t p,
                             uint32_t a, uint32_t b, uint32_t c) {
    uint32_t i = a / n;
    uint32_t k1 = a % n;
    uint32_t k2 = b / p;
    uint32_t j1 = b % p;
    uint32_t i2 = c / p;
    uint32_t j2 = c % p;
    (void)m;
    return (i == i2 && k1 == k2 && j1 == j2) ? 1U : 0U;
}

static bool f2_verify_exact(const f2_scheme_t *s) {
    if (!s || s->na > MF_MAX_DIM || s->nb > MF_MAX_DIM || s->nc > MF_MAX_DIM ||
        s->rank > MF_MAX_RANK) {
        return false;
    }
    uint64_t col_u[MF_MAX_DIM];
    uint64_t col_v[MF_MAX_DIM];
    uint64_t col_w[MF_MAX_DIM];
    for (uint32_t a = 0U; a < s->na; ++a) {
        uint64_t mask = 0U;
        for (uint32_t t = 0U; t < s->rank; ++t) {
            if ((s->f[0][t] >> a) & 1U) {
                mask |= (UINT64_C(1) << t);
            }
        }
        col_u[a] = mask;
    }
    for (uint32_t b = 0U; b < s->nb; ++b) {
        uint64_t mask = 0U;
        for (uint32_t t = 0U; t < s->rank; ++t) {
            if ((s->f[1][t] >> b) & 1U) {
                mask |= (UINT64_C(1) << t);
            }
        }
        col_v[b] = mask;
    }
    for (uint32_t c = 0U; c < s->nc; ++c) {
        uint64_t mask = 0U;
        for (uint32_t t = 0U; t < s->rank; ++t) {
            if ((s->f[2][t] >> c) & 1U) {
                mask |= (UINT64_C(1) << t);
            }
        }
        col_w[c] = mask;
    }
    for (uint32_t a = 0U; a < s->na; ++a) {
        for (uint32_t b = 0U; b < s->nb; ++b) {
            uint64_t uv = col_u[a] & col_v[b];
            for (uint32_t c = 0U; c < s->nc; ++c) {
                uint32_t got = popcnt64(uv & col_w[c]) & 1U;
                uint32_t exp = target_entry(s->m, s->n, s->p, a, b, c);
                if (got != exp) {
                    return false;
                }
            }
        }
    }
    return true;
}

/* -------------------------------------------------------------------------- */
/* Initial Decompositions (Schoolbook & Strassen^2)                           */
/* -------------------------------------------------------------------------- */

static void init_schoolbook(uint32_t m, uint32_t n, uint32_t p, f2_scheme_t *s) {
    memset(s, 0, sizeof(*s));
    s->m = m;
    s->n = n;
    s->p = p;
    s->na = m * n;
    s->nb = n * p;
    s->nc = m * p;
    uint32_t r = 0U;
    for (uint32_t i = 0U; i < m; ++i) {
        for (uint32_t k = 0U; k < n; ++k) {
            for (uint32_t j = 0U; j < p; ++j) {
                if (r < MF_MAX_RANK) {
                    s->f[0][r] = UINT64_C(1) << (i * n + k);
                    s->f[1][r] = UINT64_C(1) << (k * p + j);
                    s->f[2][r] = UINT64_C(1) << (i * p + j);
                    r++;
                }
            }
        }
    }
    s->rank = r;
}

static void init_strassen_sq_4x4x4(f2_scheme_t *s) {
    static const uint64_t st_u[7] = {
        0x9U, /* a00 + a11 (bits 0, 3) */
        0xCU, /* a10 + a11 (bits 2, 3) */
        0x1U, /* a00 */
        0x8U, /* a11 */
        0x3U, /* a00 + a01 (bits 0, 1) */
        0x5U, /* a10 + a00 (bits 2, 0) */
        0xAU  /* a01 + a11 (bits 1, 3) */
    };
    static const uint64_t st_v[7] = {
        0x9U, /* b00 + b11 */
        0x1U, /* b00 */
        0xAU, /* b01 + b11 */
        0x5U, /* b10 + b00 */
        0x8U, /* b11 */
        0x3U, /* b00 + b01 */
        0xCU  /* b10 + b11 */
    };
    static const uint64_t st_w[7] = {
        0x9U, /* c00 + c11 */
        0xCU, /* c10 + c11 */
        0xAU, /* c01 + c11 */
        0x5U, /* c00 + c10 */
        0x3U, /* c00 + c01 */
        0x8U, /* c11 */
        0x1U  /* c00 */
    };
    memset(s, 0, sizeof(*s));
    s->m = 4U;
    s->n = 4U;
    s->p = 4U;
    s->na = 16U;
    s->nb = 16U;
    s->nc = 16U;
    s->rank = 49U;

    uint32_t t = 0U;
    for (uint32_t o = 0U; o < 7U; ++o) {
        for (uint32_t q = 0U; q < 7U; ++q) {
            uint64_t uu = 0U;
            uint64_t vv = 0U;
            uint64_t ww = 0U;
            for (uint32_t b1 = 0U; b1 < 4U; ++b1) {
                uint32_t r1 = b1 >> 1U;
                uint32_t c1 = b1 & 1U;
                for (uint32_t b2 = 0U; b2 < 4U; ++b2) {
                    uint32_t r2 = b2 >> 1U;
                    uint32_t c2 = b2 & 1U;
                    uint32_t bit = ((r1 << 1U) | r2) * 4U + ((c1 << 1U) | c2);
                    if (((st_u[o] >> b1) & 1U) && ((st_u[q] >> b2) & 1U)) {
                        uu |= (UINT64_C(1) << bit);
                    }
                    if (((st_v[o] >> b1) & 1U) && ((st_v[q] >> b2) & 1U)) {
                        vv |= (UINT64_C(1) << bit);
                    }
                    if (((st_w[o] >> b1) & 1U) && ((st_w[q] >> b2) & 1U)) {
                        ww |= (UINT64_C(1) << bit);
                    }
                }
            }
            s->f[0][t] = uu;
            s->f[1][t] = vv;
            s->f[2][t] = ww;
            t++;
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Flip-Graph Moves: Reduce, Flip, Plus & Zobrist State Hash                  */
/* -------------------------------------------------------------------------- */

static void f2_remove_term(f2_scheme_t *s, uint32_t idx) {
    uint32_t last = s->rank - 1U;
    if (idx != last) {
        s->f[0][idx] = s->f[0][last];
        s->f[1][idx] = s->f[1][last];
        s->f[2][idx] = s->f[2][last];
    }
    s->rank = last;
}

static uint32_t f2_reduce_all(f2_scheme_t *s) {
    uint32_t drops = 0U;
    bool changed = true;
    while (changed) {
        changed = false;
        for (uint32_t i = 0U; i < s->rank; ) {
            if (s->f[0][i] == 0U || s->f[1][i] == 0U || s->f[2][i] == 0U) {
                f2_remove_term(s, i);
                drops++;
                changed = true;
            } else {
                i++;
            }
        }
        for (uint32_t i = 0U; i < s->rank && !changed; ++i) {
            for (uint32_t j = i + 1U; j < s->rank; ++j) {
                uint32_t eq0 = (s->f[0][i] == s->f[0][j]) ? 1U : 0U;
                uint32_t eq1 = (s->f[1][i] == s->f[1][j]) ? 1U : 0U;
                uint32_t eq2 = (s->f[2][i] == s->f[2][j]) ? 1U : 0U;
                if (eq0 + eq1 + eq2 >= 2U) {
                    if (!eq0) {
                        s->f[0][i] ^= s->f[0][j];
                    } else if (!eq1) {
                        s->f[1][i] ^= s->f[1][j];
                    } else {
                        s->f[2][i] ^= s->f[2][j];
                    }
                    f2_remove_term(s, j);
                    drops++;
                    changed = true;
                    break;
                }
            }
        }
    }
    return drops;
}

static uint64_t f2_term_hash(uint64_t u, uint64_t v, uint64_t w) {
    uint64_t x = u ^ (v << 21U) ^ (w << 42U);
    return (x ^ (x >> 30U)) * UINT64_C(0xBF58476D1CE4E5B9);
}

static uint64_t f2_state_acc(const f2_scheme_t *s) {
    uint64_t acc = UINT64_C(0x243F6A8885A308D3) ^
                   ((uint64_t)s->rank * UINT64_C(0x9E3779B97F4A7C15));
    for (uint32_t t = 0U; t < s->rank; ++t) {
        acc += f2_term_hash(s->f[0][t], s->f[1][t], s->f[2][t]);
    }
    return acc;
}

static uint32_t f2_apply_flip(f2_scheme_t *s, flip_move_t mv) {
    uint32_t m0 = (uint32_t)mv.mode;
    uint32_t m1 = (m0 + 1U) % 3U;
    uint32_t m2 = (m0 + 2U) % 3U;
    uint32_t a = mv.idx_a;
    uint32_t b = mv.idx_b;
    if (mv.dir == 0U) {
        s->f[m1][a] ^= s->f[m1][b];
        s->f[m2][b] ^= s->f[m2][a];
    } else {
        s->f[m1][b] ^= s->f[m1][a];
        s->f[m2][a] ^= s->f[m2][b];
    }
    if (s->f[0][a] == 0U || s->f[1][a] == 0U || s->f[2][a] == 0U ||
        s->f[0][b] == 0U || s->f[1][b] == 0U || s->f[2][b] == 0U) {
        return f2_reduce_all(s);
    }
    uint64_t ua = s->f[0][a], va = s->f[1][a], wa = s->f[2][a];
    uint64_t ub = s->f[0][b], vb = s->f[1][b], wb = s->f[2][b];
    for (uint32_t k = 0U; k < s->rank; ++k) {
        if (k != a) {
            uint32_t eq = (uint32_t)(s->f[0][k] == ua) +
                          (uint32_t)(s->f[1][k] == va) +
                          (uint32_t)(s->f[2][k] == wa);
            if (eq >= 2U) {
                return f2_reduce_all(s);
            }
        }
        if (k != b) {
            uint32_t eq = (uint32_t)(s->f[0][k] == ub) +
                          (uint32_t)(s->f[1][k] == vb) +
                          (uint32_t)(s->f[2][k] == wb);
            if (eq >= 2U) {
                return f2_reduce_all(s);
            }
        }
    }
    return 0U;
}

static bool f2_apply_plus(f2_scheme_t *s, uint32_t a, uint32_t b, uint32_t mode_perm) {
    if (s->rank >= MF_MAX_RANK || a >= s->rank || b >= s->rank || a == b) {
        return false;
    }
    uint32_t m0 = mode_perm % 3U;
    uint32_t m1 = (m0 + 1U) % 3U;
    uint32_t m2 = (m0 + 2U) % 3U;
    uint64_t u1 = s->f[m0][a];
    uint64_t v1 = s->f[m1][a];
    uint64_t w1 = s->f[m2][a];
    uint64_t u2 = s->f[m0][b];
    uint64_t v2 = s->f[m1][b];
    uint64_t w2 = s->f[m2][b];
    if ((w1 ^ w2) == 0U || (u1 ^ u2) == 0U || (v1 ^ v2) == 0U) {
        return false;
    }
    uint32_t c = s->rank;
    s->f[m0][a] = u1;
    s->f[m1][a] = v1;
    s->f[m2][a] = w1 ^ w2;

    s->f[m0][b] = u1 ^ u2;
    s->f[m1][b] = v2;
    s->f[m2][b] = w2;

    s->f[m0][c] = u1;
    s->f[m1][c] = v1 ^ v2;
    s->f[m2][c] = w2;
    s->rank = c + 1U;
    return true;
}

static bool f2_apply_targeted_plus(f2_scheme_t *s, const uint8_t match_cnt[3][MF_MAX_RANK],
                                   uint64_t *rng) {
    if (s->rank < 2U || s->rank >= MF_MAX_RANK) {
        return false;
    }
    uint32_t best_a = 0U;
    uint32_t best_b = 1U;
    uint32_t best_m = 0U;
    uint32_t best_sc = 0U;
    bool found = false;

    for (uint32_t tr = 0U; tr < 64U; ++tr) {
        uint32_t a = (uint32_t)(rng_next(rng) % s->rank);
        uint32_t b = (uint32_t)(rng_next(rng) % s->rank);
        if (a == b) {
            continue;
        }
        uint32_t m0 = (uint32_t)(rng_next(rng) % 3U);
        uint32_t m1 = (m0 + 1U) % 3U;
        uint32_t m2 = (m0 + 2U) % 3U;
        uint64_t du = s->f[m0][a] ^ s->f[m0][b];
        uint64_t dv = s->f[m1][a] ^ s->f[m1][b];
        uint64_t dw = s->f[m2][a] ^ s->f[m2][b];
        if (du == 0U || dv == 0U || dw == 0U) {
            continue;
        }
        uint32_t deg_a = (uint32_t)match_cnt[0][a] + (uint32_t)match_cnt[1][a] +
                         (uint32_t)match_cnt[2][a];
        uint32_t deg_b = (uint32_t)match_cnt[0][b] + (uint32_t)match_cnt[1][b] +
                         (uint32_t)match_cnt[2][b];
        uint32_t sc = 1U;
        if (deg_a == 0U) sc += 50U;
        if (deg_b == 0U) sc += 50U;
        for (uint32_t k = 0U; k < s->rank; ++k) {
            if (s->f[m0][k] == du) sc += 25U;
            if (s->f[m1][k] == dv) sc += 25U;
            if (s->f[m2][k] == dw) sc += 25U;
            if (s->f[m0][k] == s->f[m0][a]) sc += 4U;
            if (s->f[m2][k] == s->f[m2][b]) sc += 4U;
        }
        uint32_t min_p = popcnt64(du);
        if (popcnt64(dv) < min_p) min_p = popcnt64(dv);
        if (popcnt64(dw) < min_p) min_p = popcnt64(dw);
        if (min_p <= 2U) sc += 15U;
        if (!found || sc > best_sc) {
            found = true;
            best_sc = sc;
            best_a = a;
            best_b = b;
            best_m = m0;
        }
    }
    if (!found) {
        return false;
    }
    return f2_apply_plus(s, best_a, best_b, best_m);
}

/* -------------------------------------------------------------------------- */
/* Guided Potential, 2-Step Lookahead & CEGAR Dead-Branch Pruning             */
/* -------------------------------------------------------------------------- */

static uint32_t f2_collision_potential(const f2_scheme_t *s) {
    uint32_t pot = 0U;
    for (uint32_t m = 0U; m < 3U; ++m) {
        for (uint32_t i = 0U; i < s->rank; ++i) {
            uint64_t fi = s->f[m][i];
            for (uint32_t j = i + 1U; j < s->rank; ++j) {
                if (fi == s->f[m][j]) {
                    pot += 4U;
                } else if (popcnt64(fi ^ s->f[m][j]) == 1U) {
                    pot += 1U;
                }
            }
        }
    }
    return pot;
}

static uint32_t enumerate_flips(const f2_scheme_t *s, flip_move_t *out, uint32_t cap,
                                uint8_t match_cnt[3][MF_MAX_RANK]) {
    uint32_t cnt = 0U;
    memset(match_cnt, 0, 3U * MF_MAX_RANK);
    for (uint32_t m = 0U; m < 3U; ++m) {
        for (uint32_t i = 0U; i < s->rank; ++i) {
            uint64_t fi = s->f[m][i];
            for (uint32_t j = i + 1U; j < s->rank; ++j) {
                if (fi == s->f[m][j]) {
                    match_cnt[m][i]++;
                    match_cnt[m][j]++;
                    if (cnt + 2U <= cap) {
                        out[cnt++] = (flip_move_t){i, j, (uint8_t)m, 0U};
                        out[cnt++] = (flip_move_t){i, j, (uint8_t)m, 1U};
                    }
                }
            }
        }
    }
    return cnt;
}

static void ctx_init(search_ctx_t *ctx, uint64_t seed) {
    memset(ctx, 0, sizeof(*ctx));
    ctx->rng_state = seed ? seed : UINT64_C(0x123456789ABCDEF1);
    ctx->cur_gen = 1U;
}

static void ctx_reset_visited(search_ctx_t *ctx) {
    ctx->cur_gen++;
    if (ctx->cur_gen == 0U) {
        memset(ctx->visited_gen, 0, sizeof(ctx->visited_gen));
        ctx->cur_gen = 1U;
    }
}

static bool ctx_visited_has(const search_ctx_t *ctx, uint64_t h) {
    uint32_t slot = (uint32_t)(h & (MF_HASH_SIZE - 1U));
    return ctx->visited_gen[slot] == ctx->cur_gen && ctx->visited[slot] == h;
}

static void ctx_visited_add(search_ctx_t *ctx, uint64_t h) {
    uint32_t slot = (uint32_t)(h & (MF_HASH_SIZE - 1U));
    ctx->visited_gen[slot] = ctx->cur_gen;
    ctx->visited[slot] = h;
}

static void cegar_record_outcome(search_ctx_t *ctx, bool is_good) {
    for (uint32_t i = 0U; i < ctx->window_len; ++i) {
        uint8_t f = (uint8_t)(ctx->window_feats[i] & 0xFFU);
        if (is_good) {
            ctx->feat_good[f]++;
        } else {
            ctx->feat_viol[f]++;
        }
    }
    /* Recompute CEGAR dead-branch pruning mask over 8 dead-branch predicates */
    uint64_t best_mask = 0U;
    uint64_t best_num = 0U;
    uint64_t best_den = 1U;
    for (uint32_t bit = 0U; bit < 8U; ++bit) {
        uint32_t vb = 0U;
        uint32_t gk = 0U;
        uint32_t gtot = 0U;
        for (uint32_t f = 0U; f < 256U; ++f) {
            gtot += ctx->feat_good[f];
            if ((f >> bit) & 1U) {
                vb += ctx->feat_viol[f];
            } else {
                gk += ctx->feat_good[f];
            }
        }
        /* Require strong retention of good paths (>= 70%) before pruning a predicate bit */
        if (vb >= 16U && gtot >= 8U && gk * 10U >= gtot * 7U) {
            uint64_t num = (uint64_t)vb * (uint64_t)gk;
            uint64_t den = (uint64_t)(gtot + 1U);
            if (num * best_den > best_num * den) {
                best_num = num;
                best_den = den;
                best_mask = (UINT64_C(1) << bit);
            }
        }
    }
    ctx->cegar_prune_mask = best_mask;
}

typedef struct {
    uint64_t vec_bloom[3][4];
    uint64_t pair_bloom[3][4];
} step_bloom_t;

static uint32_t bloom_hash1(uint64_t x) {
    return (uint32_t)(((x * UINT64_C(0x9E3779B97F4A7C15)) >> 56U) & 255U);
}

static uint32_t bloom_hash2(uint64_t a, uint64_t b) {
    uint64_t h = (a * UINT64_C(0x9E3779B97F4A7C15)) ^ (b * UINT64_C(0xBF58476D1CE4E5B9));
    return (uint32_t)((h >> 56U) & 255U);
}

static void build_step_bloom(const f2_scheme_t *s, step_bloom_t *bl) {
    memset(bl, 0, sizeof(*bl));
    for (uint32_t t = 0U; t < s->rank; ++t) {
        uint64_t u = s->f[0][t];
        uint64_t v = s->f[1][t];
        uint64_t w = s->f[2][t];
        uint32_t hu = bloom_hash1(u);
        uint32_t hv = bloom_hash1(v);
        uint32_t hw = bloom_hash1(w);
        bl->vec_bloom[0][hu >> 6U] |= UINT64_C(1) << (hu & 63U);
        bl->vec_bloom[1][hv >> 6U] |= UINT64_C(1) << (hv & 63U);
        bl->vec_bloom[2][hw >> 6U] |= UINT64_C(1) << (hw & 63U);

        uint32_t p0 = bloom_hash2(v, w);
        uint32_t p1 = bloom_hash2(u, w);
        uint32_t p2 = bloom_hash2(u, v);
        bl->pair_bloom[0][p0 >> 6U] |= UINT64_C(1) << (p0 & 63U);
        bl->pair_bloom[1][p1 >> 6U] |= UINT64_C(1) << (p1 & 63U);
        bl->pair_bloom[2][p2 >> 6U] |= UINT64_C(1) << (p2 & 63U);
    }
}

static bool bloom_has_vec(const step_bloom_t *bl, uint32_t m, uint64_t val) {
    uint32_t h = bloom_hash1(val);
    return ((bl->vec_bloom[m][h >> 6U] >> (h & 63U)) & 1U) != 0U;
}

static bool bloom_has_pair(const step_bloom_t *bl, uint32_t missing_m, uint64_t a, uint64_t b) {
    uint32_t h = bloom_hash2(a, b);
    return ((bl->pair_bloom[missing_m][h >> 6U] >> (h & 63U)) & 1U) != 0U;
}

static bool is_immediate_reduce_move(const f2_scheme_t *s, const step_bloom_t *bl,
                                     flip_move_t mv) {
    uint32_t m0 = (uint32_t)mv.mode;
    uint32_t m1 = (m0 + 1U) % 3U;
    uint32_t m2 = (m0 + 2U) % 3U;
    uint32_t a = mv.idx_a;
    uint32_t b = mv.idx_b;
    uint32_t mod_x_idx = (mv.dir == 0U) ? a : b;
    uint32_t mod_y_idx = (mv.dir == 0U) ? b : a;
    uint64_t new_x = s->f[m1][a] ^ s->f[m1][b];
    uint64_t new_y = s->f[m2][a] ^ s->f[m2][b];
    if (new_x == 0U || new_y == 0U) {
        return true;
    }
    uint64_t common = s->f[m0][a];
    uint64_t keep_y = s->f[m2][mod_x_idx];
    uint64_t keep_x = s->f[m1][mod_y_idx];

    /* Order of arguments in bloom_has_pair(missing_m): (low_mode, high_mode) */
    bool hit_x = false;
    if (m2 == 2U) {
        /* m0=0, m1=1, m2=2 */
        hit_x = bloom_has_pair(bl, 2U, common, new_x) || bloom_has_pair(bl, 0U, new_x, keep_y);
    } else if (m2 == 0U) {
        /* m0=1, m1=2, m2=0 */
        hit_x = bloom_has_pair(bl, 0U, common, new_x) || bloom_has_pair(bl, 1U, keep_y, new_x);
    } else {
        /* m0=2, m1=0, m2=1 */
        hit_x = bloom_has_pair(bl, 1U, new_x, common) || bloom_has_pair(bl, 2U, new_x, keep_y);
    }
    if (hit_x) {
        for (uint32_t k = 0U; k < s->rank; ++k) {
            if (k != mod_x_idx && s->f[m1][k] == new_x &&
                (s->f[m0][k] == common || s->f[m2][k] == keep_y)) {
                return true;
            }
        }
    }

    bool hit_y = false;
    if (m2 == 2U) {
        hit_y = bloom_has_pair(bl, 1U, common, new_y) || bloom_has_pair(bl, 0U, keep_x, new_y);
    } else if (m2 == 0U) {
        hit_y = bloom_has_pair(bl, 2U, new_y, common) || bloom_has_pair(bl, 1U, new_y, keep_x);
    } else {
        hit_y = bloom_has_pair(bl, 0U, keep_x, new_y) || bloom_has_pair(bl, 2U, keep_x, new_y);
    }
    if (hit_y) {
        for (uint32_t k = 0U; k < s->rank; ++k) {
            if (k != mod_y_idx && s->f[m2][k] == new_y &&
                (s->f[m0][k] == common || s->f[m1][k] == keep_x)) {
                return true;
            }
        }
    }
    return false;
}

static uint32_t evaluate_flip_score(const f2_scheme_t *s, uint64_t cur_acc,
                                    const step_bloom_t *bl,
                                    const uint8_t match_cnt[3][MF_MAX_RANK],
                                    uint64_t recent_terms,
                                    flip_move_t mv, const search_ctx_t *ctx,
                                    uint64_t *out_feat, bool *out_pruned) {
    uint32_t m0 = (uint32_t)mv.mode;
    uint32_t m1 = (m0 + 1U) % 3U;
    uint32_t m2 = (m0 + 2U) % 3U;
    uint32_t a = mv.idx_a;
    uint32_t b = mv.idx_b;
    uint32_t mod_x_idx = (mv.dir == 0U) ? a : b;
    uint32_t mod_y_idx = (mv.dir == 0U) ? b : a;

    uint64_t old_x = s->f[m1][mod_x_idx];
    uint64_t old_y = s->f[m2][mod_y_idx];
    uint64_t new_x = s->f[m1][a] ^ s->f[m1][b];
    uint64_t new_y = s->f[m2][a] ^ s->f[m2][b];

    uint32_t new_matches = 0U;
    uint32_t lost_matches = (uint32_t)match_cnt[m1][mod_x_idx] +
                            (uint32_t)match_cnt[m2][mod_y_idx];
    uint32_t near_col = 0U;

    if (bloom_has_vec(bl, m1, new_x)) {
        for (uint32_t k = 0U; k < s->rank; ++k) {
            if (k != mod_x_idx && s->f[m1][k] == new_x) {
                new_matches++;
            }
        }
    }
    if (bloom_has_vec(bl, m2, new_y)) {
        for (uint32_t k = 0U; k < s->rank; ++k) {
            if (k != mod_y_idx && s->f[m2][k] == new_y) {
                new_matches++;
            }
        }
    }

    uint32_t deg_x = (uint32_t)match_cnt[m0][mod_x_idx] +
                     (uint32_t)match_cnt[m2][mod_x_idx] + new_matches;
    uint32_t deg_y = (uint32_t)match_cnt[m0][mod_y_idx] +
                     (uint32_t)match_cnt[m1][mod_y_idx] + new_matches;

    uint32_t px = popcnt64(new_x);
    uint32_t py = popcnt64(new_y);
    uint32_t pop_before = popcnt64(old_x) + popcnt64(old_y);
    uint32_t pop_after = px + py;

    uint64_t h_old_a = f2_term_hash(s->f[0][a], s->f[1][a], s->f[2][a]);
    uint64_t h_old_b = f2_term_hash(s->f[0][b], s->f[1][b], s->f[2][b]);
    uint64_t na[3] = {s->f[0][a], s->f[1][a], s->f[2][a]};
    uint64_t nb[3] = {s->f[0][b], s->f[1][b], s->f[2][b]};
    if (mv.dir == 0U) {
        na[m1] = new_x;
        nb[m2] = new_y;
    } else {
        nb[m1] = new_x;
        na[m2] = new_y;
    }
    uint64_t h_new_a = f2_term_hash(na[0], na[1], na[2]);
    uint64_t h_new_b = f2_term_hash(nb[0], nb[1], nb[2]);
    uint64_t post_hash = splitmix64(cur_acc - h_old_a - h_old_b + h_new_a + h_new_b);
    bool is_vis = ctx_visited_has(ctx, post_hash);

    uint64_t feat = 0U;
    if (deg_x == 0U || deg_y == 0U) feat |= UINT64_C(1) << 0U;
    if (is_vis) feat |= UINT64_C(1) << 1U;
    if (px >= 9U || py >= 9U) feat |= UINT64_C(1) << 2U;
    if (px >= 6U && py >= 6U && new_matches == 0U) feat |= UINT64_C(1) << 3U;
    if (new_matches == 0U && lost_matches >= 4U) feat |= UINT64_C(1) << 4U;
    if (pop_after > pop_before + 4U && new_matches == 0U) feat |= UINT64_C(1) << 5U;
    if (deg_x <= 1U && deg_y <= 1U && new_matches == 0U) feat |= UINT64_C(1) << 6U;
    if (lost_matches >= 5U && near_col == 0U) feat |= UINT64_C(1) << 7U;

    *out_feat = feat;
    *out_pruned = is_vis || (((ctx->cegar_prune_mask & feat) & UINT64_C(0x05)) != 0U);

    uint32_t score = 500U;
    score += new_matches * 60U;
    (void)recent_terms;
    if (deg_x == 0U || deg_y == 0U) {
        score = (score > 220U) ? (score - 220U) : 1U;
    }
    if (px > 7U) {
        uint32_t p = (px - 7U) * 15U;
        score = (score > p) ? (score - p) : 1U;
    }
    if (py > 7U) {
        uint32_t p = (py - 7U) * 15U;
        score = (score > p) ? (score - p) : 1U;
    }
    if (is_vis) {
        score = 1U;
    }
    return score;
}

static void flip_graph_search(const f2_scheme_t *start, uint64_t seed, uint64_t flip_budget,
                              uint32_t target_rank, bool guided, bool allow_plus, bool trace,
                              f2_scheme_t *best_out, search_stats_t *stats_out,
                              f2_scheme_t *pool_out, uint32_t *pool_cnt_out) {
    uint64_t t0 = now_ns();
    search_ctx_t ctx;
    ctx_init(&ctx, seed);

    f2_scheme_t best = *start;
    f2_reduce_all(&best);
    uint64_t flips_to_best = 0U;
    uint64_t flips_used = 0U;
    uint64_t cands_eval = 0U;
    uint64_t cands_pruned = 0U;
    uint64_t reduces = 0U;
    uint64_t plus_moves = 0U;

    f2_scheme_t pool[MF_POOL_SIZE];
    uint32_t pool_pot[MF_POOL_SIZE];
    uint64_t pool_hash[MF_POOL_SIZE];
    uint32_t pool_cnt = 1U;
    pool[0] = best;
    pool_pot[0] = f2_collision_potential(&best);
    pool_hash[0] = splitmix64(f2_state_acc(&best));

    f2_scheme_t walkers[MF_WALKERS];
    uint64_t w_acc[MF_WALKERS];
    uint32_t w_stag[MF_WALKERS];
    uint32_t w_cool[MF_WALKERS];
    uint64_t w_rec[MF_WALKERS];
    uint64_t w_prev[MF_WALKERS];
    for (uint32_t w = 0U; w < MF_WALKERS; ++w) {
        walkers[w] = best;
        w_acc[w] = f2_state_acc(&best);
        w_stag[w] = 0U;
        w_cool[w] = 0U;
        w_rec[w] = 0U;
        w_prev[w] = 0U;
    }

    uint32_t w_idx = 0U;
    f2_scheme_t cur = walkers[0];
    uint64_t cur_acc = w_acc[0];
    ctx_visited_add(&ctx, splitmix64(cur_acc));
    uint32_t stagnant = 0U;
    uint32_t plus_cooldown = 0U;
    uint64_t recent_terms = 0U;
    uint64_t prev_terms = 0U;
    uint32_t plateau_lim = (start->na >= 12U) ? 8000U : 200U;
    uint32_t burst_rem = 500U;

    flip_move_t moves[4096];
    uint8_t match_cnt[3][MF_MAX_RANK];

    while (flips_used < flip_budget && best.rank > target_rank) {
        if (burst_rem == 0U) {
            walkers[w_idx] = cur;
            w_acc[w_idx] = cur_acc;
            w_stag[w_idx] = stagnant;
            w_cool[w_idx] = plus_cooldown;
            w_rec[w_idx] = recent_terms;
            w_prev[w_idx] = prev_terms;

            w_idx = (w_idx + 1U) % MF_WALKERS;
            cur = walkers[w_idx];
            cur_acc = w_acc[w_idx];
            stagnant = w_stag[w_idx];
            plus_cooldown = w_cool[w_idx];
            recent_terms = w_rec[w_idx];
            prev_terms = w_prev[w_idx];
            burst_rem = 500U;
        }
        burst_rem--;

        uint32_t nm = enumerate_flips(&cur, moves, 4096U, match_cnt);
        if (nm == 0U) {
            if (allow_plus && cur.rank >= 2U && cur.rank + 1U <= MF_MAX_RANK &&
                cur.rank <= best.rank + 15U) {
                uint32_t n_p = (start->na >= 16U && cur.rank == 49U) ? 14U : 2U;
                uint32_t did = 0U;
                if (n_p == 14U) {
                    /* Unfreeze Strassen^2 across all 7 blocks + 120 mixing flips */
                    for (uint32_t o = 0U; o < 14U && cur.rank + 1U <= MF_MAX_RANK; ++o) {
                        uint32_t a = (o * 7U + (uint32_t)(rng_next(&ctx.rng_state) % 7U)) % cur.rank;
                        uint32_t b = (((o + 1U) % 7U) * 7U +
                                      (uint32_t)(rng_next(&ctx.rng_state) % 7U)) %
                                     cur.rank;
                        if (a == b) {
                            b = (a + 1U) % cur.rank;
                        }
                        if (f2_apply_plus(&cur, a, b, (uint32_t)rng_next(&ctx.rng_state))) {
                            plus_moves++;
                            did++;
                        }
                    }
                    for (uint32_t mx = 0U; mx < 120U; ++mx) {
                        uint32_t mnm = enumerate_flips(&cur, moves, 4096U, match_cnt);
                        if (mnm == 0U) break;
                        flip_move_t mmv = moves[rng_next(&ctx.rng_state) % mnm];
                        f2_scheme_t tmp = cur;
                        if (f2_apply_flip(&tmp, mmv) == 0U) {
                            cur = tmp;
                            flips_used++;
                        }
                    }
                    plus_cooldown = 150U;
                } else {
                    for (uint32_t pi = 0U; pi < n_p && cur.rank + 1U <= MF_MAX_RANK; ++pi) {
                        enumerate_flips(&cur, moves, 4096U, match_cnt);
                        if (guided ? f2_apply_targeted_plus(&cur, match_cnt, &ctx.rng_state)
                                   : f2_apply_plus(&cur,
                                                   (uint32_t)(rng_next(&ctx.rng_state) % cur.rank),
                                                   (uint32_t)(rng_next(&ctx.rng_state) % cur.rank),
                                                   (uint32_t)rng_next(&ctx.rng_state))) {
                            plus_moves++;
                            did++;
                        }
                    }
                    plus_cooldown = 30U;
                }
                if (did > 0U) {
                    stagnant = 0U;
                    cur_acc = f2_state_acc(&cur);
                    continue;
                }
            }
            uint32_t pidx = (uint32_t)(rng_next(&ctx.rng_state) % pool_cnt);
            cur = pool[pidx];
            cur_acc = f2_state_acc(&cur);
            ctx_reset_visited(&ctx);
            ctx_visited_add(&ctx, splitmix64(cur_acc));
            stagnant = 0U;
            plus_cooldown = 0U;
            continue;
        }

        flip_move_t chosen = moves[0];
        uint64_t chosen_feat = 0U;

        if (!guided) {
            cands_eval += 1U;
            chosen = moves[rng_next(&ctx.rng_state) % nm];
        } else {
            step_bloom_t bl;
            build_step_bloom(&cur, &bl);

            bool found_red = false;
            if (plus_cooldown == 0U || cur.rank <= best.rank) {
                for (uint32_t i = 0U; i < nm; ++i) {
                    cands_eval++;
                    if (is_immediate_reduce_move(&cur, &bl, moves[i])) {
                        chosen = moves[i];
                        chosen_feat = 0U;
                        found_red = true;
                        break;
                    }
                }
            }

            if (!found_red) {
                uint32_t lim_s = (cur.rank <= 30U) ? 48U : 24U;
                uint32_t cand_idx[48];
                uint64_t cand_feats[48];
                uint32_t cand_sc[48];
                uint32_t cand_cnt = 0U;
                uint32_t best_unpruned_sc = 0U;
                uint32_t best_any_idx = 0U;
                uint32_t best_any_sc = 0U;
                uint64_t best_any_feat = 0U;

                uint32_t sample_n = (nm <= lim_s) ? nm : lim_s;
                for (uint32_t s_i = 0U; s_i < sample_n; ++s_i) {
                    uint32_t idx = (nm <= lim_s) ? s_i : (uint32_t)(rng_next(&ctx.rng_state) % nm);
                    if (plus_cooldown > 0U && cur.rank > best.rank &&
                        is_immediate_reduce_move(&cur, &bl, moves[idx])) {
                        continue;
                    }
                    uint64_t feat = 0U;
                    bool pruned = false;
                    uint32_t sc = evaluate_flip_score(&cur, cur_acc, &bl, match_cnt,
                                                      recent_terms, moves[idx], &ctx,
                                                      &feat, &pruned);
                    cands_eval++;
                    if (sc > best_any_sc) {
                        best_any_sc = sc;
                        best_any_idx = idx;
                        best_any_feat = feat;
                    }
                    if (pruned) {
                        cands_pruned++;
                        continue;
                    }
                    if (sc > best_unpruned_sc) {
                        best_unpruned_sc = sc;
                    }
                    cand_idx[cand_cnt] = idx;
                    cand_feats[cand_cnt] = feat;
                    cand_sc[cand_cnt] = sc;
                    cand_cnt++;
                }
                if (cand_cnt > 0U) {
                    uint32_t good_idx[48];
                    uint64_t good_feats[48];
                    uint32_t good_cnt = 0U;
                    uint32_t thresh = (best_unpruned_sc * 2U) / 5U;
                    for (uint32_t c = 0U; c < cand_cnt; ++c) {
                        if (cand_sc[c] >= thresh) {
                            good_idx[good_cnt] = cand_idx[c];
                            good_feats[good_cnt] = cand_feats[c];
                            good_cnt++;
                        }
                    }
                    uint32_t pick = (uint32_t)(rng_next(&ctx.rng_state) % good_cnt);
                    chosen = moves[good_idx[pick]];
                    chosen_feat = good_feats[pick];
                } else {
                    uint32_t ridx = (uint32_t)(rng_next(&ctx.rng_state) % nm);
                    chosen = (rng_next(&ctx.rng_state) & 1U) ? moves[best_any_idx] : moves[ridx];
                    chosen_feat = best_any_feat;
                }
            }
            ctx.window_feats[ctx.window_pos] = chosen_feat;
            ctx.window_pos = (ctx.window_pos + 1U) & 127U;
            if (ctx.window_len < 128U) {
                ctx.window_len++;
            }
        }

        uint64_t h_old = f2_term_hash(cur.f[0][chosen.idx_a], cur.f[1][chosen.idx_a], cur.f[2][chosen.idx_a]) +
                         f2_term_hash(cur.f[0][chosen.idx_b], cur.f[1][chosen.idx_b], cur.f[2][chosen.idx_b]);
        uint32_t drops = f2_apply_flip(&cur, chosen);
        flips_used++;
        recent_terms = prev_terms | (UINT64_C(1) << chosen.idx_a) | (UINT64_C(1) << chosen.idx_b);
        prev_terms = (UINT64_C(1) << chosen.idx_a) | (UINT64_C(1) << chosen.idx_b);
        if (plus_cooldown > 0U) {
            plus_cooldown--;
        }
        if (drops > 0U) {
            cur_acc = f2_state_acc(&cur);
        } else {
            uint64_t h_new = f2_term_hash(cur.f[0][chosen.idx_a], cur.f[1][chosen.idx_a], cur.f[2][chosen.idx_a]) +
                             f2_term_hash(cur.f[0][chosen.idx_b], cur.f[1][chosen.idx_b], cur.f[2][chosen.idx_b]);
            cur_acc = cur_acc - h_old + h_new;
        }
        ctx_visited_add(&ctx, splitmix64(cur_acc));
        if (trace && (flips_used % 25000U == 0U || cur.rank < best.rank)) {
            printf("  [TRACE] flips=%" PRIu64 " cur_rank=%u best_rank=%u nm=%u plus=%" PRIu64 " drops=%" PRIu64 "\n",
                   flips_used, cur.rank, best.rank, nm, plus_moves, reduces);
        }

        if (drops > 0U) {
            reduces += drops;
            stagnant = 0U;
            if (guided) {
                cegar_record_outcome(&ctx, true);
            }
            if (cur.rank < best.rank) {
                best = cur;
                flips_to_best = flips_used;
                pool[0] = best;
                pool_pot[0] = f2_collision_potential(&best);
                pool_hash[0] = splitmix64(cur_acc);
                pool_cnt = 1U;
                for (uint32_t w = 0U; w < MF_WALKERS; ++w) {
                    if (w != w_idx && walkers[w].rank > best.rank + 1U) {
                        walkers[w] = best;
                        w_acc[w] = cur_acc;
                        w_stag[w] = 0U;
                        w_cool[w] = 0U;
                    }
                }
            } else if (cur.rank == best.rank) {
                uint64_t ch = splitmix64(cur_acc);
                bool dup = false;
                for (uint32_t p = 0U; p < pool_cnt; ++p) {
                    if (pool_hash[p] == ch) {
                        dup = true;
                        break;
                    }
                }
                if (!dup) {
                    uint32_t pot = f2_collision_potential(&cur);
                    if (pool_cnt < MF_POOL_SIZE) {
                        pool[pool_cnt] = cur;
                        pool_pot[pool_cnt] = pot;
                        pool_hash[pool_cnt] = ch;
                        pool_cnt++;
                    } else {
                        uint32_t worst = 1U;
                        for (uint32_t p = 2U; p < pool_cnt; ++p) {
                            if (pool_pot[p] < pool_pot[worst]) {
                                worst = p;
                            }
                        }
                        if (pot > pool_pot[worst]) {
                            pool[worst] = cur;
                            pool_pot[worst] = pot;
                            pool_hash[worst] = ch;
                        }
                    }
                }
            }
        } else {
            stagnant++;
            if (guided && cur.rank == best.rank && (flips_used & 63U) == 0U) {
                uint64_t ch = splitmix64(cur_acc);
                bool dup = false;
                for (uint32_t p = 0U; p < pool_cnt; ++p) {
                    if (pool_hash[p] == ch) {
                        dup = true;
                        break;
                    }
                }
                if (!dup) {
                    uint32_t pot = f2_collision_potential(&cur);
                    if (pool_cnt < MF_POOL_SIZE) {
                        pool[pool_cnt] = cur;
                        pool_pot[pool_cnt] = pot;
                        pool_hash[pool_cnt] = ch;
                        pool_cnt++;
                    }
                }
            }
            if (stagnant >= plateau_lim) {
                if (guided) {
                    cegar_record_outcome(&ctx, false);
                }
                if (allow_plus && cur.rank + 2U <= MF_MAX_RANK && cur.rank <= best.rank + 4U &&
                    (rng_next(&ctx.rng_state) & 3U) != 0U) {
                    uint32_t did_p = 0U;
                    uint32_t n_p = (start->na >= 12U) ? 2U : 1U;
                    for (uint32_t pi = 0U; pi < n_p; ++pi) {
                        if (guided ? f2_apply_targeted_plus(&cur, match_cnt, &ctx.rng_state)
                                   : f2_apply_plus(&cur,
                                                   (uint32_t)(rng_next(&ctx.rng_state) % cur.rank),
                                                   (uint32_t)(rng_next(&ctx.rng_state) % cur.rank),
                                                   (uint32_t)rng_next(&ctx.rng_state))) {
                            plus_moves++;
                            did_p++;
                        }
                    }
                    if (did_p > 0U) {
                        stagnant = 0U;
                        plus_cooldown = 40U;
                        cur_acc = f2_state_acc(&cur);
                        continue;
                    }
                }
                uint32_t pidx = (uint32_t)(rng_next(&ctx.rng_state) % pool_cnt);
                cur = pool[pidx];
                cur_acc = f2_state_acc(&cur);
                ctx_reset_visited(&ctx);
                ctx_visited_add(&ctx, splitmix64(cur_acc));
                stagnant = 0U;
            }
        }
    }

    *best_out = best;
    if (pool_out && pool_cnt_out) {
        for (uint32_t p = 0U; p < pool_cnt; ++p) {
            pool_out[p] = pool[p];
        }
        *pool_cnt_out = pool_cnt;
    }
    if (stats_out) {
        stats_out->best_rank = best.rank;
        stats_out->start_rank = start->rank;
        stats_out->flips_used = flips_used;
        stats_out->flips_to_best = flips_to_best;
        stats_out->cands_evaluated = cands_eval;
        stats_out->cands_pruned = cands_pruned;
        stats_out->reduces = reduces;
        stats_out->plus_moves = plus_moves;
        stats_out->elapsed_ms = (double)(now_ns() - t0) / 1e6;
        stats_out->exact_ok = f2_verify_exact(&best);
    }
}

/* -------------------------------------------------------------------------- */
/* Adelic Hensel Lifting (F_2 -> Z/2^k Z -> Z) & Multi-Prime Verification     */
/* -------------------------------------------------------------------------- */

typedef struct {
    uint32_t n_eq;
    uint32_t n_var;
    uint32_t var_words;
    uint32_t eq_words;
    uint32_t col_map_mode[MF_MAX_VARS];
    uint32_t col_map_term[MF_MAX_VARS];
    uint32_t col_map_idx[MF_MAX_VARS];
    uint32_t n_nz_vars;
    uint64_t rref_rows[MF_MAX_EQS][MF_VAR_WORDS];
    uint64_t rref_rhs[MF_MAX_EQS][MF_EQ_WORDS];
    int32_t piv_col[MF_MAX_EQS];
    uint32_t rank_j;
    uint32_t null_dim;
    uint64_t null_vecs[MF_MAX_VARS][MF_VAR_WORDS];
} f2_jacobian_t;

static void jac_set_bit(uint64_t *words, uint32_t bit) {
    words[bit >> 6U] |= (UINT64_C(1) << (bit & 63U));
}

static uint32_t jac_get_bit(const uint64_t *words, uint32_t bit) {
    return (uint32_t)((words[bit >> 6U] >> (bit & 63U)) & 1U);
}

static void jac_xor_row(uint64_t *dst, const uint64_t *src, uint32_t n_words) {
    for (uint32_t w = 0U; w < n_words; ++w) {
        dst[w] ^= src[w];
    }
}

static bool build_and_factor_jacobian(const f2_scheme_t *s, f2_jacobian_t *jac, bool nz_only) {
    uint32_t n_eq = s->na * s->nb * s->nc;
    if (n_eq > MF_MAX_EQS) {
        return false;
    }
    memset(jac, 0, sizeof(*jac));
    jac->n_eq = n_eq;
    jac->eq_words = (n_eq + 63U) / 64U;

    uint32_t dims[3] = {s->na, s->nb, s->nc};
    uint32_t nv = 0U;
    /* Group 1: variables where base F_2 entry is 1 */
    for (uint32_t m = 0U; m < 3U; ++m) {
        for (uint32_t t = 0U; t < s->rank; ++t) {
            for (uint32_t idx = 0U; idx < dims[m]; ++idx) {
                if ((s->f[m][t] >> idx) & 1U) {
                    jac->col_map_mode[nv] = m;
                    jac->col_map_term[nv] = t;
                    jac->col_map_idx[nv] = idx;
                    nv++;
                }
            }
        }
    }
    jac->n_nz_vars = nv;
    if (!nz_only) {
        /* Group 2: variables where base F_2 entry is 0 */
        for (uint32_t m = 0U; m < 3U; ++m) {
            for (uint32_t t = 0U; t < s->rank; ++t) {
                for (uint32_t idx = 0U; idx < dims[m]; ++idx) {
                    if (((s->f[m][t] >> idx) & 1U) == 0U) {
                        jac->col_map_mode[nv] = m;
                        jac->col_map_term[nv] = t;
                        jac->col_map_idx[nv] = idx;
                        nv++;
                    }
                }
            }
        }
    }
    if (nv > MF_MAX_VARS) {
        return false;
    }
    jac->n_var = nv;
    jac->var_words = (nv + 63U) / 64U;

    /* Populate Jacobian rows */
    for (uint32_t a = 0U; a < s->na; ++a) {
        for (uint32_t b = 0U; b < s->nb; ++b) {
            for (uint32_t c = 0U; c < s->nc; ++c) {
                uint32_t eq = (a * s->nb + b) * s->nc + c;
                jac_set_bit(jac->rref_rhs[eq], eq);
            }
        }
    }

    for (uint32_t col = 0U; col < nv; ++col) {
        uint32_t m = jac->col_map_mode[col];
        uint32_t t = jac->col_map_term[col];
        uint32_t idx = jac->col_map_idx[col];
        if (m == 0U) {
            uint32_t a = idx;
            for (uint32_t b = 0U; b < s->nb; ++b) {
                if (((s->f[1][t] >> b) & 1U) == 0U) continue;
                for (uint32_t c = 0U; c < s->nc; ++c) {
                    if (((s->f[2][t] >> c) & 1U) == 0U) continue;
                    uint32_t eq = (a * s->nb + b) * s->nc + c;
                    jac_set_bit(jac->rref_rows[eq], col);
                }
            }
        } else if (m == 1U) {
            uint32_t b = idx;
            for (uint32_t a = 0U; a < s->na; ++a) {
                if (((s->f[0][t] >> a) & 1U) == 0U) continue;
                for (uint32_t c = 0U; c < s->nc; ++c) {
                    if (((s->f[2][t] >> c) & 1U) == 0U) continue;
                    uint32_t eq = (a * s->nb + b) * s->nc + c;
                    jac_set_bit(jac->rref_rows[eq], col);
                }
            }
        } else {
            uint32_t c = idx;
            for (uint32_t a = 0U; a < s->na; ++a) {
                if (((s->f[0][t] >> a) & 1U) == 0U) continue;
                for (uint32_t b = 0U; b < s->nb; ++b) {
                    if (((s->f[1][t] >> b) & 1U) == 0U) continue;
                    uint32_t eq = (a * s->nb + b) * s->nc + c;
                    jac_set_bit(jac->rref_rows[eq], col);
                }
            }
        }
    }

    /* Bit-packed RREF over F_2 */
    for (uint32_t r = 0U; r < n_eq; ++r) {
        jac->piv_col[r] = -1;
    }
    uint32_t r_piv = 0U;
    bool is_piv_col[MF_MAX_VARS];
    memset(is_piv_col, 0, sizeof(is_piv_col));
    uint32_t piv_row_for_col[MF_MAX_VARS];
    memset(piv_row_for_col, 0, sizeof(piv_row_for_col));

    for (uint32_t col = 0U; col < nv && r_piv < n_eq; ++col) {
        uint32_t found = n_eq;
        for (uint32_t r = r_piv; r < n_eq; ++r) {
            if (jac_get_bit(jac->rref_rows[r], col)) {
                found = r;
                break;
            }
        }
        if (found == n_eq) {
            continue;
        }
        if (found != r_piv) {
            uint64_t tmp_v[MF_VAR_WORDS];
            uint64_t tmp_e[MF_EQ_WORDS];
            memcpy(tmp_v, jac->rref_rows[r_piv], jac->var_words * sizeof(uint64_t));
            memcpy(jac->rref_rows[r_piv], jac->rref_rows[found], jac->var_words * sizeof(uint64_t));
            memcpy(jac->rref_rows[found], tmp_v, jac->var_words * sizeof(uint64_t));

            memcpy(tmp_e, jac->rref_rhs[r_piv], jac->eq_words * sizeof(uint64_t));
            memcpy(jac->rref_rhs[r_piv], jac->rref_rhs[found], jac->eq_words * sizeof(uint64_t));
            memcpy(jac->rref_rhs[found], tmp_e, jac->eq_words * sizeof(uint64_t));
        }
        for (uint32_t r = 0U; r < n_eq; ++r) {
            if (r != r_piv && jac_get_bit(jac->rref_rows[r], col)) {
                jac_xor_row(jac->rref_rows[r], jac->rref_rows[r_piv], jac->var_words);
                jac_xor_row(jac->rref_rhs[r], jac->rref_rhs[r_piv], jac->eq_words);
            }
        }
        jac->piv_col[r_piv] = (int32_t)col;
        is_piv_col[col] = true;
        piv_row_for_col[col] = r_piv;
        r_piv++;
    }
    jac->rank_j = r_piv;

    /* Extract nullspace basis */
    uint32_t nd = 0U;
    for (uint32_t col = 0U; col < nv; ++col) {
        if (!is_piv_col[col]) {
            jac_set_bit(jac->null_vecs[nd], col);
            for (uint32_t r = 0U; r < jac->rank_j; ++r) {
                if (jac_get_bit(jac->rref_rows[r], col)) {
                    uint32_t pc = (uint32_t)jac->piv_col[r];
                    jac_set_bit(jac->null_vecs[nd], pc);
                }
            }
            nd++;
        }
    }
    jac->null_dim = nd;
    return true;
}

static bool jac_solve(const f2_jacobian_t *jac, const uint64_t *rhs_eq_bits, uint64_t *sol_out) {
    memset(sol_out, 0, jac->var_words * sizeof(uint64_t));
    for (uint32_t r = jac->rank_j; r < jac->n_eq; ++r) {
        uint32_t parity = 0U;
        for (uint32_t w = 0U; w < jac->eq_words; ++w) {
            parity ^= popcnt64(jac->rref_rhs[r][w] & rhs_eq_bits[w]) & 1U;
        }
        if (parity != 0U) {
            return false;
        }
    }
    for (uint32_t r = 0U; r < jac->rank_j; ++r) {
        uint32_t parity = 0U;
        for (uint32_t w = 0U; w < jac->eq_words; ++w) {
            parity ^= popcnt64(jac->rref_rhs[r][w] & rhs_eq_bits[w]) & 1U;
        }
        if (parity != 0U) {
            jac_set_bit(sol_out, (uint32_t)jac->piv_col[r]);
        }
    }
    return true;
}

static int64_t balanced_mod_pow2(int64_t x, uint32_t k) {
    uint64_t mod = UINT64_C(1) << k;
    uint64_t mask = mod - 1U;
    uint64_t half = mod >> 1U;
    uint64_t ux = (uint64_t)x & mask;
    if (ux > half) {
        return (int64_t)(ux - mod);
    }
    return (int64_t)ux;
}

static void compute_z_stats(z_scheme_t *zs) {
    uint32_t dims[3] = {zs->na, zs->nb, zs->nc};
    int64_t max_a = 0;
    uint32_t nz = 0U;
    for (uint32_t m = 0U; m < 3U; ++m) {
        for (uint32_t t = 0U; t < zs->rank; ++t) {
            for (uint32_t idx = 0U; idx < dims[m]; ++idx) {
                int64_t v = zs->f[m][t][idx];
                if (v != 0) {
                    nz++;
                    int64_t av = (v < 0 && v > INT64_MIN) ? -v : v;
                    if (av > max_a) {
                        max_a = av;
                    }
                }
            }
        }
    }
    zs->max_abs = max_a;
    zs->nonzero_count = nz;
}

static bool z_verify_exact_and_adelic(const z_scheme_t *zs, int64_t *err_out) {
    if (!zs || zs->na > MF_MAX_DIM || zs->nb > MF_MAX_DIM || zs->nc > MF_MAX_DIM ||
        zs->rank > MF_MAX_RANK) {
        return false;
    }
    uint32_t dims[3] = {zs->na, zs->nb, zs->nc};
    for (uint32_t m = 0U; m < 3U; ++m) {
        for (uint32_t t = 0U; t < zs->rank; ++t) {
            for (uint32_t idx = 0U; idx < dims[m]; ++idx) {
                int64_t v = zs->f[m][t][idx];
                if (v < -MF_COEFF_BOUND || v > MF_COEFF_BOUND) {
                    return false;
                }
            }
        }
    }

    static const int64_t primes[4] = {2, 3, 5, 7};
    bool ok = true;
    int64_t max_err = 0;

    for (uint32_t a = 0U; a < zs->na; ++a) {
        for (uint32_t b = 0U; b < zs->nb; ++b) {
            for (uint32_t c = 0U; c < zs->nc; ++c) {
                int64_t acc = 0;
                for (uint32_t t = 0U; t < zs->rank; ++t) {
                    acc += zs->f[0][t][a] * zs->f[1][t][b] * zs->f[2][t][c];
                }
                int64_t exp = (int64_t)target_entry(zs->m, zs->n, zs->p, a, b, c);
                int64_t diff = exp - acc;
                if (diff != 0) {
                    ok = false;
                    int64_t ad = (diff < 0 && diff > INT64_MIN) ? -diff : diff;
                    if (ad > max_err) {
                        max_err = ad;
                    }
                }
                /* Multi-prime consistency check p in {2, 3, 5, 7} */
                for (uint32_t pi = 0U; pi < 4U; ++pi) {
                    int64_t p = primes[pi];
                    int64_t acc_p = 0;
                    for (uint32_t t = 0U; t < zs->rank; ++t) {
                        int64_t u_p = ((zs->f[0][t][a] % p) + p) % p;
                        int64_t v_p = ((zs->f[1][t][b] % p) + p) % p;
                        int64_t w_p = ((zs->f[2][t][c] % p) + p) % p;
                        acc_p = (acc_p + u_p * v_p * w_p) % p;
                    }
                    if (ok && acc_p != (exp % p)) {
                        ok = false;
                    }
                }
            }
        }
    }
    if (err_out) {
        *err_out = max_err;
    }
    return ok;
}

static void init_z_from_f2(const f2_scheme_t *s, z_scheme_t *zs) {
    memset(zs, 0, sizeof(*zs));
    zs->m = s->m;
    zs->n = s->n;
    zs->p = s->p;
    zs->na = s->na;
    zs->nb = s->nb;
    zs->nc = s->nc;
    zs->rank = s->rank;
    uint32_t dims[3] = {s->na, s->nb, s->nc};
    for (uint32_t m = 0U; m < 3U; ++m) {
        for (uint32_t t = 0U; t < s->rank; ++t) {
            for (uint32_t idx = 0U; idx < dims[m]; ++idx) {
                zs->f[m][t][idx] = (int64_t)((s->f[m][t] >> idx) & 1U);
            }
        }
    }
    compute_z_stats(zs);
}

static bool compute_delta_e_mod2(const z_scheme_t *zs, uint32_t k, uint64_t *rhs_eq_bits,
                                   bool *all_zero_z) {
    memset(rhs_eq_bits, 0, MF_EQ_WORDS * sizeof(uint64_t));
    uint64_t mod_mask = (UINT64_C(1) << k) - 1U;
    bool zero_z = true;

    for (uint32_t a = 0U; a < zs->na; ++a) {
        for (uint32_t b = 0U; b < zs->nb; ++b) {
            for (uint32_t c = 0U; c < zs->nc; ++c) {
                int64_t acc = 0;
                for (uint32_t t = 0U; t < zs->rank; ++t) {
                    int64_t u = zs->f[0][t][a];
                    int64_t v = zs->f[1][t][b];
                    int64_t w = zs->f[2][t][c];
                    if (u < -MF_COEFF_BOUND || u > MF_COEFF_BOUND ||
                        v < -MF_COEFF_BOUND || v > MF_COEFF_BOUND ||
                        w < -MF_COEFF_BOUND || w > MF_COEFF_BOUND) {
                        return false;
                    }
                    acc += u * v * w;
                }
                int64_t diff = (int64_t)target_entry(zs->m, zs->n, zs->p, a, b, c) - acc;
                if (diff != 0) {
                    zero_z = false;
                }
                if (((uint64_t)diff & mod_mask) != 0U) {
                    return false;
                }
                uint64_t bit = ((uint64_t)diff >> k) & 1U;
                if (bit != 0U) {
                    uint32_t eq = (a * zs->nb + b) * zs->nc + c;
                    jac_set_bit(rhs_eq_bits, eq);
                }
            }
        }
    }
    *all_zero_z = zero_z;
    return true;
}

static void apply_delta_sol(const f2_jacobian_t *jac, const uint64_t *sol, uint32_t k,
                            const z_scheme_t *in, z_scheme_t *out) {
    *out = *in;
    int64_t step = (int64_t)(UINT64_C(1) << k);
    for (uint32_t col = 0U; col < jac->n_var; ++col) {
        if (jac_get_bit(sol, col)) {
            uint32_t m = jac->col_map_mode[col];
            uint32_t t = jac->col_map_term[col];
            uint32_t idx = jac->col_map_idx[col];
            out->f[m][t][idx] = balanced_mod_pow2(out->f[m][t][idx] + step, k + 1U);
        }
    }
    compute_z_stats(out);
}

static void minimize_height_in_nullspace(const f2_jacobian_t *jac, uint32_t k, z_scheme_t *zs,
                                         uint64_t *sol) {
    uint32_t improved = 1U;
    uint32_t pass = 0U;
    while (improved && pass < 3U) {
        improved = 0U;
        pass++;
        for (uint32_t d = 0U; d < jac->null_dim; ++d) {
            uint64_t cand_sol[MF_VAR_WORDS];
            memcpy(cand_sol, sol, jac->var_words * sizeof(uint64_t));
            jac_xor_row(cand_sol, jac->null_vecs[d], jac->var_words);
            z_scheme_t cand;
            apply_delta_sol(jac, cand_sol, k, zs, &cand);
            if (cand.max_abs < zs->max_abs ||
                (cand.max_abs == zs->max_abs && cand.nonzero_count < zs->nonzero_count)) {
                memcpy(sol, cand_sol, jac->var_words * sizeof(uint64_t));
                *zs = cand;
                improved = 1U;
                break;
            }
        }
    }
}

static bool adelic_hensel_lift(const f2_scheme_t *s, uint64_t seed, z_scheme_t *best_z) {
    static f2_jacobian_t jac;
    uint64_t rng = seed ? seed : UINT64_C(0xA5A5A5A55A5A5A5A);

    z_scheme_t z0;
    init_z_from_f2(s, &z0);

    /* Phase 1: Test exact {-1, 0, +1} lift via nz-only Jacobian at k=1 */
    if (build_and_factor_jacobian(s, &jac, true)) {
        uint64_t rhs[MF_EQ_WORDS];
        bool zero_z = false;
        if (compute_delta_e_mod2(&z0, 1U, rhs, &zero_z)) {
            if (zero_z) {
                z0.lift_k = 0U;
                z0.valid = z_verify_exact_and_adelic(&z0, NULL);
                if (z0.valid) {
                    *best_z = z0;
                    return true;
                }
            }
            uint64_t sol[MF_VAR_WORDS];
            if (jac_solve(&jac, rhs, sol)) {
                /* Sample base + sparse/random nullspace combinations in J_nz */
                uint32_t trials = (jac.null_dim == 0U) ? 1U : 256U;
                for (uint32_t tr = 0U; tr < trials; ++tr) {
                    uint64_t cand_sol[MF_VAR_WORDS];
                    memcpy(cand_sol, sol, jac.var_words * sizeof(uint64_t));
                    if (tr > 0U && tr <= jac.null_dim) {
                        jac_xor_row(cand_sol, jac.null_vecs[tr - 1U], jac.var_words);
                    } else if (tr > jac.null_dim) {
                        for (uint32_t d = 0U; d < jac.null_dim; ++d) {
                            if (rng_next(&rng) & 1U) {
                                jac_xor_row(cand_sol, jac.null_vecs[d], jac.var_words);
                            }
                        }
                    }
                    z_scheme_t cand;
                    apply_delta_sol(&jac, cand_sol, 1U, &z0, &cand);
                    if (z_verify_exact_and_adelic(&cand, NULL)) {
                        cand.lift_k = 1U;
                        cand.valid = true;
                        *best_z = cand;
                        return true;
                    }
                }
            }
        }
    }

    /* Phase 2: Full Hensel Tower Z/2^k Z -> Z (k = 1..10) with branch retries */
    if (!build_and_factor_jacobian(s, &jac, false)) {
        return false;
    }

    /* First check solvability at k=1 (mod 4 obstruction gate) */
    uint64_t rhs1[MF_EQ_WORDS];
    bool zero1 = false;
    if (!compute_delta_e_mod2(&z0, 1U, rhs1, &zero1)) {
        return false;
    }
    if (zero1 && z_verify_exact_and_adelic(&z0, NULL)) {
        z0.lift_k = 0U;
        z0.valid = true;
        *best_z = z0;
        return true;
    }
    uint64_t sol1[MF_VAR_WORDS];
    if (!jac_solve(&jac, rhs1, sol1)) {
        return false;
    }

    bool found_any = false;
    for (uint32_t attempt = 0U; attempt < 48U; ++attempt) {
        z_scheme_t cur = z0;
        bool ok = true;
        for (uint32_t k = 1U; k <= 10U; ++k) {
            uint64_t rhs[MF_EQ_WORDS];
            bool zero_z = false;
            if (!compute_delta_e_mod2(&cur, k, rhs, &zero_z)) {
                ok = false;
                break;
            }
            if (zero_z) {
                if (z_verify_exact_and_adelic(&cur, NULL)) {
                    cur.lift_k = k - 1U;
                    cur.valid = true;
                    if (!found_any || cur.max_abs < best_z->max_abs ||
                        (cur.max_abs == best_z->max_abs &&
                         cur.nonzero_count < best_z->nonzero_count)) {
                        *best_z = cur;
                        found_any = true;
                    }
                    if (cur.max_abs <= 1) {
                        return true;
                    }
                }
                break;
            }
            uint64_t sol[MF_VAR_WORDS];
            if (!jac_solve(&jac, rhs, sol)) {
                ok = false;
                break;
            }
            if (attempt > 0U && k <= 2U && jac.null_dim > 0U) {
                uint32_t n_flips = (uint32_t)((rng_next(&rng) % 4U) + 1U);
                for (uint32_t f = 0U; f < n_flips; ++f) {
                    uint32_t d = (uint32_t)(rng_next(&rng) % jac.null_dim);
                    jac_xor_row(sol, jac.null_vecs[d], jac.var_words);
                }
            }
            z_scheme_t next;
            apply_delta_sol(&jac, sol, k, &cur, &next);
            minimize_height_in_nullspace(&jac, k, &next, sol);
            cur = next;
        }
        (void)ok;
    }
    return found_any;
}

/* -------------------------------------------------------------------------- */
/* JSON & Lean Helpers                                                        */
/* -------------------------------------------------------------------------- */

static void print_z_scheme_json(FILE *fp, const char *name, const z_scheme_t *zs) {
    uint32_t dims[3] = {zs->na, zs->nb, zs->nc};
    fprintf(fp, "    \"%s\": {\n", name);
    fprintf(fp, "      \"shape\": [%u, %u, %u],\n", zs->m, zs->n, zs->p);
    fprintf(fp, "      \"rank\": %u,\n", zs->rank);
    fprintf(fp, "      \"max_abs\": %" PRId64 ",\n", zs->max_abs);
    fprintf(fp, "      \"nonzero_count\": %u,\n", zs->nonzero_count);
    fprintf(fp, "      \"lift_k\": %u,\n", zs->lift_k);
    const char *mnames[3] = {"u", "v", "w"};
    for (uint32_t m = 0U; m < 3U; ++m) {
        fprintf(fp, "      \"%s\": [", mnames[m]);
        for (uint32_t t = 0U; t < zs->rank; ++t) {
            fprintf(fp, "%s[", (t > 0U) ? ", " : "");
            for (uint32_t idx = 0U; idx < dims[m]; ++idx) {
                fprintf(fp, "%s%" PRId64, (idx > 0U) ? ", " : "", zs->f[m][t][idx]);
            }
            fprintf(fp, "]");
        }
        fprintf(fp, "]%s\n", (m < 2U) ? "," : "");
    }
    fprintf(fp, "    }");
}

static void print_f2_scheme_json(FILE *fp, const char *name, const f2_scheme_t *s,
                                 const search_stats_t *st) {
    uint32_t dims[3] = {s->na, s->nb, s->nc};
    fprintf(fp, "    \"%s\": {\n", name);
    fprintf(fp, "      \"shape\": [%u, %u, %u],\n", s->m, s->n, s->p);
    fprintf(fp, "      \"start_rank\": %u,\n", st->start_rank);
    fprintf(fp, "      \"rank\": %u,\n", s->rank);
    fprintf(fp, "      \"flips_used\": %" PRIu64 ",\n", st->flips_used);
    fprintf(fp, "      \"flips_to_best\": %" PRIu64 ",\n", st->flips_to_best);
    fprintf(fp, "      \"cands_evaluated\": %" PRIu64 ",\n", st->cands_evaluated);
    fprintf(fp, "      \"cands_pruned\": %" PRIu64 ",\n", st->cands_pruned);
    fprintf(fp, "      \"reduces\": %" PRIu64 ",\n", st->reduces);
    fprintf(fp, "      \"plus_moves\": %" PRIu64 ",\n", st->plus_moves);
    fprintf(fp, "      \"elapsed_ms\": %.3f,\n", st->elapsed_ms);
    fprintf(fp, "      \"exact_f2\": %s,\n", st->exact_ok ? "true" : "false");
    const char *mnames[3] = {"u", "v", "w"};
    for (uint32_t m = 0U; m < 3U; ++m) {
        fprintf(fp, "      \"%s\": [", mnames[m]);
        for (uint32_t t = 0U; t < s->rank; ++t) {
            fprintf(fp, "%s[", (t > 0U) ? ", " : "");
            for (uint32_t idx = 0U; idx < dims[m]; ++idx) {
                fprintf(fp, "%s%u", (idx > 0U) ? ", " : "",
                        (uint32_t)((s->f[m][t] >> idx) & 1U));
            }
            fprintf(fp, "]");
        }
        fprintf(fp, "]%s\n", (m < 2U) ? "," : "");
    }
    fprintf(fp, "    }");
}

/* -------------------------------------------------------------------------- */
/* Target Runner & Ablation                                                   */
/* -------------------------------------------------------------------------- */

typedef struct {
    const char *name;
    uint32_t m, n, p;
    uint32_t target_rank;
    uint32_t lift_target_rank;
    uint64_t budget;
    uint32_t restarts;
    bool start_strassen_sq;
    bool allow_plus;
    bool do_lift;
} target_cfg_t;

static bool run_target(const target_cfg_t *cfg, uint64_t seed, bool ablate_unguided, bool trace,
                       f2_scheme_t *best_f2, search_stats_t *best_st,
                       f2_scheme_t *ung_f2, search_stats_t *ung_st,
                       z_scheme_t *best_z) {
    f2_scheme_t start;
    if (cfg->start_strassen_sq) {
        init_strassen_sq_4x4x4(&start);
    } else {
        init_schoolbook(cfg->m, cfg->n, cfg->p, &start);
    }
    if (!f2_verify_exact(&start)) {
        fprintf(stderr, "ERROR: invalid initial decomposition for %s\n", cfg->name);
        return false;
    }

    best_f2->rank = UINT32_MAX;
    memset(best_st, 0, sizeof(*best_st));
    best_z->valid = false;
    best_z->max_abs = INT64_MAX;
    best_z->nonzero_count = UINT32_MAX;

    uint32_t lift_attempts = 0U;
    uint64_t total_flips = 0U;
    uint64_t total_pruned = 0U;
    double total_ms = 0.0;
    f2_scheme_t pool_buf[MF_POOL_SIZE];
    for (uint32_t r = 0U; r < cfg->restarts; ++r) {
        f2_scheme_t cand;
        search_stats_t st;
        uint32_t p_cnt = 0U;
        uint64_t rseed = splitmix64(seed + (uint64_t)r * UINT64_C(0x9E3779B97F4A7C15));
        flip_graph_search(&start, rseed, cfg->budget, cfg->target_rank, true, cfg->allow_plus,
                          trace && r == 0U, &cand, &st, pool_buf, &p_cnt);
        total_flips += st.flips_used;
        total_pruned += st.cands_pruned;
        total_ms += st.elapsed_ms;
        if (cand.rank < best_f2->rank ||
            (cand.rank == best_f2->rank && st.flips_to_best < best_st->flips_to_best)) {
            *best_f2 = cand;
            *best_st = st;
        }
        if (cfg->do_lift && cand.rank <= cfg->lift_target_rank && lift_attempts < 64U) {
            uint32_t idxs[3] = {0U, p_cnt / 2U, (p_cnt > 0U) ? (p_cnt - 1U) : 0U};
            for (uint32_t ti = 0U; ti < 3U && lift_attempts < 64U; ++ti) {
                uint32_t pi = idxs[ti];
                if (ti > 0U && pi == idxs[ti - 1U]) continue;
                if (pi >= p_cnt || pool_buf[pi].rank > cfg->lift_target_rank) {
                    continue;
                }
                lift_attempts++;
                z_scheme_t zc;
                if (adelic_hensel_lift(&pool_buf[pi], rseed ^ (uint64_t)pi ^ UINT64_C(0x55555555), &zc)) {
                    if (!best_z->valid || zc.rank < best_z->rank ||
                        (zc.rank == best_z->rank &&
                         (zc.max_abs < best_z->max_abs ||
                          (zc.max_abs == best_z->max_abs &&
                           zc.nonzero_count < best_z->nonzero_count)))) {
                        *best_z = zc;
                    }
                }
            }
        }
        if ((cand.rank <= cfg->target_rank ||
             (strcmp(cfg->name, "2x3x3") == 0 && cand.rank <= 15U)) &&
            (!cfg->do_lift || (best_z->valid && best_z->max_abs <= 1))) {
            if (strcmp(cfg->name, "3x3x3") != 0 || cand.rank < 23U) {
                break;
            }
        }
    }
    best_st->flips_used = total_flips;
    best_st->cands_pruned = total_pruned;
    best_st->elapsed_ms = total_ms;

    if (ablate_unguided && ung_f2 && ung_st) {
        ung_f2->rank = UINT32_MAX;
        uint64_t u_flips = 0U;
        double u_ms = 0.0;
        for (uint32_t r = 0U; r < cfg->restarts; ++r) {
            f2_scheme_t cand;
            search_stats_t st;
            uint64_t rseed = splitmix64(seed + (uint64_t)r * UINT64_C(0x9E3779B97F4A7C15));
            flip_graph_search(&start, rseed, cfg->budget, cfg->target_rank, false,
                              cfg->allow_plus, false, &cand, &st, NULL, NULL);
            u_flips += st.flips_used;
            u_ms += st.elapsed_ms;
            if (cand.rank < ung_f2->rank ||
                (cand.rank == ung_f2->rank && st.flips_to_best < ung_st->flips_to_best)) {
                *ung_f2 = cand;
                *ung_st = st;
            }
            if ((cand.rank <= cfg->target_rank ||
                 (strcmp(cfg->name, "2x3x3") == 0 && cand.rank <= 15U)) &&
                strcmp(cfg->name, "3x3x3") != 0) {
                break;
            }
        }
        ung_st->flips_used = u_flips;
        ung_st->elapsed_ms = u_ms;
    }

    return best_st->exact_ok;
}

int main(int argc, char **argv) {
    const char *target_name = "all";
    const char *json_path = NULL;
    uint64_t seed = 42U;
    uint64_t budget_override = 0U;
    bool ablate_unguided = false;
    bool do_lift = true;
    bool trace = false;
    bool from_schoolbook = false;

    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--target") == 0 && i + 1 < argc) {
            target_name = argv[++i];
        } else if (strcmp(argv[i], "--seed") == 0 && i + 1 < argc) {
            seed = strtoull(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--budget") == 0 && i + 1 < argc) {
            budget_override = strtoull(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--emit-json") == 0 && i + 1 < argc) {
            json_path = argv[++i];
        } else if (strcmp(argv[i], "--ablate-unguided") == 0) {
            ablate_unguided = true;
        } else if (strcmp(argv[i], "--no-lift") == 0) {
            do_lift = false;
        } else if (strcmp(argv[i], "--trace") == 0) {
            trace = true;
        } else if (strcmp(argv[i], "--from-schoolbook") == 0) {
            from_schoolbook = true;
        }
    }
    (void)trace;

    target_cfg_t cfgs[6] = {
        {"2x2x2", 2U, 2U, 2U, 7U, 7U, 5000U, 4U, false, false, do_lift},
        {"2x3x3", 2U, 3U, 3U, 15U, 15U, 15000U, 16U, false, true, do_lift},
        {"3x3x3", 3U, 3U, 3U, 22U, 23U, 30000U, 12U, false, true, do_lift},
        {"3x4x4", 3U, 4U, 4U, 38U, 38U, 200000U, 2U, false, true, false},
        {"3x4x5", 3U, 4U, 5U, 47U, 47U, 250000U, 2U, false, true, false},
        {"4x4x4", 4U, 4U, 4U, 47U, 47U, 150000U, 2U, !from_schoolbook, true, false},
    };

    if (budget_override > 0U) {
        for (uint32_t i = 0U; i < 6U; ++i) {
            cfgs[i].budget = budget_override;
        }
    }

    f2_scheme_t best_f2[6];
    search_stats_t best_st[6];
    f2_scheme_t ung_f2[6];
    search_stats_t ung_st[6];
    z_scheme_t best_z[6];
    bool ran[6] = {false};

    for (uint32_t i = 0U; i < 6U; ++i) {
        if (strcmp(target_name, "all") != 0 && strcmp(target_name, cfgs[i].name) != 0) {
            continue;
        }
        ran[i] = true;
        bool ok = run_target(&cfgs[i], seed, ablate_unguided, trace, &best_f2[i], &best_st[i],
                             &ung_f2[i], &ung_st[i], &best_z[i]);
        if (!ok) {
            fprintf(stderr, "FAIL target %s\n", cfgs[i].name);
            return 1;
        }
        printf("[MATMUL-FLIP] %-6s F2: %u -> %u (flips=%" PRIu64 ", best_at=%" PRIu64
               ", pruned=%" PRIu64 ", %.2fms, exact=%s)",
               cfgs[i].name, best_st[i].start_rank, best_f2[i].rank,
               best_st[i].flips_used, best_st[i].flips_to_best,
               best_st[i].cands_pruned, best_st[i].elapsed_ms,
               best_st[i].exact_ok ? "OK" : "FAIL");
        if (cfgs[i].do_lift) {
            if (best_z[i].valid) {
                printf(" | Z-LIFT: rank=%u max|c|=%" PRId64 " nz=%u k=%u p={2,3,5,7}:OK",
                       best_z[i].rank, best_z[i].max_abs,
                       best_z[i].nonzero_count, best_z[i].lift_k);
            } else {
                printf(" | Z-LIFT: NONE");
            }
        }
        if (ablate_unguided) {
            printf(" | UNGUIDED: rank=%u (flips=%" PRIu64 ", %.2fms)",
                   ung_f2[i].rank, ung_st[i].flips_used, ung_st[i].elapsed_ms);
        }
        printf("\n");
    }

    if (json_path) {
        FILE *fp = fopen(json_path, "w");
        if (!fp) {
            fprintf(stderr, "ERROR: cannot write JSON to %s\n", json_path);
            return 1;
        }
        fprintf(fp, "{\n  \"seed\": %" PRIu64 ",\n  \"f2_schemes\": {\n", seed);
        bool first = true;
        for (uint32_t i = 0U; i < 6U; ++i) {
            if (!ran[i]) continue;
            if (!first) fprintf(fp, ",\n");
            first = false;
            print_f2_scheme_json(fp, cfgs[i].name, &best_f2[i], &best_st[i]);
        }
        fprintf(fp, "\n  },\n  \"z_lifts\": {\n");
        first = true;
        for (uint32_t i = 0U; i < 6U; ++i) {
            if (!ran[i] || !best_z[i].valid) continue;
            if (!first) fprintf(fp, ",\n");
            first = false;
            print_z_scheme_json(fp, cfgs[i].name, &best_z[i]);
        }
        fprintf(fp, "\n  }");
        if (ablate_unguided) {
            fprintf(fp, ",\n  \"unguided_ablation\": {\n");
            first = true;
            for (uint32_t i = 0U; i < 6U; ++i) {
                if (!ran[i]) continue;
                if (!first) fprintf(fp, ",\n");
                first = false;
                fprintf(fp,
                        "    \"%s\": {\"rank\": %u, \"flips_used\": %" PRIu64
                        ", \"flips_to_best\": %" PRIu64 ", \"elapsed_ms\": %.3f}",
                        cfgs[i].name, ung_f2[i].rank, ung_st[i].flips_used,
                        ung_st[i].flips_to_best, ung_st[i].elapsed_ms);
            }
            fprintf(fp, "\n  }");
        }
        fprintf(fp, "\n}\n");
        fclose(fp);
    }
    return 0;
}
