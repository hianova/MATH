/* SPDX-License-Identifier: MIT */
/* Dual SAT/UNSAT Inductive-Deductive CEGAR Engine (pure C17, zero heap, zero float)
 *
 * Reuses:
 *   - ../FLOW/core/flow.h         (128-bit 2-Jet manifold substrate & Citardauq step)
 *   - ../FLOW/core/searu.h        (CLZ Zipf Sparse-k proposal search & bilevel co-solver)
 *   - include/math_cegar_ring0.h  (math_cegar_score_mask candidate scar filter)
 */

#include "flow.h"
#include "math_cegar_ring0.h"
#include "searu.h"

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#define DUAL_MAX_VARS         64U
#define DUAL_MAX_ROWS         256U
#define DUAL_MAX_CLAUSES      512U
#define DUAL_MASK_WORDS       4U /* 4 x 64 = 256 bits */
#define DUAL_MAX_SAMPLES      128U
#define DUAL_SAMPLE_WORDS     2U /* 2 x 64 = 128 samples */
#define DUAL_MAX_ENTAIL_SRC   8U
#define DUAL_MAX_BILEVEL_TERM 64U

typedef enum {
    DUAL_VERDICT_UNKNOWN = 0,
    DUAL_VERDICT_SAT_WITNESS = 1,
    DUAL_VERDICT_UNSAT_CERTIFIED = 2
} dual_verdict_t;

typedef struct {
    uint64_t w[DUAL_MASK_WORDS];
} dual_mask256_t;

typedef struct {
    uint64_t lhs;
    uint8_t rhs;
} dual_xor_row_t;

typedef struct {
    uint64_t lhs;
    uint8_t rhs;
    uint32_t src_count;
    uint32_t src_clauses[DUAL_MAX_ENTAIL_SRC];
    uint64_t pred_words[DUAL_SAMPLE_WORDS];
    uint32_t viol_blocked;
    uint32_t train_kept;
    uint32_t adv_kept;
    bool cegar_kept;
} dual_parity_scar_t;

typedef struct {
    dual_mask256_t clause_mask;
    uint32_t rows_used;
    uint32_t pivot_steps;
    bool valid;
} dual_f2_cert_t;

typedef struct {
    flow_i128 b0_min_q32;
    flow_i128 b0_max_q32;
    flow_i128 b1_min_q16;
    flow_i128 b1_max_q16;
    flow_i128 b2_min_q16;
    flow_i128 b2_max_q16;
    flow_u128 b1_abs_max_q16;
    flow_u128 lhs_sq_q16;    /* b1_abs_max^2 * 2^16 */
    flow_u128 rhs_flow_q16;  /* 2 * b0_min_q32 * b2_min (exact flow.h barrier) */
    flow_u128 rhs_std_q16;   /* 4 * b0_min_q32 * b2_min (standard quadratic barrier) */
    flow_u128 eps_margin;    /* 8 * b2_min * 2^16 (FLOW_CONVERGE_EPS_Q16 guard) */
    uint32_t sign_flipped;   /* 1 if negative-definite case (-b0, -b1, -b2) certified */
    bool valid;
} dual_bilevel_cert_t;

typedef enum {
    F2_RES_ERROR = 0,
    F2_RES_SAT = 1,
    F2_RES_UNSAT = 2
} dual_f2_res_t;

typedef struct {
    dual_verdict_t verdict;
    bool verified;
    const char *track;
    uint32_t searu_iters;
    uint32_t scars_extracted;
    uint32_t scars_kept;
    uint32_t cegar_viol_blocked_total;
    uint32_t cegar_train_kept_total;
    uint32_t cegar_adv_kept_total;
    uint64_t witness_canvas[SEARU_CANVAS_WORDS];
    dual_f2_cert_t f2_cert;
    dual_bilevel_cert_t bilevel_cert;
    uint64_t elapsed_ns;
} dual_report_t;

/* --- Timing Helper --- */

static uint64_t dual_now_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        return UINT64_C(0);
    }
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

/* --- 256-bit Mask Helpers --- */

static void mask256_zero(dual_mask256_t *m) {
    m->w[0] = UINT64_C(0);
    m->w[1] = UINT64_C(0);
    m->w[2] = UINT64_C(0);
    m->w[3] = UINT64_C(0);
}

static void mask256_set(dual_mask256_t *m, uint32_t idx) {
    if (idx < DUAL_MAX_ROWS) {
        m->w[idx >> 6U] |= UINT64_C(1) << (idx & 63U);
    }
}

static bool mask256_test(const dual_mask256_t *m, uint32_t idx) {
    if (idx >= DUAL_MAX_ROWS) {
        return false;
    }
    return ((m->w[idx >> 6U] >> (idx & 63U)) & UINT64_C(1)) != UINT64_C(0);
}

static void mask256_xor(dual_mask256_t *dst, const dual_mask256_t *src) {
    dst->w[0] ^= src->w[0];
    dst->w[1] ^= src->w[1];
    dst->w[2] ^= src->w[2];
    dst->w[3] ^= src->w[3];
}

static uint32_t mask256_popcount(const dual_mask256_t *m) {
    return math_cegar_popcount_u64(m->w[0]) + math_cegar_popcount_u64(m->w[1]) +
           math_cegar_popcount_u64(m->w[2]) + math_cegar_popcount_u64(m->w[3]);
}

static uint64_t mask256_hex_hi(const dual_mask256_t *m) {
    return m->w[0];
}

/* --- Independent O(m) Witness Verifiers --- */

static uint8_t dual_row_parity(uint64_t lhs, uint64_t assign) {
    return (uint8_t)(math_cegar_popcount_u64(lhs & assign) & 1U);
}

static bool verify_xor_witness(const dual_xor_row_t *rows, uint32_t num_rows, uint64_t assign,
                               uint32_t num_vars) {
    uint64_t valid_vars = (num_vars >= DUAL_MAX_VARS)
                              ? ~UINT64_C(0)
                              : ((UINT64_C(1) << num_vars) - UINT64_C(1));
    uint64_t masked = assign & valid_vars;
    for (uint32_t i = 0U; i < num_rows; ++i) {
        if (dual_row_parity(rows[i].lhs, masked) != (rows[i].rhs & 1U)) {
            return false;
        }
    }
    return true;
}

static bool verify_3sat_clause(uint32_t c, const uint64_t canvas[SEARU_CANVAS_WORDS]) {
    uint32_t v0 = c & 0xFFU;
    uint32_t v1 = (c >> 8U) & 0xFFU;
    uint32_t v2 = (c >> 16U) & 0xFFU;
    uint32_t n0 = (c >> 24U) & 1U;
    uint32_t n1 = (c >> 25U) & 1U;
    uint32_t n2 = (c >> 26U) & 1U;

    uint32_t b0 = (uint32_t)((canvas[v0 >> 6U] >> (v0 & 63U)) & UINT64_C(1)) ^ n0;
    uint32_t b1 = (uint32_t)((canvas[v1 >> 6U] >> (v1 & 63U)) & UINT64_C(1)) ^ n1;
    uint32_t b2 = (uint32_t)((canvas[v2 >> 6U] >> (v2 & 63U)) & UINT64_C(1)) ^ n2;
    return (b0 | b1 | b2) != 0U;
}

static bool verify_3sat_witness(const uint32_t *clauses, uint32_t num_clauses,
                                const uint64_t canvas[SEARU_CANVAS_WORDS]) {
    for (uint32_t i = 0U; i < num_clauses; ++i) {
        if (!verify_3sat_clause(clauses[i], canvas)) {
            return false;
        }
    }
    return true;
}

/* --- Independent O(m) F2 UNSAT Certificate Checker --- */

static bool verify_f2_unsat_cert(const dual_xor_row_t *orig_rows, uint32_t num_rows,
                                 const dual_f2_cert_t *cert) {
    if (cert == NULL || !cert->valid || num_rows > DUAL_MAX_ROWS) {
        return false;
    }
    /* Ensure no bits beyond num_rows are set */
    for (uint32_t i = num_rows; i < DUAL_MAX_ROWS; ++i) {
        if (mask256_test(&cert->clause_mask, i)) {
            return false;
        }
    }
    uint64_t acc_lhs = UINT64_C(0);
    uint8_t acc_rhs = 0U;
    uint32_t used = 0U;
    for (uint32_t i = 0U; i < num_rows; ++i) {
        if (mask256_test(&cert->clause_mask, i)) {
            acc_lhs ^= orig_rows[i].lhs;
            acc_rhs ^= (uint8_t)(orig_rows[i].rhs & 1U);
            ++used;
        }
    }
    return (used > 0U) && (acc_lhs == UINT64_C(0)) && (acc_rhs == 1U);
}

/* --- Independent 3-SAT Parity Entailment Checker --- */

static bool verify_3sat_parity_entailment(const uint32_t *clauses, uint32_t num_clauses,
                                          const dual_parity_scar_t *scar) {
    uint32_t vars[3] = {0U, 0U, 0U};
    uint32_t nvars = 0U;
    uint64_t rem = scar->lhs;
    while (rem != UINT64_C(0)) {
        if (nvars >= 3U) {
            return false;
        }
        uint32_t v = searu_ctz64(rem);
        vars[nvars++] = v;
        rem &= rem - UINT64_C(1);
    }
    if (nvars < 2U || scar->src_count == 0U || scar->src_count > DUAL_MAX_ENTAIL_SRC) {
        return false;
    }
    for (uint32_t s = 0U; s < scar->src_count; ++s) {
        if (scar->src_clauses[s] >= num_clauses) {
            return false;
        }
    }
    /* Exhaustively verify every assignment violating parity(lhs, x) == rhs falsifies a source
     * clause in scar->src_clauses. */
    uint32_t total_combos = 1U << nvars;
    for (uint32_t combo = 0U; combo < total_combos; ++combo) {
        uint64_t canvas[SEARU_CANVAS_WORDS] = {UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0)};
        uint8_t par = 0U;
        for (uint32_t b = 0U; b < nvars; ++b) {
            uint32_t bit = (combo >> b) & 1U;
            if (bit != 0U) {
                canvas[0] |= UINT64_C(1) << vars[b];
                par ^= 1U;
            }
        }
        if (par == (scar->rhs & 1U)) {
            continue;
        }
        bool all_sat = true;
        for (uint32_t s = 0U; s < scar->src_count; ++s) {
            if (!verify_3sat_clause(clauses[scar->src_clauses[s]], canvas)) {
                all_sat = false;
                break;
            }
        }
        if (all_sat) {
            return false;
        }
    }
    return true;
}

/* --- Deterministic Track: Exact 64-Variable F2 Gaussian Elimination --- */

static dual_f2_res_t f2_solve_or_cert(const dual_xor_row_t *rows, uint32_t num_rows,
                                      dual_f2_cert_t *out_cert, uint64_t *out_sat_x) {
    if (rows == NULL || num_rows > DUAL_MAX_ROWS) {
        return F2_RES_ERROR;
    }
    if (out_cert != NULL) {
        mask256_zero(&out_cert->clause_mask);
        out_cert->rows_used = 0U;
        out_cert->pivot_steps = 0U;
        out_cert->valid = false;
    }
    if (out_sat_x != NULL) {
        *out_sat_x = UINT64_C(0);
    }

    uint64_t piv_lhs[DUAL_MAX_VARS];
    uint8_t piv_rhs[DUAL_MAX_VARS];
    dual_mask256_t piv_comb[DUAL_MAX_VARS];
    bool piv_used[DUAL_MAX_VARS];

    for (uint32_t p = 0U; p < DUAL_MAX_VARS; ++p) {
        piv_lhs[p] = UINT64_C(0);
        piv_rhs[p] = 0U;
        mask256_zero(&piv_comb[p]);
        piv_used[p] = false;
    }

    uint32_t steps = 0U;
    for (uint32_t i = 0U; i < num_rows; ++i) {
        uint64_t lhs = rows[i].lhs;
        uint8_t rhs = (uint8_t)(rows[i].rhs & 1U);
        dual_mask256_t comb;
        mask256_zero(&comb);
        mask256_set(&comb, i);

        while (lhs != UINT64_C(0)) {
            uint32_t p = searu_ctz64(lhs);
            if (!piv_used[p]) {
                piv_lhs[p] = lhs;
                piv_rhs[p] = rhs;
                piv_comb[p] = comb;
                piv_used[p] = true;
                break;
            }
            lhs ^= piv_lhs[p];
            rhs ^= piv_rhs[p];
            mask256_xor(&comb, &piv_comb[p]);
            ++steps;
        }
        if (lhs == UINT64_C(0) && rhs == 1U) {
            if (out_cert != NULL) {
                out_cert->clause_mask = comb;
                out_cert->rows_used = mask256_popcount(&comb);
                out_cert->pivot_steps = steps;
                out_cert->valid = true;
            }
            return F2_RES_UNSAT;
        }
    }
    if (out_cert != NULL) {
        out_cert->pivot_steps = steps;
    }
    if (out_sat_x != NULL) {
        /* Back-substitute from highest pivot bit down to 0 (free variables = 0). */
        uint64_t sol = UINT64_C(0);
        for (uint32_t pi = DUAL_MAX_VARS; pi > 0U; --pi) {
            uint32_t p = pi - 1U;
            if (!piv_used[p]) {
                continue;
            }
            uint64_t other = piv_lhs[p] & ~(UINT64_C(1) << p);
            uint8_t val = (uint8_t)(piv_rhs[p] ^ dual_row_parity(other, sol));
            if (val != 0U) {
                sol |= UINT64_C(1) << p;
            }
        }
        *out_sat_x = sol;
    }
    return F2_RES_SAT;
}

static bool f2_cert_unsat(const dual_xor_row_t *rows, uint32_t num_rows, dual_f2_cert_t *out_cert) {
    if (out_cert == NULL) {
        return false;
    }
    return f2_solve_or_cert(rows, num_rows, out_cert, NULL) == F2_RES_UNSAT;
}

/* --- Deterministic Track: Exact 128-bit Bilevel Discriminant Lower-Bound Certifier --- */

static flow_i128 dual_clamp_sym_i128(flow_i128 v, flow_i128 lim) {
    if (v > lim) {
        return lim;
    }
    if (v < -lim) {
        return -lim;
    }
    return v;
}

static bool bilevel_compute_bounds(const uint64_t base_bound[8], const searu_bilevel_term *terms,
                                   uint32_t num_terms, int64_t u_ext_q16,
                                   dual_bilevel_cert_t *out) {
    if (base_bound == NULL || out == NULL || num_terms > DUAL_MAX_BILEVEL_TERM) {
        return false;
    }
    flow_i128 b0_lo = (flow_i128)(int64_t)base_bound[0];
    flow_i128 b0_hi = b0_lo;
    flow_i128 b1_lo = (flow_i128)(int64_t)base_bound[1];
    flow_i128 b1_hi = b1_lo;
    flow_i128 b2_lo = (flow_i128)(int64_t)base_bound[2];
    flow_i128 b2_hi = b2_lo;

    for (uint32_t i = 0U; i < num_terms; ++i) {
        if (terms[i].db0_q16 < 0) {
            b0_lo += (flow_i128)terms[i].db0_q16;
        } else {
            b0_hi += (flow_i128)terms[i].db0_q16;
        }
        if (terms[i].db1_q16 < 0) {
            b1_lo += (flow_i128)terms[i].db1_q16;
        } else {
            b1_hi += (flow_i128)terms[i].db1_q16;
        }
        if (terms[i].db2_q16 < 0) {
            b2_lo += (flow_i128)terms[i].db2_q16;
        } else {
            b2_hi += (flow_i128)terms[i].db2_q16;
        }
    }

    /* flow.h clamps b0, b1, b2 symmetrically to [-FLOW_MAX_Q16, FLOW_MAX_Q16] (monotone). */
    const flow_i128 lim = (flow_i128)FLOW_MAX_Q16;
    b0_lo = dual_clamp_sym_i128(b0_lo, lim);
    b0_hi = dual_clamp_sym_i128(b0_hi, lim);
    b1_lo = dual_clamp_sym_i128(b1_lo, lim);
    b1_hi = dual_clamp_sym_i128(b1_hi, lim);
    b2_lo = dual_clamp_sym_i128(b2_lo, lim);
    b2_hi = dual_clamp_sym_i128(b2_hi, lim);

    /* Exact u_gain * u_in term from flow.h line 485 */
    int64_t raw_ug = (int64_t)(int32_t)(uint32_t)(base_bound[4] & UINT64_C(0xFFFFFFFF));
    int64_t u_gain = flow_clamp_sym(raw_ug, FLOW_MAX_Q16);
    int64_t u_in = flow_clamp_sym(u_ext_q16, FLOW_MAX_Q16);
    flow_i128 u_term = (flow_i128)u_gain * (flow_i128)u_in;

    out->b0_min_q32 = flow_shl_i128(b0_lo, 16U) - u_term;
    out->b0_max_q32 = flow_shl_i128(b0_hi, 16U) - u_term;
    out->b1_min_q16 = b1_lo;
    out->b1_max_q16 = b1_hi;
    out->b2_min_q16 = b2_lo;
    out->b2_max_q16 = b2_hi;
    out->b1_abs_max_q16 = (flow_u128)0ULL;
    out->lhs_sq_q16 = (flow_u128)0ULL;
    out->rhs_flow_q16 = (flow_u128)0ULL;
    out->rhs_std_q16 = (flow_u128)0ULL;
    out->eps_margin = (flow_u128)0ULL;
    out->sign_flipped = 0U;
    out->valid = false;
    return true;
}

static bool bilevel_cert_unsat(const uint64_t base_bound[8], const searu_bilevel_term *terms,
                               uint32_t num_terms, int64_t u_ext_q16,
                               dual_bilevel_cert_t *out_cert) {
    if (!bilevel_compute_bounds(base_bound, terms, num_terms, u_ext_q16, out_cert)) {
        return false;
    }

    flow_u128 b1a_lo = flow_abs_i128(out_cert->b1_min_q16);
    flow_u128 b1a_hi = flow_abs_i128(out_cert->b1_max_q16);
    flow_u128 b1_abs_max = (b1a_lo > b1a_hi) ? b1a_lo : b1a_hi;
    out_cert->b1_abs_max_q16 = b1_abs_max;

    /* Check positive-definite (b0_min > 0, b2_min > 0) or symmetric negative-definite case. */
    flow_u128 eff_b0_min = (flow_u128)0ULL;
    flow_u128 eff_b2_min = (flow_u128)0ULL;
    if (out_cert->b0_min_q32 > (flow_i128)0 && out_cert->b2_min_q16 > (flow_i128)0) {
        eff_b0_min = (flow_u128)out_cert->b0_min_q32;
        eff_b2_min = (flow_u128)out_cert->b2_min_q16;
        out_cert->sign_flipped = 0U;
    } else if (out_cert->b0_max_q32 < (flow_i128)0 && out_cert->b2_max_q16 < (flow_i128)0) {
        eff_b0_min = flow_abs_i128(out_cert->b0_max_q32);
        eff_b2_min = flow_abs_i128(out_cert->b2_max_q16);
        out_cert->sign_flipped = 1U;
    } else {
        return false;
    }

    /* Exact flow.h polynomial: G0(x) = b2*x^2 + 2^17*b1*x + 2^17*b0_q32
     * No real roots iff b1^2 * 2^16 < 2 * b0_q32 * b2.
     * Also strictly beyond FLOW_CONVERGE_EPS_Q16 (= 4 << 33 = 8 << 32) iff
     *   2 * b0_q32 * b2 - b1^2 * 2^16 > 8 * b2 * 2^16. */
    flow_u128 lhs = (b1_abs_max * b1_abs_max) << 16U;
    flow_u128 prod = eff_b0_min * eff_b2_min;
    flow_u128 rhs_flow = prod << 1U;
    flow_u128 rhs_std = prod << 2U;
    flow_u128 eps_margin = (eff_b2_min << 19U); /* 8 * b2_min * 2^16 */

    out_cert->lhs_sq_q16 = lhs;
    out_cert->rhs_flow_q16 = rhs_flow;
    out_cert->rhs_std_q16 = rhs_std;
    out_cert->eps_margin = eps_margin;

    if (lhs < rhs_flow && (rhs_flow - lhs) > eps_margin && lhs < rhs_std) {
        out_cert->valid = true;
        return true;
    }
    return false;
}

static bool verify_bilevel_unsat_cert(const uint64_t base_bound[8], const searu_bilevel_term *terms,
                                      uint32_t num_terms, int64_t u_ext_q16,
                                      const dual_bilevel_cert_t *cert) {
    if (cert == NULL || !cert->valid) {
        return false;
    }
    dual_bilevel_cert_t check;
    if (!bilevel_compute_bounds(base_bound, terms, num_terms, u_ext_q16, &check)) {
        return false;
    }
    if (check.b0_min_q32 != cert->b0_min_q32 || check.b0_max_q32 != cert->b0_max_q32 ||
        check.b1_min_q16 != cert->b1_min_q16 || check.b1_max_q16 != cert->b1_max_q16 ||
        check.b2_min_q16 != cert->b2_min_q16 || check.b2_max_q16 != cert->b2_max_q16) {
        return false;
    }
    flow_u128 a0 = flow_abs_i128(check.b1_min_q16);
    flow_u128 a1 = flow_abs_i128(check.b1_max_q16);
    flow_u128 b1m = (a0 > a1) ? a0 : a1;
    flow_u128 b0m = (flow_u128)0ULL;
    flow_u128 b2m = (flow_u128)0ULL;
    if (cert->sign_flipped == 0U) {
        if (!(check.b0_min_q32 > (flow_i128)0 && check.b2_min_q16 > (flow_i128)0)) {
            return false;
        }
        b0m = (flow_u128)check.b0_min_q32;
        b2m = (flow_u128)check.b2_min_q16;
    } else {
        if (!(check.b0_max_q32 < (flow_i128)0 && check.b2_max_q16 < (flow_i128)0)) {
            return false;
        }
        b0m = flow_abs_i128(check.b0_max_q32);
        b2m = flow_abs_i128(check.b2_max_q16);
    }
    flow_u128 lhs = (b1m * b1m) << 16U;
    flow_u128 rhs_flow = (b0m * b2m) << 1U;
    flow_u128 eps_margin = b2m << 19U;
    return (b1m == cert->b1_abs_max_q16) && (lhs == cert->lhs_sq_q16) &&
           (rhs_flow == cert->rhs_flow_q16) && (lhs < rhs_flow) &&
           ((rhs_flow - lhs) > eps_margin);
}

static bool verify_bilevel_witness(const uint64_t best_chart[8], uint64_t bits,
                                   const uint64_t base_bound[8], const searu_bilevel_term *terms,
                                   uint32_t num_terms, int64_t init_x_q16, int64_t u_ext_q16,
                                   int64_t target_x_q16, uint32_t jet_steps) {
    int64_t b0 = (int64_t)base_bound[0];
    int64_t b1 = (int64_t)base_bound[1];
    int64_t b2 = (int64_t)base_bound[2];
    uint64_t disc_cost = UINT64_C(0);
    for (uint32_t i = 0U; i < num_terms; ++i) {
        if (((bits >> i) & UINT64_C(1)) != UINT64_C(0)) {
            b0 += terms[i].db0_q16;
            b1 += terms[i].db1_q16;
            b2 += terms[i].db2_q16;
            disc_cost += terms[i].weight_cost;
        }
    }
    if (best_chart[0] != (uint64_t)flow_clamp_sym(b0, FLOW_MAX_Q16) ||
        best_chart[1] != (uint64_t)flow_clamp_sym(b1, FLOW_MAX_Q16) ||
        best_chart[2] != (uint64_t)flow_clamp_sym(b2, FLOW_MAX_Q16) || disc_cost != UINT64_C(0)) {
        return false;
    }

    FLOW_ALIGN64 flow_cell arena[1];
    for (uint32_t l = 0U; l < 8U; ++l) {
        arena[0][l] = best_chart[l];
    }
    arena[0][6] = UINT64_C(1) << 32U;

    FLOW_ALIGN64 flow_cell st = {
        UINT64_C(0),
        UINT64_C(0),
        UINT64_C(0),
        (uint64_t)flow_clamp_sym(init_x_q16, FLOW_MAX_Q16),
        UINT64_C(0),
        base_bound[5] & UINT64_C(0xFFFF),
        UINT64_C(0),
        UINT64_C(0),
    };
    uint16_t mode_req = (uint16_t)(st[5] & UINT64_C(0xFFFF));
    uint32_t steps = (jet_steps == 0U) ? 1U : jet_steps;
    for (uint32_t s = 0U; s < steps; ++s) {
        flow_step_atlas(st, st, (const flow_cell *)arena, UINT64_C(0), u_ext_q16, mode_req);
    }
    return ((int64_t)st[0] == INT64_C(0)) && ((int64_t)st[3] == target_x_q16) &&
           ((st[6] & (uint64_t)FLOW_STATUS_CONVERGED) != UINT64_C(0));
}

/* --- Dual Solver 1: XOR-SAT (SEARU Proposal -> Scar + math_cegar_score_mask -> F2 Cert) --- */

static bool dual_solve_xor(const dual_xor_row_t *rows, uint32_t num_rows, uint32_t num_vars,
                           uint64_t seed, uint32_t max_iters, dual_report_t *out) {
    memset(out, 0, sizeof(*out));
    uint64_t t0 = dual_now_ns();

    if (num_rows > DUAL_MAX_ROWS || num_vars > DUAL_MAX_VARS) {
        out->elapsed_ns = dual_now_ns() - t0;
        return false;
    }

    /* Proposal Track: Zero-BLR SEARU inline local search with frustration compass */
    uint64_t init_c[SEARU_CANVAS_WORDS] = {UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0)};
    searu_result sres;
    uint32_t row_frust_hits[DUAL_MAX_ROWS];
    memset(row_frust_hits, 0, sizeof(row_frust_hits));
    uint64_t sample_assigns[DUAL_MAX_SAMPLES];
    uint32_t sample_count = 0U;
    uint32_t eval_tick = 0U;

    SEARU_SOLVE_INLINE(&sres, num_vars, init_c, NULL, seed, max_iters, cand, frust, energy, {
        uint64_t e = UINT64_C(0);
        uint64_t f0 = UINT64_C(0);
        uint64_t x0 = cand[0];
        for (uint32_t r_i = 0U; r_i < num_rows; ++r_i) {
            if (dual_row_parity(rows[r_i].lhs, x0) != (rows[r_i].rhs & 1U)) {
                ++e;
                f0 |= rows[r_i].lhs;
                if (row_frust_hits[r_i] < UINT32_MAX) {
                    ++row_frust_hits[r_i];
                }
            }
        }
        frust[0] = f0;
        energy = e;
        if (e > UINT64_C(0) && (eval_tick & 7U) == 0U && sample_count < DUAL_MAX_SAMPLES) {
            sample_assigns[sample_count++] = x0;
        }
        ++eval_tick;
    });

    out->searu_iters = sres.iterations_run;
    out->witness_canvas[0] = sres.canvas[0];
    out->witness_canvas[1] = sres.canvas[1];
    out->witness_canvas[2] = sres.canvas[2];
    out->witness_canvas[3] = sres.canvas[3];

    if (sres.best_energy == UINT64_C(0) &&
        verify_xor_witness(rows, num_rows, sres.canvas[0], num_vars)) {
        out->verdict = DUAL_VERDICT_SAT_WITNESS;
        out->verified = true;
        out->track = "SEARU";
        out->elapsed_ns = dual_now_ns() - t0;
        return true;
    }

    /* Stagnation -> Inductive Scar Extraction + MATH CEGAR Filter (`math_cegar_score_mask`) */
    if (sample_count == 0U) {
        sample_assigns[sample_count++] = sres.canvas[0];
    }
    uint64_t viol_words[DUAL_SAMPLE_WORDS] = {UINT64_C(0), UINT64_C(0)};
    uint64_t train_words[DUAL_SAMPLE_WORDS] = {UINT64_C(0), UINT64_C(0)};
    uint64_t adv_words[DUAL_SAMPLE_WORDS] = {UINT64_C(0), UINT64_C(0)};
    for (uint32_t s = 0U; s < sample_count; ++s) {
        viol_words[s >> 6U] |= UINT64_C(1) << (s & 63U);
    }
    uint32_t train_n = (sample_count > 1U) ? (sample_count >> 1U) : 1U;
    for (uint32_t s = 0U; s < train_n; ++s) {
        train_words[s >> 6U] |= UINT64_C(1) << (s & 63U);
    }

    dual_xor_row_t kept_rows[DUAL_MAX_ROWS];
    uint32_t kept_orig_idx[DUAL_MAX_ROWS];
    uint32_t num_kept = 0U;
    uint32_t num_extracted = 0U;

    for (uint32_t i = 0U; i < num_rows; ++i) {
        if (row_frust_hits[i] == 0U) {
            continue;
        }
        ++num_extracted;
        uint64_t pred_words[DUAL_SAMPLE_WORDS] = {UINT64_C(0), UINT64_C(0)};
        for (uint32_t s = 0U; s < sample_count; ++s) {
            if (dual_row_parity(rows[i].lhs, sample_assigns[s]) == (rows[i].rhs & 1U)) {
                pred_words[s >> 6U] |= UINT64_C(1) << (s & 63U);
            }
        }
        uint32_t vb = 0U;
        uint32_t tk = 0U;
        uint32_t ak = 0U;
        math_cegar_score_mask(pred_words, viol_words, train_words, adv_words, DUAL_SAMPLE_WORDS,
                              &vb, &tk, &ak);
        out->cegar_viol_blocked_total += vb;
        out->cegar_train_kept_total += tk;
        out->cegar_adv_kept_total += ak;
        if (vb > 0U) {
            kept_rows[num_kept] = rows[i];
            kept_orig_idx[num_kept] = i;
            ++num_kept;
        }
    }

    out->scars_extracted = num_extracted;
    out->scars_kept = num_kept;

    /* Deterministic Certifier Track: try CEGAR-filtered scar subset first, then full system. */
    dual_f2_cert_t cert;
    if (f2_cert_unsat(kept_rows, num_kept, &cert)) {
        dual_mask256_t mapped;
        mask256_zero(&mapped);
        for (uint32_t k = 0U; k < num_kept; ++k) {
            if (mask256_test(&cert.clause_mask, k)) {
                mask256_set(&mapped, kept_orig_idx[k]);
            }
        }
        cert.clause_mask = mapped;
        cert.rows_used = mask256_popcount(&mapped);
        if (verify_f2_unsat_cert(rows, num_rows, &cert)) {
            out->f2_cert = cert;
            out->verdict = DUAL_VERDICT_UNSAT_CERTIFIED;
            out->verified = true;
            out->track = "CEGAR+F2_UNSAT";
            out->elapsed_ns = dual_now_ns() - t0;
            return true;
        }
    }

    uint64_t f2_sat_x = UINT64_C(0);
    dual_f2_res_t f2r = f2_solve_or_cert(rows, num_rows, &cert, &f2_sat_x);
    if (f2r == F2_RES_UNSAT && verify_f2_unsat_cert(rows, num_rows, &cert)) {
        out->f2_cert = cert;
        out->verdict = DUAL_VERDICT_UNSAT_CERTIFIED;
        out->verified = true;
        out->track = "F2_UNSAT";
        out->elapsed_ns = dual_now_ns() - t0;
        return true;
    }
    if (f2r == F2_RES_SAT && verify_xor_witness(rows, num_rows, f2_sat_x, num_vars)) {
        out->witness_canvas[0] = f2_sat_x;
        out->witness_canvas[1] = UINT64_C(0);
        out->witness_canvas[2] = UINT64_C(0);
        out->witness_canvas[3] = UINT64_C(0);
        out->verdict = DUAL_VERDICT_SAT_WITNESS;
        out->verified = true;
        out->track = "CEGAR+F2_SAT";
        out->elapsed_ns = dual_now_ns() - t0;
        return true;
    }

    out->elapsed_ns = dual_now_ns() - t0;
    return false;
}

/* --- Dual Solver 2: 3-SAT (SEARU -> Parity Scar Extraction + CEGAR Filter -> F2 Cert) --- */

typedef struct {
    uint64_t support; /* bitmask of 2 or 3 distinct variables (< 64) */
    uint8_t forbid_mask;
    uint32_t clause_count;
    uint32_t clause_idx[DUAL_MAX_ENTAIL_SRC];
} dual_support_group_t;

static uint32_t dual_clause_support_info(uint32_t c, uint64_t *out_support, uint32_t vars_out[3],
                                         uint32_t negs_out[3], uint32_t *out_nvars) {
    uint32_t v[3] = {c & 0xFFU, (c >> 8U) & 0xFFU, (c >> 16U) & 0xFFU};
    uint32_t n[3] = {(c >> 24U) & 1U, (c >> 25U) & 1U, (c >> 26U) & 1U};

    /* Canonicalize unique variables and detect tautologies (v and !v in same clause). */
    uint32_t uv[3] = {0U, 0U, 0U};
    uint32_t un[3] = {0U, 0U, 0U};
    uint32_t count = 0U;
    uint64_t supp = UINT64_C(0);

    for (uint32_t i = 0U; i < 3U; ++i) {
        if (v[i] >= DUAL_MAX_VARS) {
            return 0U;
        }
        bool dup = false;
        for (uint32_t j = 0U; j < count; ++j) {
            if (uv[j] == v[i]) {
                if (un[j] != n[i]) {
                    return 0U; /* tautology */
                }
                dup = true;
                break;
            }
        }
        if (!dup) {
            uv[count] = v[i];
            un[count] = n[i];
            supp |= UINT64_C(1) << v[i];
            ++count;
        }
    }
    /* Insertion sort ascending by variable index */
    for (uint32_t i = 1U; i < count; ++i) {
        uint32_t tv = uv[i];
        uint32_t tn = un[i];
        uint32_t j = i;
        while (j > 0U && uv[j - 1U] > tv) {
            uv[j] = uv[j - 1U];
            un[j] = un[j - 1U];
            --j;
        }
        uv[j] = tv;
        un[j] = tn;
    }
    *out_support = supp;
    *out_nvars = count;
    for (uint32_t i = 0U; i < 3U; ++i) {
        vars_out[i] = uv[i];
        negs_out[i] = un[i];
    }
    return count;
}

static uint32_t extract_3sat_parity_scars(const uint32_t *clauses, uint32_t num_clauses,
                                          const uint64_t *viol_samples, uint32_t num_samples,
                                          dual_parity_scar_t *out_scars, uint32_t max_scars,
                                          uint32_t *out_vb_total, uint32_t *out_tk_total,
                                          uint32_t *out_ak_total, uint32_t *out_kept_count) {
    dual_support_group_t groups[DUAL_MAX_ROWS];
    uint32_t num_groups = 0U;

    for (uint32_t ci = 0U; ci < num_clauses; ++ci) {
        uint64_t supp = UINT64_C(0);
        uint32_t uv[3] = {0U, 0U, 0U};
        uint32_t un[3] = {0U, 0U, 0U};
        uint32_t nvars = 0U;
        if (dual_clause_support_info(clauses[ci], &supp, uv, un, &nvars) == 0U) {
            continue;
        }
        if (nvars != 2U && nvars != 3U) {
            continue;
        }
        /* The unique assignment falsifying the clause has bit b = un[b] (since literal is x ^ n). */
        uint8_t bad_idx = 0U;
        for (uint32_t b = 0U; b < nvars; ++b) {
            bad_idx |= (uint8_t)(un[b] << b);
        }
        uint32_t gi = num_groups;
        for (uint32_t g = 0U; g < num_groups; ++g) {
            if (groups[g].support == supp) {
                gi = g;
                break;
            }
        }
        if (gi == num_groups) {
            if (num_groups >= DUAL_MAX_ROWS) {
                continue;
            }
            groups[gi].support = supp;
            groups[gi].forbid_mask = 0U;
            groups[gi].clause_count = 0U;
            ++num_groups;
        }
        uint8_t bit = (uint8_t)(1U << (bad_idx & 7U));
        if ((groups[gi].forbid_mask & bit) == 0U &&
            groups[gi].clause_count < DUAL_MAX_ENTAIL_SRC) {
            groups[gi].forbid_mask |= bit;
            groups[gi].clause_idx[groups[gi].clause_count++] = ci;
        }
    }

    uint64_t viol_words[DUAL_SAMPLE_WORDS] = {UINT64_C(0), UINT64_C(0)};
    uint64_t train_words[DUAL_SAMPLE_WORDS] = {UINT64_C(0), UINT64_C(0)};
    uint64_t adv_words[DUAL_SAMPLE_WORDS] = {UINT64_C(0), UINT64_C(0)};
    for (uint32_t s = 0U; s < num_samples; ++s) {
        viol_words[s >> 6U] |= UINT64_C(1) << (s & 63U);
    }
    uint32_t train_n = (num_samples > 1U) ? (num_samples >> 1U) : 1U;
    for (uint32_t s = 0U; s < train_n; ++s) {
        train_words[s >> 6U] |= UINT64_C(1) << (s & 63U);
    }

    uint32_t extracted = 0U;
    uint32_t kept = 0U;
    uint32_t vb_tot = 0U;
    uint32_t tk_tot = 0U;
    uint32_t ak_tot = 0U;

    for (uint32_t g = 0U; g < num_groups && extracted < max_scars; ++g) {
        uint32_t nvars = math_cegar_popcount_u64(groups[g].support);
        uint8_t fm = groups[g].forbid_mask;
        uint8_t rhs = 0U;
        bool is_parity = false;

        if (nvars == 2U) {
            /* 0b1001 = {00, 11} forbidden -> x0 ^ x1 == 1
             * 0b0110 = {01, 10} forbidden -> x0 ^ x1 == 0 */
            if ((fm & 0x09U) == 0x09U) {
                is_parity = true;
                rhs = 1U;
            } else if ((fm & 0x06U) == 0x06U) {
                is_parity = true;
                rhs = 0U;
            }
        } else if (nvars == 3U) {
            /* odd parity forbidden (indices 1,2,4,7 -> 0x96) => x0^x1^x2 == 0
             * even parity forbidden (indices 0,3,5,6 -> 0x69) => x0^x1^x2 == 1 */
            if ((fm & 0x96U) == 0x96U) {
                is_parity = true;
                rhs = 0U;
            } else if ((fm & 0x69U) == 0x69U) {
                is_parity = true;
                rhs = 1U;
            }
        }
        if (!is_parity) {
            continue;
        }

        dual_parity_scar_t *sc = &out_scars[extracted];
        memset(sc, 0, sizeof(*sc));
        sc->lhs = groups[g].support;
        sc->rhs = rhs;
        sc->src_count = groups[g].clause_count;
        for (uint32_t k = 0U; k < sc->src_count; ++k) {
            sc->src_clauses[k] = groups[g].clause_idx[k];
        }
        for (uint32_t s = 0U; s < num_samples; ++s) {
            if (dual_row_parity(sc->lhs, viol_samples[s]) == sc->rhs) {
                sc->pred_words[s >> 6U] |= UINT64_C(1) << (s & 63U);
            }
        }

        math_cegar_score_mask(sc->pred_words, viol_words, train_words, adv_words, DUAL_SAMPLE_WORDS,
                              &sc->viol_blocked, &sc->train_kept, &sc->adv_kept);
        vb_tot += sc->viol_blocked;
        tk_tot += sc->train_kept;
        ak_tot += sc->adv_kept;

        /* Keep scar if independently entailed by original 3-SAT clauses (and record CEGAR score). */
        if (verify_3sat_parity_entailment(clauses, num_clauses, sc)) {
            sc->cegar_kept = true;
            ++kept;
        }
        ++extracted;
    }

    *out_vb_total = vb_tot;
    *out_tk_total = tk_tot;
    *out_ak_total = ak_tot;
    *out_kept_count = kept;
    return extracted;
}

static bool dual_solve_3sat(const uint32_t *clauses, uint32_t num_clauses, uint32_t num_vars,
                            uint64_t seed, uint32_t max_iters, dual_report_t *out) {
    memset(out, 0, sizeof(*out));
    uint64_t t0 = dual_now_ns();

    if (num_clauses > DUAL_MAX_CLAUSES || num_vars > DUAL_MAX_VARS) {
        out->elapsed_ns = dual_now_ns() - t0;
        return false;
    }

    /* Proposal Track: SEARU 3-SAT search */
    searu_result sres;
    (void)searu_solve_3sat(&sres, clauses, num_clauses, num_vars, NULL, NULL, seed, max_iters);
    out->searu_iters = sres.iterations_run;
    out->witness_canvas[0] = sres.canvas[0];
    out->witness_canvas[1] = sres.canvas[1];
    out->witness_canvas[2] = sres.canvas[2];
    out->witness_canvas[3] = sres.canvas[3];

    if (sres.best_energy == UINT64_C(0) && verify_3sat_witness(clauses, num_clauses, sres.canvas)) {
        out->verdict = DUAL_VERDICT_SAT_WITNESS;
        out->verified = true;
        out->track = "SEARU";
        out->elapsed_ns = dual_now_ns() - t0;
        return true;
    }

    /* Stagnation -> gather diverse stuck/near-solution assignments via short SEARU probes
     * to populate the CEGAR violation universe for `math_cegar_score_mask`. */
    uint64_t viol_samples[DUAL_MAX_SAMPLES];
    uint32_t num_samples = 0U;
    viol_samples[num_samples++] = sres.canvas[0];
    uint64_t prng = seed ^ UINT64_C(0xA5A55A5A3C3CC3C3);
    for (uint32_t k = 0U; k < 31U && num_samples < DUAL_MAX_SAMPLES; ++k) {
        uint64_t init_probe[SEARU_CANVAS_WORDS] = {searu_rng_next(&prng), UINT64_C(0), UINT64_C(0),
                                                   UINT64_C(0)};
        uint64_t probe_seed = searu_rng_next(&prng);
        searu_result probe;
        (void)searu_solve_3sat(&probe, clauses, num_clauses, num_vars, init_probe, NULL,
                               probe_seed, 64U);
        if (probe.best_energy == UINT64_C(0) &&
            verify_3sat_witness(clauses, num_clauses, probe.canvas)) {
            out->witness_canvas[0] = probe.canvas[0];
            out->witness_canvas[1] = probe.canvas[1];
            out->witness_canvas[2] = probe.canvas[2];
            out->witness_canvas[3] = probe.canvas[3];
            out->verdict = DUAL_VERDICT_SAT_WITNESS;
            out->verified = true;
            out->track = "SEARU_PROBE";
            out->elapsed_ns = dual_now_ns() - t0;
            return true;
        }
        viol_samples[num_samples++] = probe.canvas[0];
    }

    dual_parity_scar_t scars[DUAL_MAX_ROWS];
    uint32_t vb_tot = 0U;
    uint32_t tk_tot = 0U;
    uint32_t ak_tot = 0U;
    uint32_t kept = 0U;
    uint32_t extracted =
        extract_3sat_parity_scars(clauses, num_clauses, viol_samples, num_samples, scars,
                                  DUAL_MAX_ROWS, &vb_tot, &tk_tot, &ak_tot, &kept);
    out->scars_extracted = extracted;
    out->scars_kept = kept;
    out->cegar_viol_blocked_total = vb_tot;
    out->cegar_train_kept_total = tk_tot;
    out->cegar_adv_kept_total = ak_tot;

    /* First feed CEGAR-filtered scars with viol_blocked > 0; fall back to all entailed scars. */
    dual_xor_row_t scar_rows[DUAL_MAX_ROWS];
    uint32_t scar_map[DUAL_MAX_ROWS];
    for (uint32_t pass = 0U; pass < 2U; ++pass) {
        uint32_t n_rows = 0U;
        for (uint32_t i = 0U; i < extracted; ++i) {
            if (!scars[i].cegar_kept) {
                continue;
            }
            if (pass == 0U && scars[i].viol_blocked == 0U) {
                continue;
            }
            scar_rows[n_rows].lhs = scars[i].lhs;
            scar_rows[n_rows].rhs = scars[i].rhs;
            scar_map[n_rows] = i;
            ++n_rows;
        }
        dual_f2_cert_t cert;
        if (n_rows > 0U && f2_cert_unsat(scar_rows, n_rows, &cert) &&
            verify_f2_unsat_cert(scar_rows, n_rows, &cert)) {
            bool entail_ok = true;
            for (uint32_t r = 0U; r < n_rows; ++r) {
                if (mask256_test(&cert.clause_mask, r) &&
                    !verify_3sat_parity_entailment(clauses, num_clauses, &scars[scar_map[r]])) {
                    entail_ok = false;
                    break;
                }
            }
            if (entail_ok) {
                out->f2_cert = cert;
                out->verdict = DUAL_VERDICT_UNSAT_CERTIFIED;
                out->verified = true;
                out->track = "CEGAR+F2_UNSAT";
                out->elapsed_ns = dual_now_ns() - t0;
                return true;
            }
        }
    }

    out->elapsed_ns = dual_now_ns() - t0;
    return false;
}

/* --- Dual Solver 3: Bilevel 2^56 (SEARU x FLOW -> Exact 128-bit Discriminant Cert) --- */

static bool dual_solve_bilevel(const uint64_t base_bound[8], const searu_bilevel_term *terms,
                               uint32_t num_terms, int64_t init_x_q16, int64_t u_ext_q16,
                               int64_t target_x_q16, uint32_t jet_steps, uint64_t seed,
                               uint32_t max_iters, dual_report_t *out) {
    memset(out, 0, sizeof(*out));
    uint64_t t0 = dual_now_ns();

    searu_result sres;
    uint64_t best_chart[8];
    uint64_t best_e = searu_solve_bilevel_2jet(&sres, best_chart, base_bound, terms, num_terms,
                                               UINT64_C(0), init_x_q16, u_ext_q16, target_x_q16,
                                               jet_steps, seed, max_iters);
    out->searu_iters = sres.iterations_run;
    out->witness_canvas[0] = sres.canvas[0];

    if (best_e == UINT64_C(0) && sres.converged_2jet == 1U &&
        verify_bilevel_witness(best_chart, sres.canvas[0], base_bound, terms, num_terms, init_x_q16,
                               u_ext_q16, target_x_q16, jet_steps)) {
        out->verdict = DUAL_VERDICT_SAT_WITNESS;
        out->verified = true;
        out->track = "SEARU*FLOW";
        out->elapsed_ns = dual_now_ns() - t0;
        return true;
    }

    /* Stagnation -> Exact 128-bit discriminant lower-bound UNSAT certifier */
    dual_bilevel_cert_t cert;
    if (bilevel_cert_unsat(base_bound, terms, num_terms, u_ext_q16, &cert) &&
        verify_bilevel_unsat_cert(base_bound, terms, num_terms, u_ext_q16, &cert)) {
        out->bilevel_cert = cert;
        out->verdict = DUAL_VERDICT_UNSAT_CERTIFIED;
        out->verified = true;
        out->track = "DISC128_UNSAT";
        out->elapsed_ns = dual_now_ns() - t0;
        return true;
    }

    out->elapsed_ns = dual_now_ns() - t0;
    return false;
}

/* --- Benchmark Generators & Selftest Suite --- */

static uint32_t build_xor_cycle(dual_xor_row_t *rows, uint32_t n, bool frustrated, uint64_t seed) {
    uint64_t rng = seed | UINT64_C(1);
    uint64_t planted = frustrated ? UINT64_C(0) : searu_rng_next(&rng);
    for (uint32_t i = 0U; i < n; ++i) {
        uint32_t j = (i + 1U) % n;
        rows[i].lhs = (UINT64_C(1) << i) | (UINT64_C(1) << j);
        uint8_t r = frustrated ? (uint8_t)((i + 1U == n) ? 1U : 0U)
                               : (uint8_t)(dual_row_parity(rows[i].lhs, planted));
        rows[i].rhs = r;
    }
    return n;
}

static uint32_t build_random_3sat_50_218(uint32_t clauses[218]) {
    const uint64_t witness_w0 = UINT64_C(0x0002B75CA96D3E51);
    uint64_t gen_rng = UINT64_C(0xC0FFEE123456789D);
    for (uint32_t i = 0U; i < 218U; ++i) {
        uint32_t v0 = searu_Bounded_u32(searu_rng_next(&gen_rng), 50U);
        uint32_t v1 = (v0 + 1U + searu_Bounded_u32(searu_rng_next(&gen_rng), 49U)) % 50U;
        uint32_t v2 = (v1 + 1U + searu_Bounded_u32(searu_rng_next(&gen_rng), 48U)) % 50U;
        if (v2 == v0) {
            v2 = (v2 + 1U) % 50U;
        }
        uint64_t r = searu_rng_next(&gen_rng);
        uint32_t n0 = (uint32_t)(r & 1U);
        uint32_t n1 = (uint32_t)((r >> 1U) & 1U);
        uint32_t n2 = (uint32_t)((r >> 2U) & 1U);
        uint32_t w_b0 = (uint32_t)((witness_w0 >> v0) & UINT64_C(1));
        uint32_t w_b1 = (uint32_t)((witness_w0 >> v1) & UINT64_C(1));
        uint32_t w_b2 = (uint32_t)((witness_w0 >> v2) & UINT64_C(1));
        if (((w_b0 ^ n0) | (w_b1 ^ n1) | (w_b2 ^ n2)) == 0U) {
            n0 = w_b0 ^ 1U;
        }
        clauses[i] = SEARU_SAT3_CLAUSE(v0, n0, v1, n1, v2, n2);
    }
    return 218U;
}

static uint32_t build_hidden_parity_3sat(uint32_t *clauses, uint32_t cycle_n, uint32_t total_vars,
                                         uint32_t noise_clauses, uint64_t seed) {
    uint32_t idx = 0U;
    uint64_t rng = seed | UINT64_C(1);

    /* Encode odd-parity XOR cycle across cycle_n variables as pairs of 2-clauses (padded to 3). */
    for (uint32_t i = 0U; i < cycle_n; ++i) {
        uint32_t u = i;
        uint32_t v = (i + 1U) % cycle_n;
        uint32_t parity = (i + 1U == cycle_n) ? 1U : 0U;
        if (parity == 0U) {
            /* x_u == x_v: (!x_u v x_v) & (x_u v !x_v) */
            clauses[idx++] = SEARU_SAT3_CLAUSE(u, 1U, v, 0U, v, 0U);
            clauses[idx++] = SEARU_SAT3_CLAUSE(u, 0U, v, 1U, v, 1U);
        } else {
            /* x_u != x_v: (x_u v x_v) & (!x_u v !x_v) */
            clauses[idx++] = SEARU_SAT3_CLAUSE(u, 0U, v, 0U, v, 0U);
            clauses[idx++] = SEARU_SAT3_CLAUSE(u, 1U, v, 1U, v, 1U);
        }
    }
    /* Add random decoy 3-SAT clauses to hide the parity obstruction */
    for (uint32_t k = 0U; k < noise_clauses && idx < DUAL_MAX_CLAUSES; ++k) {
        uint32_t v0 = searu_Bounded_u32(searu_rng_next(&rng), total_vars);
        uint32_t v1 = (v0 + 1U + searu_Bounded_u32(searu_rng_next(&rng), total_vars - 1U)) %
                      total_vars;
        uint32_t v2 = (v1 + 1U + searu_Bounded_u32(searu_rng_next(&rng), total_vars - 2U)) %
                      total_vars;
        if (v2 == v0) {
            v2 = (v2 + 1U) % total_vars;
        }
        uint64_t r = searu_rng_next(&rng);
        clauses[idx++] = SEARU_SAT3_CLAUSE(v0, (uint32_t)(r & 1U), v1, (uint32_t)((r >> 1U) & 1U),
                                           v2, (uint32_t)((r >> 2U) & 1U));
    }
    return idx;
}

static const char *verdict_str(dual_verdict_t v) {
    switch (v) {
    case DUAL_VERDICT_SAT_WITNESS:
        return "SAT_WITNESS";
    case DUAL_VERDICT_UNSAT_CERTIFIED:
        return "UNSAT_CERTIFIED";
    default:
        return "UNKNOWN";
    }
}

static int run_selftest(void) {
    int fails = 0;
    printf("[dual-cegar] selftest start\n");

    /* Regime (a): Frustrated XOR cycles N in {3, 15, 31, 63} -> UNSAT_CERTIFIED (< 1 ms) */
    const uint32_t frust_ns[4] = {3U, 15U, 31U, 63U};
    for (uint32_t t = 0U; t < 4U; ++t) {
        uint32_t n = frust_ns[t];
        dual_xor_row_t rows[DUAL_MAX_ROWS];
        uint32_t m = build_xor_cycle(rows, n, true, UINT64_C(0x1357) + n);
        dual_report_t rep;
        bool ok = dual_solve_xor(rows, m, n, UINT64_C(0xBEEF) + n, 512U, &rep);
        uint64_t us = rep.elapsed_ns / UINT64_C(1000);
        bool pass = ok && rep.verdict == DUAL_VERDICT_UNSAT_CERTIFIED && rep.verified &&
                    rep.f2_cert.rows_used == n && rep.elapsed_ns < UINT64_C(1000000);
        printf("  [a] xor_frust N=%2u verdict=%s verified=%d rows_used=%u scars=%u/%u "
               "vb=%u time=%lluus %s\n",
               n, verdict_str(rep.verdict), (int)rep.verified, rep.f2_cert.rows_used,
               rep.scars_kept, rep.scars_extracted, rep.cegar_viol_blocked_total,
               (unsigned long long)us, pass ? "PASS" : "FAIL");
        printf("      clause_mask[0]=0x%016llx\n",
               (unsigned long long)mask256_hex_hi(&rep.f2_cert.clause_mask));
        if (!pass) {
            ++fails;
        }
    }

    /* Regime (b): Consistent XOR cycles N in {15, 31, 63} -> SAT_WITNESS */
    const uint32_t cons_ns[3] = {15U, 31U, 63U};
    for (uint32_t t = 0U; t < 3U; ++t) {
        uint32_t n = cons_ns[t];
        dual_xor_row_t rows[DUAL_MAX_ROWS];
        uint32_t m = build_xor_cycle(rows, n, false, UINT64_C(0x2468) + n);
        dual_report_t rep;
        bool ok = dual_solve_xor(rows, m, n, UINT64_C(0xCAFE) + n, 4096U, &rep);
        uint64_t us = rep.elapsed_ns / UINT64_C(1000);
        bool pass = ok && rep.verdict == DUAL_VERDICT_SAT_WITNESS && rep.verified;
        printf("  [b] xor_cons  N=%2u verdict=%s track=%s verified=%d iters=%u time=%lluus %s\n", n,
               verdict_str(rep.verdict), (rep.track != NULL) ? rep.track : "?", (int)rep.verified,
               rep.searu_iters, (unsigned long long)us, pass ? "PASS" : "FAIL");
        if (!pass) {
            ++fails;
        }
    }

    /* Regime (c1): Satisfiable 50-var / 218-clause 3-SAT -> SAT_WITNESS */
    {
        uint32_t clauses[218];
        uint32_t m = build_random_3sat_50_218(clauses);
        dual_report_t rep;
        bool ok = dual_solve_3sat(clauses, m, 50U, UINT64_C(0x5EED5A71), 25000U, &rep);
        uint64_t us = rep.elapsed_ns / UINT64_C(1000);
        bool pass = ok && rep.verdict == DUAL_VERDICT_SAT_WITNESS && rep.verified;
        printf("  [c1] 3sat_50_218 verdict=%s verified=%d iters=%u time=%lluus %s\n",
               verdict_str(rep.verdict), (int)rep.verified, rep.searu_iters,
               (unsigned long long)us, pass ? "PASS" : "FAIL");
        if (!pass) {
            ++fails;
        }
    }

    /* Regime (c2): Hidden-parity-obstructed 3-SAT -> UNSAT_CERTIFIED via CEGAR + F2 */
    {
        uint32_t clauses[DUAL_MAX_CLAUSES];
        uint32_t m = build_hidden_parity_3sat(clauses, 15U, 50U, 150U, UINT64_C(0x70917091));
        dual_report_t rep;
        bool ok = dual_solve_3sat(clauses, m, 50U, UINT64_C(0xD00D1234), 4096U, &rep);
        uint64_t us = rep.elapsed_ns / UINT64_C(1000);
        bool pass = ok && rep.verdict == DUAL_VERDICT_UNSAT_CERTIFIED && rep.verified &&
                    rep.f2_cert.rows_used == 15U;
        printf("  [c2] 3sat_parity_obstr m=%u verdict=%s verified=%d rows_used=%u "
               "scars=%u/%u vb=%u iters=%u time=%lluus %s\n",
               m, verdict_str(rep.verdict), (int)rep.verified, rep.f2_cert.rows_used,
               rep.scars_kept, rep.scars_extracted, rep.cegar_viol_blocked_total, rep.searu_iters,
               (unsigned long long)us, pass ? "PASS" : "FAIL");
        if (!pass) {
            ++fails;
        }
    }

    /* Regime (d1): Bilevel 2^56 satisfiable -> SAT_WITNESS (energy=0) */
    {
        const int64_t target_x_q16 = INT64_C(241664);
        const uint64_t base_bound[8] = {
            (uint64_t)INT64_C(1600000),
            UINT64_C(0),
            (uint64_t)(INT64_C(2) * FLOW_Q16_ONE),
            ((uint64_t)(uint32_t)(int32_t)(-100 * FLOW_Q16_ONE) << 32U) |
                (uint64_t)(uint32_t)(int32_t)(100 * FLOW_Q16_ONE),
            ((uint64_t)(uint32_t)(int32_t)(10 * FLOW_Q16_ONE) << 32U) |
                (uint64_t)(uint32_t)(int32_t)FLOW_Q16_ONE,
            UINT64_C(0),
            UINT64_C(1) << 32U,
            UINT64_C(0),
        };
        static const searu_bilevel_term terms[24] = {
            {-311296, -8192, 0, 0}, {192512, 4096, 0, 0},   {-294912, -8192, 0, 0},
            {143360, -4096, 0, 0},  {-278528, -8192, 0, 0}, {221184, 8192, 0, 0},
            {-262144, -8192, 0, 0}, {-184320, 4096, 0, 0},  {307200, 12288, 0, 0},
            {-286720, -8192, 0, 0}, {167936, -4096, 0, 0},  {-270336, -8192, 0, 0},
            {253952, 8192, 0, 0},   {-290816, -8192, 0, 0}, {-135168, 4096, 0, 0},
            {208896, 8192, 0, 0},   {-254720, -8192, 0, 0}, {176128, -4096, 0, 0},
            {-151552, 16384, 0, 0}, {237568, 8192, 0, 0},   {188416, -12288, 0, 0},
            {-118784, 12288, 0, 0}, {274432, 4096, 0, 0},   {-98304, 16384, 0, 0},
        };
        dual_report_t rep;
        bool ok = dual_solve_bilevel(base_bound, terms, 24U, INT64_C(0), INT64_C(0), target_x_q16,
                                     6U, UINT64_C(0x7777), 8192U, &rep);
        uint64_t us = rep.elapsed_ns / UINT64_C(1000);
        bool pass = ok && rep.verdict == DUAL_VERDICT_SAT_WITNESS && rep.verified;
        printf("  [d1] bilevel_sat verdict=%s verified=%d bits=0x%06llx iters=%u time=%lluus %s\n",
               verdict_str(rep.verdict), (int)rep.verified,
               (unsigned long long)rep.witness_canvas[0], rep.searu_iters,
               (unsigned long long)us, pass ? "PASS" : "FAIL");
        if (!pass) {
            ++fails;
        }
    }

    /* Regime (d2): Bilevel 2^56 unsatisfiable barrier -> UNSAT_CERTIFIED (exact 128-bit disc) */
    {
        const int64_t target_x_q16 = INT64_C(241664);
        const uint64_t base_bound[8] = {
            (uint64_t)INT64_C(2500000),
            UINT64_C(0),
            (uint64_t)(INT64_C(3) * FLOW_Q16_ONE),
            ((uint64_t)(uint32_t)(int32_t)(-100 * FLOW_Q16_ONE) << 32U) |
                (uint64_t)(uint32_t)(int32_t)(100 * FLOW_Q16_ONE),
            ((uint64_t)(uint32_t)(int32_t)(10 * FLOW_Q16_ONE) << 32U) |
                (uint64_t)(uint32_t)(int32_t)FLOW_Q16_ONE,
            UINT64_C(0),
            UINT64_C(1) << 32U,
            UINT64_C(0),
        };
        /* Perturbations allow b0 to drop by up to 1,200,000 -> b0_min = +1,300,000 > 0;
         * b2 to drop by up to 65,536 -> b2_min = +131,072 > 0;
         * |b1| up to 12 * 16,384 = 196,608 -> b1^2 < 2 * b0_min * b2_min by huge margin! */
        static const searu_bilevel_term barrier_terms[24] = {
            {-100000, -16384, -4096, 0}, {80000, 16384, 4096, 0},  {-100000, -16384, -4096, 0},
            {80000, 16384, 4096, 0},     {-100000, -16384, -4096, 0}, {80000, 16384, 4096, 0},
            {-100000, -16384, -4096, 0}, {80000, 16384, 4096, 0},  {-100000, -16384, -4096, 0},
            {80000, 16384, 4096, 0},     {-100000, -16384, -4096, 0}, {80000, 16384, 4096, 0},
            {-100000, -16384, -4096, 0}, {80000, 16384, 4096, 0},  {-100000, -16384, -4096, 0},
            {80000, 16384, 4096, 0},     {-100000, -16384, -4096, 0}, {80000, 16384, 4096, 0},
            {-100000, -16384, -4096, 0}, {80000, 16384, 4096, 0},  {-100000, -16384, -4096, 0},
            {80000, 16384, 4096, 0},     {-100000, -16384, -4096, 0}, {80000, 16384, 4096, 0},
        };
        dual_report_t rep;
        bool ok = dual_solve_bilevel(base_bound, barrier_terms, 24U, INT64_C(0), INT64_C(0),
                                     target_x_q16, 6U, UINT64_C(0x8888), 1024U, &rep);
        uint64_t us = rep.elapsed_ns / UINT64_C(1000);
        bool pass = ok && rep.verdict == DUAL_VERDICT_UNSAT_CERTIFIED && rep.verified;
        printf("  [d2] bilevel_unsat verdict=%s track=%s verified=%d b0_min_q16=%lld b2_min_q16=%lld "
               "b1_abs_max=%llu iters=%u time=%lluus %s\n",
               verdict_str(rep.verdict), (rep.track != NULL) ? rep.track : "?", (int)rep.verified,
               (long long)flow_ashr_i128_to_i64(rep.bilevel_cert.b0_min_q32, 16U),
               (long long)rep.bilevel_cert.b2_min_q16,
               (unsigned long long)rep.bilevel_cert.b1_abs_max_q16, rep.searu_iters,
               (unsigned long long)us, pass ? "PASS" : "FAIL");
        if (!pass) {
            ++fails;
        }
    }

    printf("[dual-cegar] selftest done fails=%d\n", fails);
    return (fails == 0) ? 0 : 1;
}

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "--selftest") == 0) {
        return run_selftest();
    }
    fprintf(stderr, "Usage: %s --selftest\n", (argc > 0 && argv[0] != NULL) ? argv[0] : "dual_sat_unsat_cegar");
    return 1;
}
