/* SPDX-License-Identifier: MIT */
#ifndef MATH_SOS_RING0_H
#define MATH_SOS_RING0_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * MATH_SOS_RING0 — Freestanding Pure-GPR Cholesky-SDD Gram Certificate Verifier
 * ============================================================================
 * Zero libc, zero heap, zero floats, zero hardware udiv/sdiv/blr/SIMD, zero UB.
 * Verifies that for scaled integer symmetric matrix Q (n x n) and lower
 * triangular integer factor L (n x n), the residual E = Q - L * L^T satisfies:
 *   1. E is symmetric (E[i,j] == E[j,i]),
 *   2. E is diagonally dominant: E[i,i] >= 0 and sum_{j != i} |E[i,j]| <= E[i,i],
 * with exact __int128 arithmetic and strict overflow checking on every step.
 * ============================================================================ */

__extension__ typedef __int128 math_sos_i128;
__extension__ typedef unsigned __int128 math_sos_u128;

#define MATH_SOS_MAX_N        16U

#define MATH_SOS_OK           0
#define MATH_SOS_ERR_ARG      (-1)
#define MATH_SOS_ERR_NOT_SYM  (-2)
#define MATH_SOS_ERR_NOT_LOW  (-3)
#define MATH_SOS_ERR_NOT_SDD  (-4)
#define MATH_SOS_ERR_OVERFLOW (-5)

typedef struct {
    uint32_t n;
    uint32_t is_symmetric;
    uint32_t is_lower_tri;
    uint32_t is_sdd;
    uint32_t is_valid_gram;
    uint32_t fail_row;
    uint32_t fail_col;
    uint32_t pad;
    uint64_t min_diag_margin_lo;
    uint64_t min_diag_margin_hi;
    uint64_t max_offdiag_sum_lo;
    uint64_t max_offdiag_sum_hi;
} math_sos_res_t;

static inline int math_sos_i128_add_checked(math_sos_i128 a, math_sos_i128 b, math_sos_i128 *out) {
    math_sos_u128 ur = (math_sos_u128)a + (math_sos_u128)b;
    math_sos_i128 r = (math_sos_i128)ur;
    if ((a > 0 && b > 0 && r < 0) || (a < 0 && b < 0 && r >= 0)) {
        return 0;
    }
    *out = r;
    return 1;
}

static inline int math_sos_i128_sub_checked(math_sos_i128 a, math_sos_i128 b, math_sos_i128 *out) {
    math_sos_u128 ur = (math_sos_u128)a - (math_sos_u128)b;
    math_sos_i128 r = (math_sos_i128)ur;
    if ((a >= 0 && b < 0 && r < 0) || (a < 0 && b > 0 && r >= 0)) {
        return 0;
    }
    *out = r;
    return 1;
}

static inline int math_sos_u128_add_checked(math_sos_u128 a, math_sos_u128 b, math_sos_u128 *out) {
    math_sos_u128 r = a + b;
    if (r < a) {
        return 0;
    }
    *out = r;
    return 1;
}

static inline math_sos_u128 math_sos_i128_abs_u128(math_sos_i128 x) {
    math_sos_u128 ux = (math_sos_u128)x;
    return (x < 0) ? ((math_sos_u128)0 - ux) : ux;
}

static inline int math_sos_verify_gram_sdd_ring0(uint32_t n, const int64_t *q, const int64_t *l,
                                                 math_sos_res_t *out) {
    if (q == NULL || l == NULL || out == NULL || n == 0U || n > MATH_SOS_MAX_N) {
        return MATH_SOS_ERR_ARG;
    }

    out->n = n;
    out->is_symmetric = 0U;
    out->is_lower_tri = 0U;
    out->is_sdd = 0U;
    out->is_valid_gram = 0U;
    out->fail_row = 0U;
    out->fail_col = 0U;
    out->pad = 0U;
    out->min_diag_margin_lo = UINT64_C(0);
    out->min_diag_margin_hi = UINT64_C(0);
    out->max_offdiag_sum_lo = UINT64_C(0);
    out->max_offdiag_sum_hi = UINT64_C(0);

    size_t nu = (size_t)n;

    /* 1. Verify L is lower triangular (L[i,j] == 0 for all j > i). */
    for (size_t i = 0U; i < nu; ++i) {
        for (size_t j = i + 1U; j < nu; ++j) {
            if (l[i * nu + j] != INT64_C(0)) {
                out->fail_row = (uint32_t)i;
                out->fail_col = (uint32_t)j;
                return MATH_SOS_ERR_NOT_LOW;
            }
        }
    }
    out->is_lower_tri = 1U;

    /* 2. Verify Q is symmetric (since L * L^T is always symmetric, this guarantees E is symmetric).
     */
    for (size_t i = 0U; i < nu; ++i) {
        for (size_t j = i + 1U; j < nu; ++j) {
            if (q[i * nu + j] != q[j * nu + i]) {
                out->fail_row = (uint32_t)i;
                out->fail_col = (uint32_t)j;
                return MATH_SOS_ERR_NOT_SYM;
            }
        }
    }
    out->is_symmetric = 1U;

    /* 3. Compute E[i,j] = Q[i,j] - sum_{k=0}^{min(i,j)} L[i,k] * L[j,k] and verify SDD per row. */
    math_sos_u128 min_margin = (math_sos_u128)0;
    math_sos_u128 max_off = (math_sos_u128)0;

    for (size_t i = 0U; i < nu; ++i) {
        math_sos_i128 diag_e = 0;
        math_sos_u128 off_sum = 0;

        for (size_t j = 0U; j < nu; ++j) {
            size_t k_lim = (i < j) ? i : j;
            math_sos_i128 sum_ll = 0;

            for (size_t k = 0U; k <= k_lim; ++k) {
                math_sos_i128 lik = (math_sos_i128)l[i * nu + k];
                math_sos_i128 ljk = (math_sos_i128)l[j * nu + k];
                math_sos_i128 prod = lik * ljk;
                if (!math_sos_i128_add_checked(sum_ll, prod, &sum_ll)) {
                    out->fail_row = (uint32_t)i;
                    out->fail_col = (uint32_t)j;
                    return MATH_SOS_ERR_OVERFLOW;
                }
            }

            math_sos_i128 e_ij = 0;
            if (!math_sos_i128_sub_checked((math_sos_i128)q[i * nu + j], sum_ll, &e_ij)) {
                out->fail_row = (uint32_t)i;
                out->fail_col = (uint32_t)j;
                return MATH_SOS_ERR_OVERFLOW;
            }

            if (i == j) {
                diag_e = e_ij;
            } else {
                math_sos_u128 abs_e = math_sos_i128_abs_u128(e_ij);
                if (!math_sos_u128_add_checked(off_sum, abs_e, &off_sum)) {
                    out->fail_row = (uint32_t)i;
                    out->fail_col = (uint32_t)j;
                    return MATH_SOS_ERR_OVERFLOW;
                }
            }
        }

        if (diag_e < 0 || (math_sos_u128)diag_e < off_sum) {
            out->fail_row = (uint32_t)i;
            out->fail_col = (uint32_t)i;
            return MATH_SOS_ERR_NOT_SDD;
        }

        math_sos_u128 margin = (math_sos_u128)diag_e - off_sum;
        if (i == 0U || margin < min_margin) {
            min_margin = margin;
        }
        if (off_sum > max_off) {
            max_off = off_sum;
        }
    }

    out->is_sdd = 1U;
    out->is_valid_gram = 1U;
    out->min_diag_margin_lo = (uint64_t)min_margin;
    out->min_diag_margin_hi = (uint64_t)(min_margin >> 64U);
    out->max_offdiag_sum_lo = (uint64_t)max_off;
    out->max_offdiag_sum_hi = (uint64_t)(max_off >> 64U);
    return MATH_SOS_OK;
}

#ifdef __cplusplus
}
#endif

#endif /* MATH_SOS_RING0_H */
