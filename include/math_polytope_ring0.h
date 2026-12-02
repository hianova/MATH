/* SPDX-License-Identifier: MIT */
#ifndef MATH_POLYTOPE_RING0_H
#define MATH_POLYTOPE_RING0_H

/* ============================================================================
 * MATH_POLYTOPE_RING0 — Shared Layer-0.5 Pure-GPR Q16.16 Polytope & 2D-QP Math
 * ============================================================================
 * Header-only freestanding Ring-0 C17 / C++20 substrate shared by MKT & ROBO:
 *   1. Saturating Q16.16 / int64 arithmetic & dot product (0 FPU, 0 div, NSW-0)
 *   2. 1D Interval-box intersection, width & N-D box clamping
 *   3. Exact 2D Active-Set KKT Cramer QP solver (0/1/2-active constraints)
 * ============================================================================ */

#include "flow.h"

#ifdef __cplusplus
extern "C" {
#endif

#define MATH_POLY_Q16_ONE         FLOW_Q16_ONE
#define MATH_QP2D_DEFAULT_TOL_Q16 INT64_C(64)
#define MATH_QP2D_CRAMER_DET_MIN  ((flow_u128)UINT64_C(4294967))
#define MATH_QP2D_CRAMER_DET_MAX  ((flow_u128)UINT64_C(1) << 62U)

/* ============================================================================
 * 1. Saturating Q16.16 / int64 Arithmetic & Vector Dot Product
 * ============================================================================ */

FLOW_FORCE_INL int64_t math_sat_add_i64(int64_t a, int64_t b) {
    flow_i128 s = (flow_i128)a + (flow_i128)b;
    if (s > (flow_i128)INT64_MAX) return INT64_MAX;
    if (s < (flow_i128)(INT64_MIN + 1)) return INT64_MIN + 1;
    return (int64_t)s;
}

FLOW_FORCE_INL int64_t math_sat_sub_i64(int64_t a, int64_t b) {
    flow_i128 d = (flow_i128)a - (flow_i128)b;
    if (d > (flow_i128)INT64_MAX) return INT64_MAX;
    if (d < (flow_i128)(INT64_MIN + 1)) return INT64_MIN + 1;
    return (int64_t)d;
}

FLOW_FORCE_INL int64_t math_sat_neg_i64(int64_t a) {
    return math_sat_sub_i64(0, a);
}

FLOW_FORCE_INL int64_t math_abs_i64(int64_t x) {
    uint64_t ax = flow_abs_i64(x);
    return (ax > (uint64_t)INT64_MAX) ? INT64_MAX : (int64_t)ax;
}

FLOW_FORCE_INL int64_t math_min_i64(int64_t a, int64_t b) {
    return flow_sel_i64(a < b, a, b);
}

FLOW_FORCE_INL int64_t math_max_i64(int64_t a, int64_t b) {
    return flow_sel_i64(a > b, a, b);
}

FLOW_FORCE_INL int64_t math_clamp_i64(int64_t v, int64_t lo, int64_t hi) {
    int64_t c = flow_sel_i64(v < lo, lo, v);
    return flow_sel_i64(c > hi, hi, c);
}

FLOW_FORCE_INL int64_t math_mul_q16(int64_t a, int64_t b) {
    return flow_sym_shr_i128((flow_i128)a * (flow_i128)b, 16U);
}

FLOW_FORCE_INL int64_t math_div_q16(int64_t num, int64_t den, int64_t cap) {
    return flow_sym_div128_clamped(flow_shl_i128((flow_i128)num, 16U), (flow_i128)den, cap);
}

FLOW_FORCE_INL int64_t math_sqrt_q16(uint64_t x_q32) {
    return (int64_t)flow_isqrt_round_u128((flow_u128)x_q32);
}

FLOW_FORCE_INL int64_t math_dot_q16(const int64_t *a, const int64_t *b, uint32_t n) {
    flow_i128 acc = 0;
    if (!a || !b) return 0;
    for (uint32_t j = 0U; j < n; ++j) {
        acc += (flow_i128)a[j] * (flow_i128)b[j];
    }
    return flow_sym_shr_i128(acc, 16U);
}

/* ============================================================================
 * 2. Interval-Box Intersection & Clamping
 * ============================================================================ */

typedef struct {
    int64_t lo_q16;
    int64_t hi_q16;
} math_interval_t;

FLOW_FORCE_INL math_interval_t math_interval_make(int64_t lo_q16, int64_t hi_q16) {
    math_interval_t iv;
    iv.lo_q16 = lo_q16;
    iv.hi_q16 = hi_q16;
    return iv;
}

FLOW_FORCE_INL math_interval_t math_interval_intersect(math_interval_t a, math_interval_t b) {
    math_interval_t out;
    out.lo_q16 = math_max_i64(a.lo_q16, b.lo_q16);
    out.hi_q16 = math_min_i64(a.hi_q16, b.hi_q16);
    return out;
}

FLOW_FORCE_INL bool math_interval_empty(math_interval_t iv) {
    return iv.lo_q16 > iv.hi_q16;
}

FLOW_FORCE_INL int64_t math_interval_width(math_interval_t iv) {
    return math_sat_sub_i64(iv.hi_q16, iv.lo_q16);
}

FLOW_INL void math_box_clamp_nd(int64_t *x_q16, const int64_t *lo_q16, const int64_t *hi_q16,
                                uint32_t n) {
    if (!x_q16 || !lo_q16 || !hi_q16) return;
    for (uint32_t i = 0U; i < n; ++i) {
        x_q16[i] = math_clamp_i64(x_q16[i], lo_q16[i], hi_q16[i]);
    }
}

/* ============================================================================
 * 3. Exact Pure-GPR 2D Active-Set KKT Cramer QP Solver (ax*x + ay*y >= b)
 * ============================================================================ */

typedef struct {
    int64_t ax_q16;
    int64_t ay_q16;
    int64_t b_q16;
} math_halfspace2d_t;

FLOW_FORCE_INL math_halfspace2d_t math_halfspace2d_make(int64_t ax_q16, int64_t ay_q16,
                                                        int64_t b_q16) {
    math_halfspace2d_t h;
    h.ax_q16 = ax_q16;
    h.ay_q16 = ay_q16;
    h.b_q16  = b_q16;
    return h;
}

FLOW_INL void math_halfspace2d_append_box(math_halfspace2d_t *hs, uint32_t *m, uint32_t cap,
                                          int64_t x_lo, int64_t x_hi,
                                          int64_t y_lo, int64_t y_hi) {
    if (!hs || !m || (*m + 4U) > cap) return;
    uint32_t idx = *m;
    hs[idx++]    = math_halfspace2d_make(MATH_POLY_Q16_ONE, 0, x_lo);
    hs[idx++]    = math_halfspace2d_make(-MATH_POLY_Q16_ONE, 0, math_sat_neg_i64(x_hi));
    hs[idx++]    = math_halfspace2d_make(0, MATH_POLY_Q16_ONE, y_lo);
    hs[idx++]    = math_halfspace2d_make(0, -MATH_POLY_Q16_ONE, math_sat_neg_i64(y_hi));
    *m           = idx;
}

FLOW_INL bool math_qp2d_feasible_all(const math_halfspace2d_t *hs, uint32_t m,
                                     int64_t x, int64_t y, int64_t tol_q16) {
    if (m > 0U && !hs) return false;
    for (uint32_t k = 0U; k < m; ++k) {
        int64_t dot = math_sat_add_i64(math_mul_q16(hs[k].ax_q16, x),
                                       math_mul_q16(hs[k].ay_q16, y));
        if (dot < math_sat_sub_i64(hs[k].b_q16, tol_q16)) {
            return false;
        }
    }
    return true;
}

FLOW_INL int64_t math_halfspace2d_min_margin(const math_halfspace2d_t *hs, uint32_t m,
                                             int64_t x, int64_t y) {
    int64_t min_margin = FLOW_MAX_Q16;
    if (m > 0U && !hs) return min_margin;
    for (uint32_t j = 0U; j < m; ++j) {
        int64_t dot = math_sat_add_i64(math_mul_q16(hs[j].ax_q16, x),
                                       math_mul_q16(hs[j].ay_q16, y));
        int64_t marg = math_sat_sub_i64(dot, hs[j].b_q16);
        if (marg < min_margin) {
            min_margin = marg;
        }
    }
    return min_margin;
}

FLOW_FORCE_INL void math__qp2d_consider_cand(const math_halfspace2d_t *hs, uint32_t m,
                                             int64_t x_nom, int64_t y_nom, int64_t tol_q16,
                                             int64_t cx, int64_t cy, bool *found,
                                             flow_u128 *best_d2, int64_t *best_x,
                                             int64_t *best_y) {
    if (math_qp2d_feasible_all(hs, m, cx, cy, tol_q16)) {
        int64_t dx   = math_sat_sub_i64(cx, x_nom);
        int64_t dy   = math_sat_sub_i64(cy, y_nom);
        flow_u128 d2 = (flow_u128)((flow_i128)dx * (flow_i128)dx) +
                       (flow_u128)((flow_i128)dy * (flow_i128)dy);
        if (!(*found) || d2 < *best_d2) {
            *found   = true;
            *best_d2 = d2;
            *best_x  = cx;
            *best_y  = cy;
        }
    }
}

FLOW_INL bool math_qp2d_solve_ring0(const math_halfspace2d_t *hs, uint32_t m,
                                    int64_t x_nom, int64_t y_nom, int64_t tol_q16,
                                    int64_t *x_out, int64_t *y_out, uint32_t *checks_out) {
    if (!x_out || !y_out || (m > 0U && !hs)) return false;
    uint32_t checks = 1U;
    if (math_qp2d_feasible_all(hs, m, x_nom, y_nom, tol_q16)) {
        *x_out = x_nom;
        *y_out = y_nom;
        if (checks_out) *checks_out = checks;
        return true;
    }

    bool found        = false;
    flow_u128 best_d2 = ((flow_u128)UINT64_C(0xFFFFFFFFFFFFFFFF)) << 60U;
    int64_t best_x    = 0;
    int64_t best_y    = 0;

    /* 1-active constraint orthogonal projections */
    for (uint32_t i = 0U; i < m; ++i) {
        int64_t dot  = math_sat_add_i64(math_mul_q16(hs[i].ax_q16, x_nom),
                                        math_mul_q16(hs[i].ay_q16, y_nom));
        int64_t viol = math_sat_sub_i64(math_sat_add_i64(hs[i].b_q16, INT64_C(16)), dot);
        if (viol <= 0) continue;
        int64_t n2 = math_sat_add_i64(math_mul_q16(hs[i].ax_q16, hs[i].ax_q16),
                                      math_mul_q16(hs[i].ay_q16, hs[i].ay_q16));
        if (n2 <= INT64_C(16)) continue;
        int64_t step = math_div_q16(viol, n2, FLOW_MAX_Q16);
        int64_t cx   = math_sat_add_i64(x_nom, math_mul_q16(step, hs[i].ax_q16));
        int64_t cy   = math_sat_add_i64(y_nom, math_mul_q16(step, hs[i].ay_q16));
        checks += 1U;
        math__qp2d_consider_cand(hs, m, x_nom, y_nom, tol_q16, cx, cy, &found, &best_d2,
                                 &best_x, &best_y);
    }

    /* 2-active constraint vertex intersections via exact 128-bit Cramer's rule */
    for (uint32_t i = 0U; i < m; ++i) {
        for (uint32_t j = i + 1U; j < m; ++j) {
            flow_i128 det = (flow_i128)hs[i].ax_q16 * (flow_i128)hs[j].ay_q16 -
                            (flow_i128)hs[i].ay_q16 * (flow_i128)hs[j].ax_q16;
            flow_u128 adet = flow_abs_i128(det);
            if (adet < MATH_QP2D_CRAMER_DET_MIN || adet > MATH_QP2D_CRAMER_DET_MAX) {
                continue;
            }
            flow_i128 nx_q32 = (flow_i128)hs[i].b_q16 * (flow_i128)hs[j].ay_q16 -
                               (flow_i128)hs[i].ay_q16 * (flow_i128)hs[j].b_q16;
            flow_i128 ny_q32 = (flow_i128)hs[i].ax_q16 * (flow_i128)hs[j].b_q16 -
                               (flow_i128)hs[i].b_q16 * (flow_i128)hs[j].ax_q16;
            int64_t cx = flow_sym_div128_clamped(flow_shl_i128(nx_q32, 16U), det, FLOW_MAX_Q16);
            int64_t cy = flow_sym_div128_clamped(flow_shl_i128(ny_q32, 16U), det, FLOW_MAX_Q16);
            checks += 1U;
            math__qp2d_consider_cand(hs, m, x_nom, y_nom, tol_q16, cx, cy, &found, &best_d2,
                                     &best_x, &best_y);
        }
    }

    if (checks_out) *checks_out = checks;
    if (found) {
        *x_out = best_x;
        *y_out = best_y;
    }
    return found;
}

#ifdef __cplusplus
}
#endif

#endif /* MATH_POLYTOPE_RING0_H */
