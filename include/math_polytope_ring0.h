/* SPDX-License-Identifier: MIT */
#ifndef MATH_POLYTOPE_RING0_H
#define MATH_POLYTOPE_RING0_H

/* ============================================================================
 * MATH_POLYTOPE_RING0 — Shared Layer-0.5 Pure-GPR Q16.16 Polytope & 2D-QP Math
 * ============================================================================
 * Header-only freestanding Ring-0 C17 / C++20 substrate for optimization & control:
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

/* ============================================================================
 * 4. Pure-GPR Q16.16 Euclidean Positioned-Tensor Geometry
 *    (Monotone-Chain Hull, Mean Width, Gromov-3, 128-bit CAT(0), Tensor Order)
 * ============================================================================ */

#define MATH_POLY_MAX_COORD_Q16    FLOW_MAX_J0_Q16
#define MATH_POLY_MAX_DIST2_U128   (((flow_u128)UINT64_C(1)) << 125U)
#define MATH_POLY_CAT0_D2_CAP      (((flow_u128)UINT64_C(1)) << 124U)
#define MATH_POLY_INV_PI_Q48       UINT64_C(0x517CC1B72722)
#define MATH_HULL2D_SCRATCH_CAP(n) ((uint32_t)(3U * (uint32_t)(n)))

typedef struct {
    int64_t x_q16;
    int64_t y_q16;
} math_pt2d_q16_t;

typedef struct {
    int64_t d_ab_q16;
    int64_t d_bc_q16;
    int64_t d_ca_q16;
    int64_t theta_a_q16;
    int64_t theta_b_q16;
    int64_t theta_c_q16;
    int64_t semiperim_q16;
    bool triangle_ok;
} math_gromov3_q16_t;

FLOW_FORCE_INL math_pt2d_q16_t math_pt2d_make(int64_t x_q16, int64_t y_q16) {
    math_pt2d_q16_t pt;
    pt.x_q16 = x_q16;
    pt.y_q16 = y_q16;
    return pt;
}

FLOW_FORCE_INL flow_i128 math_pt2d_cross_i128(math_pt2d_q16_t o, math_pt2d_q16_t a,
                                              math_pt2d_q16_t b) {
    int64_t ox    = flow_clamp_sym(o.x_q16, MATH_POLY_MAX_COORD_Q16);
    int64_t oy    = flow_clamp_sym(o.y_q16, MATH_POLY_MAX_COORD_Q16);
    int64_t ax    = flow_clamp_sym(a.x_q16, MATH_POLY_MAX_COORD_Q16);
    int64_t ay    = flow_clamp_sym(a.y_q16, MATH_POLY_MAX_COORD_Q16);
    int64_t bx    = flow_clamp_sym(b.x_q16, MATH_POLY_MAX_COORD_Q16);
    int64_t by    = flow_clamp_sym(b.y_q16, MATH_POLY_MAX_COORD_Q16);
    flow_i128 dx1 = (flow_i128)ax - (flow_i128)ox;
    flow_i128 dy1 = (flow_i128)ay - (flow_i128)oy;
    flow_i128 dx2 = (flow_i128)bx - (flow_i128)ox;
    flow_i128 dy2 = (flow_i128)by - (flow_i128)oy;
    return (dx1 * dy2) - (dy1 * dx2);
}

FLOW_FORCE_INL flow_u128 math_pt2d_dist2_q32(math_pt2d_q16_t a, math_pt2d_q16_t b) {
    int64_t ax    = flow_clamp_sym(a.x_q16, MATH_POLY_MAX_COORD_Q16);
    int64_t ay    = flow_clamp_sym(a.y_q16, MATH_POLY_MAX_COORD_Q16);
    int64_t bx    = flow_clamp_sym(b.x_q16, MATH_POLY_MAX_COORD_Q16);
    int64_t by    = flow_clamp_sym(b.y_q16, MATH_POLY_MAX_COORD_Q16);
    flow_u128 adx = flow_abs_i128((flow_i128)ax - (flow_i128)bx);
    flow_u128 ady = flow_abs_i128((flow_i128)ay - (flow_i128)by);
    return (adx * adx) + (ady * ady);
}

FLOW_FORCE_INL int64_t math_pt2d_dist_q16(math_pt2d_q16_t a, math_pt2d_q16_t b) {
    flow_u128 d2 = math_pt2d_dist2_q32(a, b);
    if (d2 <= (flow_u128)UINT64_MAX) {
        return math_sqrt_q16((uint64_t)d2);
    }
    return (int64_t)flow_isqrt_round_u128(d2);
}

FLOW_INL flow_u128 math_ptkd_dist2_q32(const int64_t *a_q16, const int64_t *b_q16, uint32_t dim) {
    if (!a_q16 || !b_q16 || dim == 0U) return (flow_u128)0ULL;
    flow_u128 acc = (flow_u128)0ULL;
    for (uint32_t i = 0U; i < dim; ++i) {
        int64_t ai     = flow_clamp_sym(a_q16[i], MATH_POLY_MAX_COORD_Q16);
        int64_t bi     = flow_clamp_sym(b_q16[i], MATH_POLY_MAX_COORD_Q16);
        flow_u128 ad   = flow_abs_i128((flow_i128)ai - (flow_i128)bi);
        flow_u128 term = ad * ad;
        if (term > (MATH_POLY_MAX_DIST2_U128 - acc)) {
            return MATH_POLY_MAX_DIST2_U128;
        }
        acc += term;
    }
    return acc;
}

FLOW_INL int64_t math_ptkd_dist_q16(const int64_t *a_q16, const int64_t *b_q16, uint32_t dim) {
    flow_u128 d2 = math_ptkd_dist2_q32(a_q16, b_q16, dim);
    if (d2 <= (flow_u128)UINT64_MAX) {
        return math_sqrt_q16((uint64_t)d2);
    }
    return (int64_t)flow_isqrt_round_u128(d2);
}

FLOW_FORCE_INL math_pt2d_q16_t math_pt2d_midpoint_q16(math_pt2d_q16_t a, math_pt2d_q16_t b) {
    flow_i128 sx = (flow_i128)a.x_q16 + (flow_i128)b.x_q16;
    flow_i128 sy = (flow_i128)a.y_q16 + (flow_i128)b.y_q16;
    return math_pt2d_make(flow_sym_shr_i128(sx, 1U), flow_sym_shr_i128(sy, 1U));
}

FLOW_FORCE_INL bool math__pt2d_lt(math_pt2d_q16_t a, math_pt2d_q16_t b) {
    return (a.x_q16 < b.x_q16) || ((a.x_q16 == b.x_q16) && (a.y_q16 < b.y_q16));
}

FLOW_INL void math__pt2d_sift_down(math_pt2d_q16_t *arr, uint32_t start, uint32_t end) {
    uint32_t root = start;
    for (;;) {
        uint64_t child64 = ((uint64_t)root << 1U) + UINT64_C(1);
        if (child64 >= (uint64_t)end) break;
        uint32_t child    = (uint32_t)child64;
        uint32_t swap_idx = root;
        if (math__pt2d_lt(arr[swap_idx], arr[child])) {
            swap_idx = child;
        }
        if ((child + 1U) < end && math__pt2d_lt(arr[swap_idx], arr[child + 1U])) {
            swap_idx = child + 1U;
        }
        if (swap_idx == root) break;
        math_pt2d_q16_t tmp = arr[root];
        arr[root]           = arr[swap_idx];
        arr[swap_idx]       = tmp;
        root                = swap_idx;
    }
}

FLOW_INL void math__pt2d_heapsort(math_pt2d_q16_t *arr, uint32_t n) {
    if (n < 2U) return;
    for (uint32_t s = n >> 1U; s > 0U; --s) {
        math__pt2d_sift_down(arr, s - 1U, n);
    }
    for (uint32_t end = n; end > 1U; --end) {
        math_pt2d_q16_t tmp = arr[end - 1U];
        arr[end - 1U]       = arr[0];
        arr[0]              = tmp;
        math__pt2d_sift_down(arr, 0U, end - 1U);
    }
}

/* Andrew's monotone-chain 2D convex hull over Q16.16 points (no heap, caller scratch >= 3*n). */
FLOW_INL bool math_convex_hull_2d_q16(const math_pt2d_q16_t *pts, uint32_t n,
                                      math_pt2d_q16_t *hull_out, uint32_t hull_cap,
                                      uint32_t *hull_len_out, math_pt2d_q16_t *scratch,
                                      uint32_t scratch_cap) {
    if (hull_len_out) *hull_len_out = 0U;
    if (n == 0U) return true;
    if (!pts || !hull_out || !hull_len_out || !scratch) return false;
    if ((uint64_t)scratch_cap < (UINT64_C(3) * (uint64_t)n)) return false;

    math_pt2d_q16_t *sorted = scratch;
    math_pt2d_q16_t *work   = scratch + n;
    for (uint32_t i = 0U; i < n; ++i) {
        sorted[i] = pts[i];
    }
    math__pt2d_heapsort(sorted, n);

    uint32_t m = 0U;
    for (uint32_t i = 0U; i < n; ++i) {
        if (m == 0U || sorted[i].x_q16 != sorted[m - 1U].x_q16 ||
            sorted[i].y_q16 != sorted[m - 1U].y_q16) {
            sorted[m++] = sorted[i];
        }
    }

    uint32_t hull_len = 0U;
    if (m <= 2U) {
        for (uint32_t i = 0U; i < m; ++i) {
            work[i] = sorted[i];
        }
        hull_len = m;
    } else {
        uint32_t k = 0U;
        for (uint32_t i = 0U; i < m; ++i) {
            while (k >= 2U && math_pt2d_cross_i128(work[k - 2U], work[k - 1U], sorted[i]) <= 0) {
                k--;
            }
            work[k++] = sorted[i];
        }
        uint32_t t = k + 1U;
        for (uint32_t idx = m - 1U; idx > 0U; --idx) {
            uint32_t i = idx - 1U;
            while (k >= t && math_pt2d_cross_i128(work[k - 2U], work[k - 1U], sorted[i]) <= 0) {
                k--;
            }
            work[k++] = sorted[i];
        }
        hull_len = (k > 1U) ? (k - 1U) : k;
    }

    *hull_len_out = hull_len;
    if (hull_len > hull_cap) return false;
    for (uint32_t i = 0U; i < hull_len; ++i) {
        hull_out[i] = work[i];
    }
    return true;
}

FLOW_INL int64_t math_hull2d_perimeter_q16(const math_pt2d_q16_t *hull, uint32_t hull_len) {
    if (!hull || hull_len <= 1U) return 0;
    int64_t perim = 0;
    for (uint32_t i = 0U; i < hull_len; ++i) {
        uint32_t next = (i + 1U < hull_len) ? (i + 1U) : 0U;
        perim         = math_sat_add_i64(perim, math_pt2d_dist_q16(hull[i], hull[next]));
    }
    return perim;
}

FLOW_FORCE_INL int64_t math_mean_width_from_perimeter_q16(int64_t perim_q16) {
    if (perim_q16 <= 0) return 0;
    flow_u128 prod    = (flow_u128)(uint64_t)perim_q16 * (flow_u128)MATH_POLY_INV_PI_Q48;
    flow_u128 rounded = (prod + ((flow_u128)UINT64_C(1) << 47U)) >> 48U;
    return (rounded > (flow_u128)INT64_MAX) ? INT64_MAX : (int64_t)(uint64_t)rounded;
}

FLOW_INL int64_t math_hull2d_mean_width_q16(const math_pt2d_q16_t *pts, uint32_t n,
                                            math_pt2d_q16_t *scratch, uint32_t scratch_cap,
                                            uint32_t *hull_len_out, int64_t *perim_out_q16) {
    if (hull_len_out) *hull_len_out = 0U;
    if (perim_out_q16) *perim_out_q16 = 0;
    uint32_t hull_len = 0U;
    if (!pts || !scratch || n == 0U || !math_convex_hull_2d_q16(pts, n, scratch, n, &hull_len,
                                                                scratch, scratch_cap)) {
        return 0;
    }
    int64_t perim = math_hull2d_perimeter_q16(scratch, hull_len);
    if (hull_len_out) *hull_len_out = hull_len;
    if (perim_out_q16) *perim_out_q16 = perim;
    return math_mean_width_from_perimeter_q16(perim);
}

FLOW_FORCE_INL int64_t math__half_i128_clamped(flow_i128 v) {
    flow_u128 av     = flow_abs_i128(v);
    flow_u128 mag128 = (av + (flow_u128)UINT64_C(1)) >> 1U;
    uint64_t cap     = (uint64_t)INT64_MAX;
    uint64_t mag     = (mag128 > (flow_u128)cap) ? cap : (uint64_t)mag128;
    int64_t smag     = (int64_t)mag;
    return flow_sel_i64(flow_neg_i128(v), -smag, smag);
}

FLOW_INL bool math_gromov3_from_dists_q16(int64_t d_ab_q16, int64_t d_bc_q16, int64_t d_ca_q16,
                                          math_gromov3_q16_t *out) {
    if (!out) return false;
    flow_i128 dab     = (flow_i128)d_ab_q16;
    flow_i128 dbc     = (flow_i128)d_bc_q16;
    flow_i128 dca     = (flow_i128)d_ca_q16;
    flow_i128 sa      = dab + dca - dbc;
    flow_i128 sb      = dab + dbc - dca;
    flow_i128 sc      = dbc + dca - dab;
    flow_i128 sp      = dab + dbc + dca;
    out->d_ab_q16     = d_ab_q16;
    out->d_bc_q16     = d_bc_q16;
    out->d_ca_q16     = d_ca_q16;
    out->theta_a_q16  = math__half_i128_clamped(sa);
    out->theta_b_q16  = math__half_i128_clamped(sb);
    out->theta_c_q16  = math__half_i128_clamped(sc);
    out->semiperim_q16 = math__half_i128_clamped(sp);
    out->triangle_ok = (d_ab_q16 >= 0) && (d_bc_q16 >= 0) && (d_ca_q16 >= 0) &&
                       (sa >= 0) && (sb >= 0) && (sc >= 0);
    return out->triangle_ok;
}

FLOW_INL bool math_gromov3_2d_q16(math_pt2d_q16_t a, math_pt2d_q16_t b, math_pt2d_q16_t c,
                                  math_gromov3_q16_t *out) {
    return math_gromov3_from_dists_q16(math_pt2d_dist_q16(a, b), math_pt2d_dist_q16(b, c),
                                       math_pt2d_dist_q16(c, a), out);
}

FLOW_INL bool math_gromov3_nd_q16(const int64_t *a_q16, const int64_t *b_q16, const int64_t *c_q16,
                                  uint32_t dim, math_gromov3_q16_t *out) {
    if (!a_q16 || !b_q16 || !c_q16 || dim == 0U) return false;
    return math_gromov3_from_dists_q16(math_ptkd_dist_q16(a_q16, b_q16, dim),
                                       math_ptkd_dist_q16(b_q16, c_q16, dim),
                                       math_ptkd_dist_q16(c_q16, a_q16, dim), out);
}

FLOW_INL int64_t math_gromov3_weighted_price_q16(const math_gromov3_q16_t *g, int64_t w_a_q16,
                                                 int64_t w_b_q16, int64_t w_c_q16,
                                                 int64_t norm_q16, int64_t cap_q16) {
    if (!g || !g->triangle_ok || norm_q16 <= 0 || cap_q16 <= 0) return 0;
    int64_t ta       = flow_clamp_sym(g->theta_a_q16, MATH_POLY_MAX_COORD_Q16);
    int64_t tb       = flow_clamp_sym(g->theta_b_q16, MATH_POLY_MAX_COORD_Q16);
    int64_t tc       = flow_clamp_sym(g->theta_c_q16, MATH_POLY_MAX_COORD_Q16);
    int64_t wa       = flow_clamp_sym(w_a_q16, MATH_POLY_MAX_COORD_Q16);
    int64_t wb       = flow_clamp_sym(w_b_q16, MATH_POLY_MAX_COORD_Q16);
    int64_t wc       = flow_clamp_sym(w_c_q16, MATH_POLY_MAX_COORD_Q16);
    flow_i128 num_q32 = ((flow_i128)ta * (flow_i128)wa) + ((flow_i128)tb * (flow_i128)wb) +
                        ((flow_i128)tc * (flow_i128)wc);
    return flow_sym_div128_clamped(num_q32, (flow_i128)norm_q16, cap_q16);
}

/* Exact 128-bit CAT(0) CN parallelogram check: 4*d(x,m)^2 + d(y,z)^2 <= 2*d(x,y)^2 + 2*d(x,z)^2 */
FLOW_FORCE_INL bool math_cat0_parallelogram_d2_ok(flow_u128 d2_xm, flow_u128 d2_xy, flow_u128 d2_xz,
                                                  flow_u128 d2_yz, flow_i128 *slack_out) {
    if (d2_xm > MATH_POLY_CAT0_D2_CAP || d2_xy > MATH_POLY_CAT0_D2_CAP ||
        d2_xz > MATH_POLY_CAT0_D2_CAP || d2_yz > MATH_POLY_CAT0_D2_CAP) {
        if (slack_out) *slack_out = (flow_i128)0;
        return false;
    }
    flow_u128 lhs = (d2_xm << 2U) + d2_yz;
    flow_u128 rhs = (d2_xy << 1U) + (d2_xz << 1U);
    if (slack_out) {
        *slack_out = (flow_i128)rhs - (flow_i128)lhs;
    }
    return lhs <= rhs;
}

FLOW_INL bool math_cat0_parallelogram_2d_q16(math_pt2d_q16_t x, math_pt2d_q16_t y,
                                             math_pt2d_q16_t z, math_pt2d_q16_t m,
                                             flow_i128 *slack_out) {
    return math_cat0_parallelogram_d2_ok(math_pt2d_dist2_q32(x, m), math_pt2d_dist2_q32(x, y),
                                         math_pt2d_dist2_q32(x, z), math_pt2d_dist2_q32(y, z),
                                         slack_out);
}

FLOW_INL bool math_cat0_parallelogram_nd_q16(const int64_t *x_q16, const int64_t *y_q16,
                                             const int64_t *z_q16, const int64_t *m_q16,
                                             uint32_t dim, flow_i128 *slack_out) {
    if (!x_q16 || !y_q16 || !z_q16 || !m_q16 || dim == 0U) {
        if (slack_out) *slack_out = (flow_i128)0;
        return false;
    }
    return math_cat0_parallelogram_d2_ok(
        math_ptkd_dist2_q32(x_q16, m_q16, dim), math_ptkd_dist2_q32(x_q16, y_q16, dim),
        math_ptkd_dist2_q32(x_q16, z_q16, dim), math_ptkd_dist2_q32(y_q16, z_q16, dim), slack_out);
}

/* Tensor additivity / subadditivity / multiplicativity / monotonicity verification helpers */
FLOW_FORCE_INL bool math_tensor_additivity_q16_ok(int64_t val_sum_q16, int64_t val_a_q16,
                                                  int64_t val_b_q16, int64_t tol_q16) {
    if (tol_q16 < 0) return false;
    flow_i128 diff = (flow_i128)val_sum_q16 - ((flow_i128)val_a_q16 + (flow_i128)val_b_q16);
    return flow_abs_i128(diff) <= (flow_u128)(uint64_t)tol_q16;
}

FLOW_FORCE_INL bool math_tensor_subadditivity_q16_ok(int64_t val_union_q16, int64_t val_a_q16,
                                                     int64_t val_b_q16, int64_t tol_q16) {
    if (tol_q16 < 0) return false;
    return (flow_i128)val_union_q16 <=
           ((flow_i128)val_a_q16 + (flow_i128)val_b_q16 + (flow_i128)tol_q16);
}

FLOW_FORCE_INL bool math_tensor_multiplicativity_q16_ok(int64_t val_prod_q16, int64_t val_a_q16,
                                                        int64_t val_b_q16, int64_t tol_q16) {
    if (tol_q16 < 0) return false;
    flow_i128 lhs    = flow_shl_i128((flow_i128)val_prod_q16, 16U);
    flow_i128 rhs    = (flow_i128)val_a_q16 * (flow_i128)val_b_q16;
    flow_u128 tol_32 = (flow_u128)(uint64_t)tol_q16 << 16U;
    return flow_abs_i128(lhs - rhs) <= tol_32;
}

FLOW_INL bool math_tensor_monotone_vec_q16_ok(const int64_t *a_q16, const int64_t *b_q16,
                                              uint32_t n, int64_t tol_q16) {
    if (tol_q16 < 0 || (n > 0U && (!a_q16 || !b_q16))) return false;
    for (uint32_t i = 0U; i < n; ++i) {
        if ((flow_i128)a_q16[i] > ((flow_i128)b_q16[i] + (flow_i128)tol_q16)) {
            return false;
        }
    }
    return true;
}

FLOW_INL bool math_pt2d_in_ccw_hull(const math_pt2d_q16_t *hull, uint32_t hull_len,
                                    math_pt2d_q16_t p) {
    if (!hull || hull_len == 0U) return false;
    if (hull_len == 1U) {
        return (p.x_q16 == hull[0].x_q16) && (p.y_q16 == hull[0].y_q16);
    }
    if (hull_len == 2U) {
        if (math_pt2d_cross_i128(hull[0], hull[1], p) != (flow_i128)0) return false;
        int64_t min_x = math_min_i64(hull[0].x_q16, hull[1].x_q16);
        int64_t max_x = math_max_i64(hull[0].x_q16, hull[1].x_q16);
        int64_t min_y = math_min_i64(hull[0].y_q16, hull[1].y_q16);
        int64_t max_y = math_max_i64(hull[0].y_q16, hull[1].y_q16);
        return (p.x_q16 >= min_x) && (p.x_q16 <= max_x) && (p.y_q16 >= min_y) &&
               (p.y_q16 <= max_y);
    }
    for (uint32_t i = 0U; i < hull_len; ++i) {
        uint32_t next = (i + 1U < hull_len) ? (i + 1U) : 0U;
        if (math_pt2d_cross_i128(hull[i], hull[next], p) < (flow_i128)0) {
            return false;
        }
    }
    return true;
}

FLOW_INL bool math_hull2d_monotone_ok(const math_pt2d_q16_t *inner_hull, uint32_t inner_len,
                                      const math_pt2d_q16_t *outer_hull, uint32_t outer_len,
                                      int64_t tol_q16) {
    if (tol_q16 < 0) return false;
    if (inner_len == 0U) return true;
    if (!inner_hull || !outer_hull || outer_len == 0U) return false;
    for (uint32_t i = 0U; i < inner_len; ++i) {
        if (!math_pt2d_in_ccw_hull(outer_hull, outer_len, inner_hull[i])) {
            return false;
        }
    }
    int64_t p_in  = math_hull2d_perimeter_q16(inner_hull, inner_len);
    int64_t p_out = math_hull2d_perimeter_q16(outer_hull, outer_len);
    int64_t w_in  = math_mean_width_from_perimeter_q16(p_in);
    int64_t w_out = math_mean_width_from_perimeter_q16(p_out);
    return ((flow_i128)p_in <= ((flow_i128)p_out + (flow_i128)tol_q16)) &&
           ((flow_i128)w_in <= ((flow_i128)w_out + (flow_i128)tol_q16));
}

#ifdef __cplusplus
}
#endif

#endif /* MATH_POLYTOPE_RING0_H */
