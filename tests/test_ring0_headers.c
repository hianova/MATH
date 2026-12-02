/* SPDX-License-Identifier: MIT */
#include <stdio.h>

#include "math_field_ring0.h"
#include "math_polytope_ring0.h"
#include "math_solver_ring0.h"

int main(void) {
    int fails = 0;

    /* 1. math_polytope_ring0.h checks */
    if (math_sat_add_i64(INT64_MAX, 10) != INT64_MAX ||
        math_sat_sub_i64(INT64_MIN + 1, 10) != INT64_MIN + 1) {
        fprintf(stderr, "FAIL polytope sat arith\n");
        fails++;
    }
    math_interval_t iv = math_interval_intersect(math_interval_make(10, 50),
                                                 math_interval_make(30, 80));
    if (math_interval_empty(iv) || iv.lo_q16 != 30 || math_interval_width(iv) != 20) {
        fprintf(stderr, "FAIL polytope interval intersect\n");
        fails++;
    }
    math_halfspace2d_t hs[4];
    uint32_t m = 0U;
    math_halfspace2d_append_box(hs, &m, 4U, 0, MATH_POLY_Q16_ONE, 0, MATH_POLY_Q16_ONE);
    int64_t x_out = 0;
    int64_t y_out = 0;
    uint32_t checks = 0U;
    if (m != 4U ||
        !math_qp2d_solve_ring0(hs, m, 2 * MATH_POLY_Q16_ONE, -MATH_POLY_Q16_ONE,
                               MATH_QP2D_DEFAULT_TOL_Q16, &x_out, &y_out, &checks) ||
        x_out != MATH_POLY_Q16_ONE || y_out != 0) {
        fprintf(stderr, "FAIL polytope qp2d solve\n");
        fails++;
    }

    /* 2. math_field_ring0.h checks */
    if (math_field_rgb_to_y(255U, 255U, 255U) != UINT8_C(255) ||
        math_field_rgb_to_y(0U, 0U, 0U) != UINT8_C(0)) {
        fprintf(stderr, "FAIL field rgb_to_y\n");
        fails++;
    }
    if (math_field_udiv_q16(3U, 2U) != UINT32_C(98304) || math_field_isqrt_u64(625U) != 25U) {
        fprintf(stderr, "FAIL field udiv_q16/isqrt\n");
        fails++;
    }
    uint32_t hx = 0U;
    uint32_t hy = 0U;
    math_field_hilbert_d2xy(4U, 0U, &hx, &hy);
    if (hx != 0U || hy != 0U) {
        fprintf(stderr, "FAIL field hilbert\n");
        fails++;
    }
    if (math_field_fusion_score_q16(MATH_FIELD_Q16_ONE, MATH_FIELD_Q16_ONE, 100, 200) != 300) {
        fprintf(stderr, "FAIL field fusion_score_q16\n");
        fails++;
    }

    /* 3. math_solver_ring0.h checks */
    math_r0_u128 q128 = 0U;
    math_r0_u128 r128 = 0U;
    math_r0_udivmod_u128((math_r0_u128)1000003U, (math_r0_u128)97U, &q128, &r128);
    if (q128 != (math_r0_u128)10309U || r128 != (math_r0_u128)30U) {
        fprintf(stderr, "FAIL solver udivmod_u128\n");
        fails++;
    }
    if (math_r0_isqrt_u128((math_r0_u128)10000U, true) != UINT64_C(100) ||
        math_r0_q_mul_u64(UINT64_C(65536), UINT64_C(98304), 16U) != UINT64_C(98304)) {
        fprintf(stderr, "FAIL solver isqrt/q_mul\n");
        fails++;
    }
    const int64_t va[3] = {1, 2, 3};
    const int64_t vb[3] = {4, -5, 6};
    if (math_r0_vec3_dot_i128(va, vb) != (math_r0_i128)12) {
        fprintf(stderr, "FAIL solver vec3_dot\n");
        fails++;
    }
    uint8_t buf[8] = {0};
    size_t off = 0U;
    if (math_r0_slice_table(buf, sizeof(buf), &off, 2U, 4U) != buf || off != 8U ||
        math_r0_slice_table(buf, sizeof(buf), &off, 1U, 1U) != NULL) {
        fprintf(stderr, "FAIL solver slice_table\n");
        fails++;
    }

    printf("[test_ring0_headers] polytope+field+solver C17 unit checks PASS | fails=%d\n", fails);
    return (fails == 0) ? 0 : 1;
}
