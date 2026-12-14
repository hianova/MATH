/* SPDX-License-Identifier: MIT */
#include <stdio.h>
#include <time.h>

#include "math_cegar_ring0.h"
#include "math_field_ring0.h"
#include "math_polytope_ring0.h"
#include "math_solver_ring0.h"

static int test_polytope_etg_geometry(void) {
    int fails = 0;
    const int64_t Q = MATH_POLY_Q16_ONE;

    /* 1a. Unit square + interior + duplicate vertices */
    math_pt2d_q16_t sq_pts[8] = {
        math_pt2d_make(Q, Q),
        math_pt2d_make(0, 0),
        math_pt2d_make(Q / 2, Q / 2),
        math_pt2d_make(Q, 0),
        math_pt2d_make(0, Q),
        math_pt2d_make(0, 0),
        math_pt2d_make(Q / 4, (3 * Q) / 4),
        math_pt2d_make(Q, Q),
    };
    math_pt2d_q16_t sq_hull[8];
    math_pt2d_q16_t scratch[24];
    uint32_t hlen = 0U;
    uint32_t tmp_hlen = 0U;
    if (!math_convex_hull_2d_q16(sq_pts, 8U, sq_hull, 8U, &hlen, scratch, 24U) || hlen != 4U) {
        fprintf(stderr, "FAIL etg unit square hull len=%u\n", hlen);
        fails++;
    } else {
        if (sq_hull[0].x_q16 != 0 || sq_hull[0].y_q16 != 0 || sq_hull[1].x_q16 != Q ||
            sq_hull[1].y_q16 != 0 || sq_hull[2].x_q16 != Q || sq_hull[2].y_q16 != Q ||
            sq_hull[3].x_q16 != 0 || sq_hull[3].y_q16 != Q) {
            fprintf(stderr, "FAIL etg unit square CCW order\n");
            fails++;
        }
    }
    int64_t sq_perim = 0;
    uint32_t sq_hlen = 0U;
    int64_t sq_mw = math_hull2d_mean_width_q16(sq_pts, 8U, scratch, 24U, &sq_hlen, &sq_perim);
    if (sq_hlen != 4U || sq_perim != 4 * Q || sq_mw != INT64_C(83443)) {
        fprintf(stderr, "FAIL etg unit square mw=%lld perim=%lld\n", (long long)sq_mw,
                (long long)sq_perim);
        fails++;
    }

    /* 1b. 3-4-5 right triangle + collinear boundary + interior */
    math_pt2d_q16_t tri_pts[5] = {
        math_pt2d_make(0, 4 * Q),
        math_pt2d_make((3 * Q) / 2, 0),
        math_pt2d_make(3 * Q, 0),
        math_pt2d_make(Q, Q),
        math_pt2d_make(0, 0),
    };
    int64_t tri_perim = 0;
    uint32_t tri_hlen = 0U;
    int64_t tri_mw = math_hull2d_mean_width_q16(tri_pts, 5U, scratch, 24U, &tri_hlen, &tri_perim);
    if (tri_hlen != 3U || tri_perim != 12 * Q || tri_mw != INT64_C(250329)) {
        fprintf(stderr, "FAIL etg 3-4-5 tri hlen=%u perim=%lld mw=%lld\n", tri_hlen,
                (long long)tri_perim, (long long)tri_mw);
        fails++;
    }

    /* 1c. Collinear & degenerate hulls (4 collinear, 2 pts, 1 pt, 0 pts, cap errors) */
    math_pt2d_q16_t col_pts[4] = {
        math_pt2d_make(2 * Q, 0),
        math_pt2d_make(0, 0),
        math_pt2d_make(3 * Q, 0),
        math_pt2d_make(Q, 0),
    };
    int64_t col_perim = 0;
    uint32_t col_hlen = 0U;
    int64_t col_mw = math_hull2d_mean_width_q16(col_pts, 4U, scratch, 12U, &col_hlen, &col_perim);
    if (col_hlen != 2U || col_perim != 6 * Q || col_mw != INT64_C(125165)) {
        fprintf(stderr, "FAIL etg collinear hull hlen=%u perim=%lld mw=%lld\n", col_hlen,
                (long long)col_perim, (long long)col_mw);
        fails++;
    }
    math_pt2d_q16_t two_pts[2] = {math_pt2d_make(0, 0), math_pt2d_make(0, 2 * Q)};
    int64_t two_perim = 0;
    uint32_t two_hlen = 0U;
    int64_t two_mw = math_hull2d_mean_width_q16(two_pts, 2U, scratch, 6U, &two_hlen, &two_perim);
    if (two_hlen != 2U || two_perim != 4 * Q || two_mw != INT64_C(83443)) {
        fprintf(stderr, "FAIL etg 2-pt hull hlen=%u perim=%lld mw=%lld\n", two_hlen,
                (long long)two_perim, (long long)two_mw);
        fails++;
    }
    math_pt2d_q16_t one_pts[2] = {math_pt2d_make(5 * Q, 7 * Q), math_pt2d_make(5 * Q, 7 * Q)};
    int64_t one_perim = 1;
    uint32_t one_hlen = 0U;
    int64_t one_mw = math_hull2d_mean_width_q16(one_pts, 2U, scratch, 6U, &one_hlen, &one_perim);
    if (one_hlen != 1U || one_perim != 0 || one_mw != 0) {
        fprintf(stderr, "FAIL etg 1-pt hull\n");
        fails++;
    }
    math_pt2d_q16_t tmp_hull[8];
    if (!math_convex_hull_2d_q16(col_pts, 0U, tmp_hull, 8U, &tmp_hlen, scratch, 12U) ||
        tmp_hlen != 0U) {
        fprintf(stderr, "FAIL etg empty hull\n");
        fails++;
    }
    if (math_convex_hull_2d_q16(sq_pts, 8U, tmp_hull, 2U, &tmp_hlen, scratch, 24U) ||
        tmp_hlen != 4U ||
        math_convex_hull_2d_q16(sq_pts, 8U, tmp_hull, 8U, &tmp_hlen, scratch, 23U)) {
        fprintf(stderr, "FAIL etg capacity guard\n");
        fails++;
    }

    /* 2. 3-site Gromov-product decomposition (2D, k-D, weighted pricing, invalid triangle) */
    math_gromov3_q16_t g3;
    if (!math_gromov3_2d_q16(math_pt2d_make(0, 0), math_pt2d_make(3 * Q, 0),
                            math_pt2d_make(0, 4 * Q), &g3) ||
        !g3.triangle_ok || g3.d_ab_q16 != 3 * Q || g3.d_bc_q16 != 5 * Q || g3.d_ca_q16 != 4 * Q ||
        g3.theta_a_q16 != Q || g3.theta_b_q16 != 2 * Q || g3.theta_c_q16 != 3 * Q ||
        g3.semiperim_q16 != 6 * Q || (g3.theta_a_q16 + g3.theta_b_q16) != g3.d_ab_q16 ||
        (g3.theta_a_q16 + g3.theta_b_q16 + g3.theta_c_q16) != g3.semiperim_q16) {
        fprintf(stderr, "FAIL etg gromov3 2D 3-4-5\n");
        fails++;
    }
    const int64_t ka[4] = {0, 0, 0, 0};
    const int64_t kb[4] = {3 * Q, 0, 0, 0};
    const int64_t kc[4] = {0, 0, 4 * Q, 0};
    math_gromov3_q16_t g3k;
    if (!math_gromov3_nd_q16(ka, kb, kc, 4U, &g3k) || !g3k.triangle_ok ||
        g3k.theta_a_q16 != Q || g3k.theta_b_q16 != 2 * Q || g3k.theta_c_q16 != 3 * Q) {
        fprintf(stderr, "FAIL etg gromov3 k-D\n");
        fails++;
    }
    int64_t wp_eq = math_gromov3_weighted_price_q16(&g3, 2 * Q, 2 * Q, 2 * Q, g3.semiperim_q16,
                                                    FLOW_MAX_Q16);
    int64_t wp_w = math_gromov3_weighted_price_q16(&g3, Q, 2 * Q, 3 * Q, g3.semiperim_q16,
                                                   FLOW_MAX_Q16);
    if (wp_eq != 2 * Q || wp_w != INT64_C(152917)) {
        fprintf(stderr, "FAIL etg gromov3 weighted price eq=%lld w=%lld\n", (long long)wp_eq,
                (long long)wp_w);
        fails++;
    }
    math_gromov3_q16_t g3_bad;
    if (math_gromov3_from_dists_q16(Q, 10 * Q, 2 * Q, &g3_bad) || g3_bad.triangle_ok ||
        g3_bad.theta_a_q16 >= 0) {
        fprintf(stderr, "FAIL etg gromov3 invalid triangle\n");
        fails++;
    }

    /* 3. Exact 128-bit CAT(0) Non-Positive Curvature Parallelogram verifier */
    math_pt2d_q16_t cx = math_pt2d_make(-5 * Q, 7 * Q);
    math_pt2d_q16_t cy = math_pt2d_make(2 * Q, -4 * Q);
    math_pt2d_q16_t cz = math_pt2d_make(8 * Q, 6 * Q);
    math_pt2d_q16_t cm = math_pt2d_midpoint_q16(cy, cz);
    flow_i128 slack = -1;
    if (!math_cat0_parallelogram_2d_q16(cx, cy, cz, cm, &slack) || slack != (flow_i128)0) {
        fprintf(stderr, "FAIL etg cat0 2D Euclidean equality\n");
        fails++;
    }
    /* Large coordinates exercising full 128-bit squared distance range (2^36 * Q = 2^52) */
    const int64_t big = INT64_C(1) << 52;
    const int64_t bx[4] = {big, -big, 0, big};
    const int64_t by[4] = {0, big, 2 * big, -big};
    const int64_t bz[4] = {2 * big, -big, 0, 3 * big};
    const int64_t bm[4] = {big, 0, big, big};
    flow_i128 bslack = -1;
    if (!math_cat0_parallelogram_nd_q16(bx, by, bz, bm, 4U, &bslack) ||
        bslack != (flow_i128)0) {
        fprintf(stderr, "FAIL etg cat0 128-bit k-D Euclidean equality\n");
        fails++;
    }
    /* Negative-curvature tree tripod: d(x,m)=2, d(x,y)=4, d(x,z)=4, d(y,z)=4 -> slack > 0 */
    flow_u128 q2 = (flow_u128)(uint64_t)Q * (flow_u128)(uint64_t)Q;
    flow_i128 tree_slack = 0;
    if (!math_cat0_parallelogram_d2_ok(4U * q2, 16U * q2, 16U * q2, 16U * q2, &tree_slack) ||
        tree_slack != (flow_i128)(32U * q2)) {
        fprintf(stderr, "FAIL etg cat0 negative curvature strict inequality\n");
        fails++;
    }
    /* Positive-curvature spherical violation: d(x,m)=2, d(x,y)=2, d(x,z)=2, d(y,z)=2 -> fail */
    flow_i128 sph_slack = 0;
    if (math_cat0_parallelogram_d2_ok(4U * q2, 4U * q2, 4U * q2, 4U * q2, &sph_slack) ||
        sph_slack >= (flow_i128)0) {
        fprintf(stderr, "FAIL etg cat0 positive curvature violation check\n");
        fails++;
    }

    /* 4. Tensor additivity, subadditivity, multiplicativity, and monotonicity */
    math_pt2d_q16_t rect_b[4] = {
        math_pt2d_make(0, 0),
        math_pt2d_make(2 * Q, 0),
        math_pt2d_make(2 * Q, Q),
        math_pt2d_make(0, Q),
    };
    math_pt2d_q16_t rect_ab[4] = {
        math_pt2d_make(0, 0),
        math_pt2d_make(3 * Q, 0),
        math_pt2d_make(3 * Q, 2 * Q),
        math_pt2d_make(0, 2 * Q),
    };
    int64_t mw_b = math_hull2d_mean_width_q16(rect_b, 4U, scratch, 12U, NULL, NULL);
    int64_t mw_ab = math_hull2d_mean_width_q16(rect_ab, 4U, scratch, 12U, NULL, NULL);
    if (!math_tensor_additivity_q16_ok(mw_ab, sq_mw, mw_b, INT64_C(2)) ||
        math_tensor_additivity_q16_ok(mw_ab + Q, sq_mw, mw_b, INT64_C(2)) ||
        !math_tensor_subadditivity_q16_ok(tri_mw, sq_mw, mw_ab, INT64_C(0)) ||
        !math_tensor_multiplicativity_q16_ok(6 * Q, 2 * Q, 3 * Q, INT64_C(0)) ||
        math_tensor_multiplicativity_q16_ok(7 * Q, 2 * Q, 3 * Q, INT64_C(0))) {
        fprintf(stderr, "FAIL etg tensor additivity/subadditivity/multiplicativity\n");
        fails++;
    }
    const int64_t va[3] = {Q, 2 * Q, 3 * Q};
    const int64_t vb[3] = {Q, 3 * Q, 3 * Q};
    const int64_t vc[3] = {Q, Q, 3 * Q};
    if (!math_tensor_monotone_vec_q16_ok(va, vb, 3U, 0) ||
        math_tensor_monotone_vec_q16_ok(va, vc, 3U, 0)) {
        fprintf(stderr, "FAIL etg tensor monotone vec\n");
        fails++;
    }
    math_pt2d_q16_t inner_tri[3] = {
        math_pt2d_make(Q / 5, Q / 5),
        math_pt2d_make((4 * Q) / 5, Q / 5),
        math_pt2d_make(Q / 2, (4 * Q) / 5),
    };
    math_pt2d_q16_t outer_tri[3] = {
        math_pt2d_make(Q / 5, Q / 5),
        math_pt2d_make((3 * Q) / 2, Q / 5),
        math_pt2d_make(Q / 2, (4 * Q) / 5),
    };
    if (!math_hull2d_monotone_ok(inner_tri, 3U, sq_hull, hlen, 0) ||
        math_hull2d_monotone_ok(outer_tri, 3U, sq_hull, hlen, 0)) {
        fprintf(stderr, "FAIL etg hull2d inclusion monotonicity\n");
        fails++;
    }
    math_pt2d_q16_t seg_hull[2] = {math_pt2d_make(0, 0), math_pt2d_make(3 * Q, 0)};
    if (!math_pt2d_in_ccw_hull(seg_hull, 2U, math_pt2d_make(Q, 0)) ||
        math_pt2d_in_ccw_hull(seg_hull, 2U, math_pt2d_make(Q, Q)) ||
        math_pt2d_in_ccw_hull(seg_hull, 2U, math_pt2d_make(4 * Q, 0))) {
        fprintf(stderr, "FAIL etg 2-pt segment containment\n");
        fails++;
    }

    return fails;
}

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
    fails += test_polytope_etg_geometry();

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

    /* 4. math_cegar_ring0.h unit & 16,384-row x 64-cand benchmark checks */
    if (math_cegar_popcount_u64(UINT64_C(0)) != 0U ||
        math_cegar_popcount_u64(UINT64_C(0xFFFFFFFFFFFFFFFF)) != 64U ||
        math_cegar_popcount_u64(UINT64_C(0x0F0F0F0F5555AAAA)) != 32U) {
        fprintf(stderr, "FAIL cegar popcount\n");
        fails++;
    }
    if (!math_cegar_better_ratio(3U, 4U, 2U, 3U) ||
        math_cegar_better_ratio(2U, 3U, 3U, 4U) ||
        math_cegar_better_ratio(1U, 0U, 1U, 2U) ||
        !math_cegar_better_ratio(1U, 2U, 0U, 0U)) {
        fprintf(stderr, "FAIL cegar better_ratio\n");
        fails++;
    }
    if (!math_searu_accept_i64(-3, 4U, -2, 3U) ||
        math_searu_accept_i64(-2, 3U, -3, 4U) ||
        !math_searu_accept_i64(-1, 1U, 0, 1U) ||
        !math_searu_accept_i64(INT64_MIN, 3U, INT64_MIN + 1, 3U) ||
        !math_searu_accept_i64(100, 300U, 101, 300U) ||
        math_searu_accept_i64(1, 0U, 1, 1U)) {
        fprintf(stderr, "FAIL searu_accept_i64\n");
        fails++;
    }

    enum { CEGAR_WORDS = 256U, CEGAR_CANDS = 64U };
    static uint64_t cand_masks[CEGAR_CANDS * CEGAR_WORDS];
    static uint64_t viol_words[CEGAR_WORDS];
    static uint64_t train_words[CEGAR_WORDS];
    static uint64_t adv_words[CEGAR_WORDS];

    uint64_t rng = UINT64_C(0x9E3779B97F4A7C15);
    for (uint32_t w = 0U; w < CEGAR_WORDS; ++w) {
        rng = rng * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
        train_words[w] = rng | UINT64_C(0x5555555555555555);
        rng = rng * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
        viol_words[w] = rng & (~train_words[w] | UINT64_C(0x0000FFFF0000FFFF));
        adv_words[w] = (rng >> 7U) ^ (UINT64_C(1) << (w & 63U));
    }
    for (uint32_t c = 0U; c < CEGAR_CANDS; ++c) {
        for (uint32_t w = 0U; w < CEGAR_WORDS; ++w) {
            rng = rng * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
            uint64_t m = rng & train_words[w];
            if (c == 42U) {
                /* Plant candidate 42: blocks nearly all violations while preserving all train rows */
                m = train_words[w] & (~viol_words[w]);
            }
            cand_masks[(size_t)c * CEGAR_WORDS + w] = m;
        }
    }

    clock_t t0 = clock();
    math_cegar_candidate_t best = {0U, 0U, 0U, 0U, 0U};
    bool ok_stump = math_cegar_select_best_stump(
        cand_masks, CEGAR_CANDS, CEGAR_WORDS, viol_words, train_words, adv_words,
        8000U, &best);
    clock_t t1 = clock();

    /* Independent bit-by-bit reference verification on winner */
    uint32_t ref_vb = 0U;
    uint32_t ref_tk = 0U;
    uint32_t ref_ak = 0U;
    for (uint32_t w = 0U; w < CEGAR_WORDS; ++w) {
        uint64_t p = cand_masks[(size_t)best.feature_idx * CEGAR_WORDS + w];
        for (uint32_t b = 0U; b < 64U; ++b) {
            uint64_t bit = UINT64_C(1) << b;
            if (((p & bit) == 0U) && ((viol_words[w] & bit) != 0U)) {
                ref_vb++;
            }
            if (((p & bit) != 0U) && ((train_words[w] & bit) != 0U)) {
                ref_tk++;
            }
            if (((p & bit) != 0U) && ((adv_words[w] & bit) != 0U)) {
                ref_ak++;
            }
        }
    }
    if (!ok_stump || best.feature_idx != 42U || best.viol_blocked != ref_vb ||
        best.train_kept != ref_tk || best.adv_kept != ref_ak ||
        best.train_kept < 8000U) {
        fprintf(stderr, "FAIL cegar select_best_stump ok=%d idx=%u vb=%u/%u tk=%u/%u\n",
                ok_stump ? 1 : 0, best.feature_idx, best.viol_blocked, ref_vb,
                best.train_kept, ref_tk);
        fails++;
    }
    long dt_ticks = (long)(t1 - t0);
    printf("[test_ring0_headers] cegar 16384-row x 64-cand best=%u viol_blocked=%u train_kept=%u adv_kept=%u ticks=%ld\n",
           best.feature_idx, best.viol_blocked, best.train_kept, best.adv_kept, dt_ticks);

    printf("[test_ring0_headers] polytope+field+solver+cegar C17 unit checks PASS | fails=%d\n", fails);
    return (fails == 0) ? 0 : 1;
}
