/* SPDX-License-Identifier: MIT */
#include <stdio.h>
#include <time.h>

#include "math_cegar_ring0.h"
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
