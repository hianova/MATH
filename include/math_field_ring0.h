/* SPDX-License-Identifier: MIT */
#ifndef MATH_FIELD_RING0_H
#define MATH_FIELD_RING0_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * MATH_FIELD_RING0 — Layer-0.5 Shared Perceptual, Harmonic, Symmetry & Spatial
 *                    Field Ring-0 Primitives (ART x DESIGN x MUSIC)
 * ============================================================================
 * Freestanding Pure-GPR C17 header-only primitives:
 *   - Zero heap allocation, zero external library deps, zero stdio/libc
 *   - Zero FPU/SIMD, zero hardware udiv/sdiv, zero indirect branches
 *   - Deterministic, exact bit-for-bit Q16 fixed-point arithmetic
 * ============================================================================ */

#define MATH_FIELD_Q16_ONE     UINT32_C(65536)
#define MATH_FIELD_IMG_W       256U
#define MATH_FIELD_IMG_H       256U
#define MATH_FIELD_PIXELS      65536U
#define MATH_FIELD_TILES_1D    8U
#define MATH_FIELD_TILES_TOTAL 64U
#define MATH_FIELD_TILE_SIDE   32U

#if defined(__GNUC__) || defined(__clang__)
#define MATH_FIELD_INL static inline __attribute__((unused))
#else
#define MATH_FIELD_INL static inline
#endif

/* --- Freestanding Scalar, Bitwise, Division, Hash & Sqrt Primitives --- */

MATH_FIELD_INL void math_field_memzero(void *dst, size_t len) {
    volatile uint8_t *p = (volatile uint8_t *)dst;
    for (size_t i = 0U; i < len; ++i) {
        p[i] = UINT8_C(0);
    }
}

MATH_FIELD_INL uint8_t math_field_clamp_u8(uint32_t v) {
    return (v > 255U) ? (uint8_t)255U : (uint8_t)v;
}

MATH_FIELD_INL uint32_t math_field_abs_diff_u32(uint32_t a, uint32_t b) {
    return (a >= b) ? (a - b) : (b - a);
}

MATH_FIELD_INL uint64_t math_field_abs_diff_u64(uint64_t a, uint64_t b) {
    return (a >= b) ? (a - b) : (b - a);
}

MATH_FIELD_INL uint32_t math_field_msb_u64(uint64_t v) {
    uint32_t msb = 0U;
    while (v > UINT64_C(1)) {
        v >>= 1U;
        msb += 1U;
    }
    return msb;
}

MATH_FIELD_INL uint64_t math_field_udivmod_u64(uint64_t num, uint64_t den, uint64_t *rem_out) {
    if (den == UINT64_C(0)) {
        if (rem_out != NULL) {
            *rem_out = UINT64_C(0);
        }
        return UINT64_C(0);
    }
    uint64_t q = UINT64_C(0);
    uint64_t r = UINT64_C(0);
    for (uint32_t k = 0U; k < 64U; ++k) {
        uint32_t bit = 63U - k;
        r = (r << 1U) | ((num >> bit) & UINT64_C(1));
        if (r >= den) {
            r -= den;
            q |= (UINT64_C(1) << bit);
        }
    }
    if (rem_out != NULL) {
        *rem_out = r;
    }
    return q;
}

MATH_FIELD_INL uint32_t math_field_udiv_q16(uint64_t num, uint64_t den) {
    if (den == UINT64_C(0)) {
        return 0U;
    }
    uint64_t q = math_field_udivmod_u64(num << 16U, den, NULL);
    return (q > (uint64_t)UINT32_MAX) ? UINT32_MAX : (uint32_t)q;
}

MATH_FIELD_INL uint32_t math_field_isqrt_u64(uint64_t v) {
    uint64_t res = UINT64_C(0);
    uint64_t bit = UINT64_C(1) << 62U;
    while (bit > v) {
        bit >>= 2U;
    }
    while (bit != UINT64_C(0)) {
        if (v >= res + bit) {
            v -= res + bit;
            res = (res >> 1U) + bit;
        } else {
            res >>= 1U;
        }
        bit >>= 2U;
    }
    return (res > (uint64_t)UINT32_MAX) ? UINT32_MAX : (uint32_t)res;
}

MATH_FIELD_INL uint64_t math_field_fnv1a64(const void *data, uint32_t len) {
    const uint8_t *p = (const uint8_t *)data;
    uint64_t h = UINT64_C(0xCBF29CE484222325);
    if (p == NULL) {
        return h;
    }
    for (uint32_t i = 0U; i < len; ++i) {
        h ^= (uint64_t)p[i];
        h *= UINT64_C(1099511628211);
    }
    return h;
}

/* --- Entropy, Sorting & Gini Dispersion Primitives --- */

MATH_FIELD_INL uint32_t math_field_entropy_term_q16(uint64_t val, uint64_t total) {
    if (val == UINT64_C(0) || total == UINT64_C(0)) {
        return 0U;
    }
    uint64_t p_q16 = math_field_udivmod_u64(val << 16U, total, NULL);
    if (p_q16 == UINT64_C(0)) {
        return 0U;
    }
    uint32_t msb = math_field_msb_u64(p_q16);
    uint32_t info_bits = (16U >= msb) ? (16U - msb) : 0U;
    return (uint32_t)(p_q16 * (uint64_t)info_bits);
}

MATH_FIELD_INL uint32_t math_field_hist_entropy_q16(const uint32_t *bins, uint32_t n_bins,
                                                   uint64_t total) {
    if (bins == NULL || total == UINT64_C(0)) {
        return 0U;
    }
    uint32_t ent = 0U;
    for (uint32_t i = 0U; i < n_bins; ++i) {
        ent += math_field_entropy_term_q16((uint64_t)bins[i], total);
    }
    return ent;
}

MATH_FIELD_INL void math_field_sort_u64_asc(uint64_t *arr, uint32_t n) {
    if (arr == NULL) {
        return;
    }
    for (uint32_t i = 1U; i < n; ++i) {
        uint64_t key = arr[i];
        uint32_t j = i;
        while (j > 0U && arr[j - 1U] > key) {
            arr[j] = arr[j - 1U];
            j -= 1U;
        }
        arr[j] = key;
    }
}

MATH_FIELD_INL uint32_t math_field_gini_u64_q16(const uint64_t *vals, uint32_t n,
                                               uint64_t total_sum) {
    if (vals == NULL || n == 0U || total_sum == UINT64_C(0)) {
        return 0U;
    }
    uint64_t abs_pair_sum = UINT64_C(0);
    for (uint32_t i = 0U; i < n; ++i) {
        for (uint32_t j = i + 1U; j < n; ++j) {
            abs_pair_sum += math_field_abs_diff_u64(vals[i], vals[j]);
        }
    }
    uint32_t g = math_field_udiv_q16(abs_pair_sum, (uint64_t)n * total_sum);
    return (g > MATH_FIELD_Q16_ONE) ? MATH_FIELD_Q16_ONE : g;
}

MATH_FIELD_INL uint32_t math_field_gini_u32_q16(const uint32_t *vals, uint32_t n) {
    if (vals == NULL || n == 0U) {
        return 0U;
    }
    uint64_t total_sum = UINT64_C(0);
    uint64_t abs_pair_sum = UINT64_C(0);
    for (uint32_t i = 0U; i < n; ++i) {
        total_sum += (uint64_t)vals[i];
        for (uint32_t j = i + 1U; j < n; ++j) {
            abs_pair_sum += (uint64_t)math_field_abs_diff_u32(vals[i], vals[j]);
        }
    }
    if (total_sum == UINT64_C(0)) {
        return 0U;
    }
    uint32_t g = math_field_udiv_q16(abs_pair_sum, (uint64_t)n * total_sum);
    return (g > MATH_FIELD_Q16_ONE) ? MATH_FIELD_Q16_ONE : g;
}

/* --- Perceptual Color, Luma & Tonal Histogram Primitives --- */

MATH_FIELD_INL uint8_t math_field_rgb_to_y(uint8_t r, uint8_t g, uint8_t b) {
    uint32_t y = (UINT32_C(77) * (uint32_t)r + UINT32_C(150) * (uint32_t)g +
                  UINT32_C(29) * (uint32_t)b + UINT32_C(128)) >> 8U;
    return math_field_clamp_u8(y);
}

MATH_FIELD_INL uint32_t math_field_rgb_sat_q16(uint8_t r, uint8_t g, uint8_t b) {
    uint32_t ru = (uint32_t)r;
    uint32_t gu = (uint32_t)g;
    uint32_t bu = (uint32_t)b;
    uint32_t mx = (ru >= gu) ? ((ru >= bu) ? ru : bu) : ((gu >= bu) ? gu : bu);
    uint32_t mn = (ru <= gu) ? ((ru <= bu) ? ru : bu) : ((gu <= bu) ? gu : bu);
    return (mx > 0U) ? math_field_udiv_q16((uint64_t)(mx - mn), (uint64_t)mx) : 0U;
}

MATH_FIELD_INL void math_field_luma_stats_q16(uint64_t sum_y, uint64_t sum_y2,
                                             uint32_t *y_mean_q16_out,
                                             uint32_t *y_std_q16_out) {
    uint64_t mean_y_q8 = (sum_y << 8U) >> 16U;
    uint64_t mean_sq = mean_y_q8 * mean_y_q8;
    uint64_t var_y_q16 = (sum_y2 > mean_sq) ? (sum_y2 - mean_sq) : UINT64_C(0);
    if (y_mean_q16_out != NULL) {
        *y_mean_q16_out = (uint32_t)(sum_y >> 8U);
    }
    if (y_std_q16_out != NULL) {
        *y_std_q16_out = (uint32_t)(math_field_isqrt_u64(var_y_q16 << 16U) >> 8U);
    }
}

MATH_FIELD_INL uint32_t math_field_tonal_span_q16(const uint32_t hist_y[256]) {
    if (hist_y == NULL) {
        return 0U;
    }
    uint32_t cum = 0U;
    uint32_t p05 = 0U;
    uint32_t p95 = 255U;
    uint32_t got_p05 = 0U;
    for (uint32_t v = 0U; v < 256U; ++v) {
        cum += hist_y[v];
        if (got_p05 == 0U && cum >= 3277U) {
            p05 = v;
            got_p05 = 1U;
        }
        if (cum >= 62259U) {
            p95 = v;
            break;
        }
    }
    uint32_t span = (p95 >= p05) ? (p95 - p05) : 0U;
    return math_field_udiv_q16((uint64_t)span, UINT64_C(255));
}

/* --- Hilbert Curve, Multi-Scale Downsampling & Spatial Packing --- */

MATH_FIELD_INL void math_field_hilbert_rot(uint32_t s, uint32_t rx, uint32_t ry,
                                          uint32_t *x, uint32_t *y) {
    if (ry == 0U) {
        if (rx == 1U) {
            *x = (s - 1U) - *x;
            *y = (s - 1U) - *y;
        }
        uint32_t tmp = *x;
        *x = *y;
        *y = tmp;
    }
}

MATH_FIELD_INL uint32_t math_field_hilbert_d2xy(uint32_t n, uint32_t d,
                                               uint32_t *rx_out, uint32_t *ry_out) {
    uint32_t x = 0U;
    uint32_t y = 0U;
    uint32_t t = d;
    for (uint32_t s = 1U; s < n; s <<= 1U) {
        uint32_t rx = 1U & (t >> 1U);
        uint32_t ry = 1U & (t ^ rx);
        math_field_hilbert_rot(s, rx, ry, &x, &y);
        x += s * rx;
        y += s * ry;
        t >>= 2U;
    }
    if (rx_out != NULL) {
        *rx_out = x;
    }
    if (ry_out != NULL) {
        *ry_out = y;
    }
    return 1U;
}

MATH_FIELD_INL void math_field_downsample2_u8(const uint8_t *src, uint32_t src_side, uint8_t *dst) {
    uint32_t dst_side = src_side >> 1U;
    for (uint32_t dy = 0U; dy < dst_side; ++dy) {
        uint32_t sy = dy << 1U;
        for (uint32_t dx = 0U; dx < dst_side; ++dx) {
            uint32_t sx = dx << 1U;
            uint32_t sum = (uint32_t)src[sy * src_side + sx] +
                           (uint32_t)src[sy * src_side + sx + 1U] +
                           (uint32_t)src[(sy + 1U) * src_side + sx] +
                           (uint32_t)src[(sy + 1U) * src_side + sx + 1U] + 2U;
            dst[dy * dst_side + dx] = (uint8_t)(sum >> 2U);
        }
    }
}

MATH_FIELD_INL void math_field_hilbert_pack_grid_u8(const uint8_t *grid, uint32_t side,
                                                   uint8_t *out_stream) {
    uint32_t total = side * side;
    for (uint32_t d = 0U; d < total; ++d) {
        uint32_t x = 0U;
        uint32_t y = 0U;
        math_field_hilbert_d2xy(side, d, &x, &y);
        out_stream[d] = grid[y * side + x];
    }
}

MATH_FIELD_INL void math_field_extract_fg_bg_luma256(const uint8_t y_grid[MATH_FIELD_PIXELS],
                                                    uint8_t fg_grid[128U * 128U],
                                                    uint8_t bg_band[128U * 128U]) {
    for (uint32_t r = 0U; r < 128U; ++r) {
        for (uint32_t c = 0U; c < 128U; ++c) {
            fg_grid[r * 128U + c] = y_grid[(64U + r) * MATH_FIELD_IMG_W + (64U + c)];
        }
    }
    uint32_t bg_idx = 0U;
    for (uint32_t r = 0U; r < 32U; ++r) {
        for (uint32_t c = 0U; c < MATH_FIELD_IMG_W; ++c) {
            bg_band[bg_idx++] = y_grid[r * MATH_FIELD_IMG_W + c];
        }
    }
    for (uint32_t r = 224U; r < MATH_FIELD_IMG_H; ++r) {
        for (uint32_t c = 0U; c < MATH_FIELD_IMG_W; ++c) {
            bg_band[bg_idx++] = y_grid[r * MATH_FIELD_IMG_W + c];
        }
    }
}

/* --- Sobel Gradient & 8x8 Spatial Tile Field Analysis --- */

typedef struct {
    uint64_t tile_energy[MATH_FIELD_TILES_TOTAL];
    uint64_t total_edge;
    uint64_t sum_wx;
    uint64_t sum_wy;
    uint32_t neg_space_tiles;
    uint32_t edge_gini_q16;
    uint32_t focus_ratio_q16;
    uint32_t coherence_q16;
    uint32_t ortho_align_q16;
} math_field_sobel_tiles8x8_res_t;

MATH_FIELD_INL uint32_t math_field_sobel_3x3(const uint8_t y_grid[MATH_FIELD_PIXELS],
                                            uint32_t x,
                                            uint32_t y,
                                            uint32_t *out_gx,
                                            uint32_t *out_gy) {
    uint32_t xm1 = (x > 0U) ? (x - 1U) : 0U;
    uint32_t xp1 = (x + 1U < MATH_FIELD_IMG_W) ? (x + 1U) : (MATH_FIELD_IMG_W - 1U);
    uint32_t ym1 = (y > 0U) ? (y - 1U) : 0U;
    uint32_t yp1 = (y + 1U < MATH_FIELD_IMG_H) ? (y + 1U) : (MATH_FIELD_IMG_H - 1U);

    uint32_t p00 = y_grid[ym1 * MATH_FIELD_IMG_W + xm1];
    uint32_t p01 = y_grid[ym1 * MATH_FIELD_IMG_W + x];
    uint32_t p02 = y_grid[ym1 * MATH_FIELD_IMG_W + xp1];
    uint32_t p10 = y_grid[y * MATH_FIELD_IMG_W + xm1];
    uint32_t p12 = y_grid[y * MATH_FIELD_IMG_W + xp1];
    uint32_t p20 = y_grid[yp1 * MATH_FIELD_IMG_W + xm1];
    uint32_t p21 = y_grid[yp1 * MATH_FIELD_IMG_W + x];
    uint32_t p22 = y_grid[yp1 * MATH_FIELD_IMG_W + xp1];

    uint32_t gx_pos = p02 + (2U * p12) + p22;
    uint32_t gx_neg = p00 + (2U * p10) + p20;
    uint32_t gy_pos = p20 + (2U * p21) + p22;
    uint32_t gy_neg = p00 + (2U * p01) + p02;

    uint32_t agx = math_field_abs_diff_u32(gx_pos, gx_neg);
    uint32_t agy = math_field_abs_diff_u32(gy_pos, gy_neg);
    *out_gx = agx;
    *out_gy = agy;
    return agx + agy;
}

MATH_FIELD_INL void math_field_analyze_sobel_tiles8x8_q16(
    const uint8_t y_grid[MATH_FIELD_PIXELS],
    math_field_sobel_tiles8x8_res_t *out) {
    if (y_grid == NULL || out == NULL) {
        return;
    }
    math_field_memzero(out, sizeof(*out));

    uint64_t total_edge = UINT64_C(0);
    uint64_t sum_wx = UINT64_C(0);
    uint64_t sum_wy = UINT64_C(0);
    uint64_t jxx = UINT64_C(0);
    uint64_t jyy = UINT64_C(0);
    uint64_t jortho = UINT64_C(0);
    uint64_t jdiag = UINT64_C(0);
    uint32_t neg_space_tiles = 0U;

    for (uint32_t ty = 0U; ty < MATH_FIELD_TILES_1D; ++ty) {
        for (uint32_t tx = 0U; tx < MATH_FIELD_TILES_1D; ++tx) {
            uint64_t te = UINT64_C(0);
            for (uint32_t py = 0U; py < MATH_FIELD_TILE_SIDE; ++py) {
                uint32_t y = ty * MATH_FIELD_TILE_SIDE + py;
                for (uint32_t px = 0U; px < MATH_FIELD_TILE_SIDE; ++px) {
                    uint32_t x = tx * MATH_FIELD_TILE_SIDE + px;
                    uint32_t agx = 0U;
                    uint32_t agy = 0U;
                    uint32_t mag = math_field_sobel_3x3(y_grid, x, y, &agx, &agy);
                    te += (uint64_t)mag;
                    total_edge += (uint64_t)mag;
                    sum_wx += (uint64_t)mag * (uint64_t)x;
                    sum_wy += (uint64_t)mag * (uint64_t)y;
                    jxx += (uint64_t)agx * (uint64_t)agx;
                    jyy += (uint64_t)agy * (uint64_t)agy;
                    if (agx >= (agy << 1U) || agy >= (agx << 1U)) {
                        jortho += (uint64_t)mag;
                    } else {
                        jdiag += (uint64_t)mag;
                    }
                }
            }
            out->tile_energy[ty * MATH_FIELD_TILES_1D + tx] = te;
            if (te < UINT64_C(16384)) {
                neg_space_tiles += 1U;
            }
        }
    }

    out->total_edge = total_edge;
    out->sum_wx = sum_wx;
    out->sum_wy = sum_wy;
    out->neg_space_tiles = neg_space_tiles;

    if (total_edge == UINT64_C(0)) {
        return;
    }

    uint64_t sorted[MATH_FIELD_TILES_TOTAL];
    for (uint32_t i = 0U; i < MATH_FIELD_TILES_TOTAL; ++i) {
        sorted[i] = out->tile_energy[i];
    }
    math_field_sort_u64_asc(sorted, MATH_FIELD_TILES_TOTAL);

    out->edge_gini_q16 = math_field_gini_u64_q16(sorted, MATH_FIELD_TILES_TOTAL, total_edge);

    uint64_t bot32 = UINT64_C(0);
    for (uint32_t i = 0U; i < 32U; ++i) {
        bot32 += sorted[i];
    }
    uint64_t top16 = UINT64_C(0);
    for (uint32_t i = 48U; i < 64U; ++i) {
        top16 += sorted[i];
    }
    uint64_t mean_top_q8 = (top16 << 8U) >> 4U;
    uint64_t mean_bot_q8 = (bot32 << 8U) >> 5U;
    uint64_t denom = mean_bot_q8 + UINT64_C(256);
    out->focus_ratio_q16 = math_field_udiv_q16(mean_top_q8, denom);

    uint64_t jdiff = math_field_abs_diff_u64(jxx, jyy);
    uint64_t jsum = jxx + jyy;
    out->coherence_q16 = (jsum > UINT64_C(0)) ? math_field_udiv_q16(jdiff, jsum) : 0U;

    uint64_t odiff = (jortho >= jdiag) ? (jortho - jdiag) : UINT64_C(0);
    uint64_t osum = jortho + jdiag;
    out->ortho_align_q16 = (osum > UINT64_C(0)) ? math_field_udiv_q16(odiff, osum) : 0U;
}

/* --- Linear Q16 Fusion Score --- */

MATH_FIELD_INL int32_t math_field_fusion_score_q16(uint32_t w_info_q16,
                                                  uint32_t w_bloom_q16,
                                                  int32_t info_feat_q16,
                                                  int32_t bloom_feat_q16) {
    int64_t term_i = ((int64_t)w_info_q16 * (int64_t)info_feat_q16) >> 16;
    int64_t term_b = ((int64_t)w_bloom_q16 * (int64_t)bloom_feat_q16) >> 16;
    return (int32_t)(term_i + term_b);
}

#ifdef __cplusplus
}
#endif

#endif /* MATH_FIELD_RING0_H */
