/* SPDX-License-Identifier: MIT */
#ifndef MATH_SOLVER_RING0_H
#define MATH_SOLVER_RING0_H

/* ============================================================================
 * MATH_SOLVER_RING0 — Shared Ring-0 Fixed-Point, 128-bit & FLWA Substrate
 * ============================================================================
 * Layer-0.5 header-only C17 / C++20 Ring-0 primitives shared across the
 * BlueOcean5 verification solvers (GRID, ROUTE, SEA, ORBIT, PHARMA):
 *   - Pure-GPR freestanding: zero heap, zero libc, zero FPU/SIMD, zero udiv/sdiv
 *   - Zero jump tables, zero undefined behavior (NSW-0 clean)
 *   - Deterministic, exact bit-for-bit integer & fixed-point semantics
 * ============================================================================ */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "../../FLOW/sdk/flow_data_envelope.h"

#ifdef __cplusplus
extern "C" {
#endif

#if !defined(__SIZEOF_INT128__)
#error "MATH Ring-0 solver requires 64-bit compiler __int128 support."
#endif

__extension__ typedef __int128 math_r0_i128;
__extension__ typedef unsigned __int128 math_r0_u128;

#if defined(__GNUC__) || defined(__clang__)
#define MATH_R0_INL       static inline __attribute__((unused))
#define MATH_R0_FORCE_INL static inline __attribute__((always_inline, unused))
#else
#define MATH_R0_INL       static inline
#define MATH_R0_FORCE_INL static inline
#endif

/* --------------------------------------------------------------------------
 * 1. Freestanding Byte Memory Primitives
 * -------------------------------------------------------------------------- */

MATH_R0_INL void math_r0_zero_bytes(void *dst, size_t n) {
    volatile uint8_t *p = (volatile uint8_t *)dst;
    for (size_t i = 0U; i < n; ++i) {
        p[i] = UINT8_C(0);
    }
}

MATH_R0_INL void math_r0_copy_bytes(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0U; i < n; ++i) {
        d[i] = s[i];
    }
}

/* --------------------------------------------------------------------------
 * 2. Signed/Unsigned Abs, Min/Max, Clamp & Saturating Arithmetic
 * -------------------------------------------------------------------------- */

MATH_R0_FORCE_INL uint64_t math_r0_abs_u64(int64_t x) {
    uint64_t ux = (uint64_t)x;
    return (x < 0) ? (UINT64_C(0) - ux) : ux;
}

MATH_R0_FORCE_INL int64_t math_r0_abs_i64_sat(int64_t x) {
    if (x == INT64_MIN) {
        return INT64_MAX;
    }
    return (x < 0) ? -x : x;
}

MATH_R0_FORCE_INL math_r0_u128 math_r0_abs_u128(math_r0_i128 x) {
    math_r0_u128 ux = (math_r0_u128)x;
    return (x < 0) ? ((math_r0_u128)0U - ux) : ux;
}

MATH_R0_FORCE_INL uint64_t math_r0_u128_to_u64_sat(math_r0_u128 v) {
    return (v > (math_r0_u128)UINT64_MAX) ? UINT64_MAX : (uint64_t)v;
}

MATH_R0_FORCE_INL int64_t math_r0_min_i64(int64_t a, int64_t b) {
    return (a < b) ? a : b;
}

MATH_R0_FORCE_INL int64_t math_r0_max_i64(int64_t a, int64_t b) {
    return (a > b) ? a : b;
}

MATH_R0_FORCE_INL int64_t math_r0_clamp_i64(int64_t x, int64_t lo, int64_t hi) {
    if (x < lo) {
        return lo;
    }
    if (x > hi) {
        return hi;
    }
    return x;
}

MATH_R0_FORCE_INL int64_t math_r0_sym_clamp_i128_to_i64(math_r0_i128 x) {
    if (x > (math_r0_i128)INT64_MAX) {
        return INT64_MAX;
    }
    if (x < (math_r0_i128)(INT64_MIN + 1)) {
        return INT64_MIN + 1;
    }
    return (int64_t)x;
}

MATH_R0_FORCE_INL int64_t math_r0_sat_add_i64(int64_t a, int64_t b) {
    return math_r0_sym_clamp_i128_to_i64((math_r0_i128)a + (math_r0_i128)b);
}

MATH_R0_FORCE_INL int64_t math_r0_sat_sub_i64(int64_t a, int64_t b) {
    return math_r0_sym_clamp_i128_to_i64((math_r0_i128)a - (math_r0_i128)b);
}

/* --------------------------------------------------------------------------
 * 3. Pure-GPR 128-bit Restoring Division (0 hardware udiv/sdiv)
 * -------------------------------------------------------------------------- */

MATH_R0_INL void math_r0_udivmod_u128(math_r0_u128 num, math_r0_u128 den,
                                      math_r0_u128 *out_q, math_r0_u128 *out_r) {
    if (den == (math_r0_u128)0U) {
        if (out_q != NULL) {
            *out_q = (math_r0_u128)0U;
        }
        if (out_r != NULL) {
            *out_r = (math_r0_u128)0U;
        }
        return;
    }
    if (num < den) {
        if (out_q != NULL) {
            *out_q = (math_r0_u128)0U;
        }
        if (out_r != NULL) {
            *out_r = num;
        }
        return;
    }
    uint64_t hi = (uint64_t)(num >> 64U);
    uint64_t lo = (uint64_t)num;
    int top_bit = (hi != UINT64_C(0))
                      ? (127 - __builtin_clzll(hi))
                      : (63 - __builtin_clzll(lo));
    math_r0_u128 q = (math_r0_u128)0U;
    math_r0_u128 r = (math_r0_u128)0U;
    for (int bit = top_bit; bit >= 0; --bit) {
        r = (r << 1U) | ((num >> (uint32_t)bit) & (math_r0_u128)1U);
        if (r >= den) {
            r -= den;
            q |= ((math_r0_u128)1U << (uint32_t)bit);
        }
    }
    if (out_q != NULL) {
        *out_q = q;
    }
    if (out_r != NULL) {
        *out_r = r;
    }
}

MATH_R0_INL math_r0_u128 math_r0_udiv_u128(math_r0_u128 num, math_r0_u128 den) {
    math_r0_u128 q = (math_r0_u128)0U;
    math_r0_udivmod_u128(num, den, &q, NULL);
    return q;
}

MATH_R0_INL uint64_t math_r0_udiv128_u64_sat(math_r0_u128 num, uint64_t den) {
    return math_r0_u128_to_u64_sat(math_r0_udiv_u128(num, (math_r0_u128)den));
}

MATH_R0_INL void math_r0_idivmod_i128(math_r0_i128 num, math_r0_i128 den,
                                      math_r0_i128 *out_q, math_r0_i128 *out_r) {
    if (den == (math_r0_i128)0) {
        if (out_q != NULL) {
            *out_q = (math_r0_i128)0;
        }
        if (out_r != NULL) {
            *out_r = (math_r0_i128)0;
        }
        return;
    }
    bool neg_n = (num < 0);
    bool neg_d = (den < 0);
    math_r0_u128 un = math_r0_abs_u128(num);
    math_r0_u128 ud = math_r0_abs_u128(den);
    math_r0_u128 uq = (math_r0_u128)0U;
    math_r0_u128 ur = (math_r0_u128)0U;
    math_r0_udivmod_u128(un, ud, &uq, &ur);
    if (out_q != NULL) {
        *out_q = (neg_n != neg_d)
                     ? (math_r0_i128)((math_r0_u128)0U - uq)
                     : (math_r0_i128)uq;
    }
    if (out_r != NULL) {
        *out_r = neg_n
                     ? (math_r0_i128)((math_r0_u128)0U - ur)
                     : (math_r0_i128)ur;
    }
}

MATH_R0_INL int64_t math_r0_idiv_trunc_i64(math_r0_i128 num, math_r0_i128 den) {
    math_r0_i128 q = (math_r0_i128)0;
    math_r0_idivmod_i128(num, den, &q, NULL);
    if (q > (math_r0_i128)INT64_MAX) {
        return INT64_MAX;
    }
    if (q < (math_r0_i128)INT64_MIN) {
        return INT64_MIN;
    }
    return (int64_t)q;
}

MATH_R0_INL int64_t math_r0_idiv_round_i64(math_r0_i128 num, math_r0_i128 den) {
    if (den == (math_r0_i128)0) {
        return 0;
    }
    bool neg = ((num < 0) != (den < 0));
    math_r0_u128 anum = math_r0_abs_u128(num);
    math_r0_u128 aden = math_r0_abs_u128(den);
    math_r0_u128 half = aden >> 1U;
    math_r0_u128 q = math_r0_udiv_u128(anum + half, aden);
    if (neg) {
        if (q > (math_r0_u128)INT64_MAX + (math_r0_u128)1U) {
            return INT64_MIN;
        }
        return (int64_t)((uint64_t)0U - (uint64_t)q);
    }
    if (q > (math_r0_u128)INT64_MAX) {
        return INT64_MAX;
    }
    return (int64_t)q;
}

MATH_R0_INL int64_t math_r0_sdiv128_sym_i64(math_r0_i128 num, int64_t den) {
    if (den == 0) {
        return 0;
    }
    bool neg = ((num < 0) != (den < 0));
    math_r0_u128 anum = math_r0_abs_u128(num);
    uint64_t aden = math_r0_abs_u64(den);
    math_r0_u128 half = (math_r0_u128)(aden >> 1U);
    math_r0_u128 q = math_r0_udiv_u128(anum + half, (math_r0_u128)aden);
    if (q > (math_r0_u128)INT64_MAX) {
        return neg ? (INT64_MIN + 1) : INT64_MAX;
    }
    int64_t sq = (int64_t)q;
    return neg ? -sq : sq;
}

/* --------------------------------------------------------------------------
 * 4. Pure-GPR Fixed-Point Rounded Multiply/Divide & Integer Square Root
 * -------------------------------------------------------------------------- */

MATH_R0_INL uint64_t math_r0_q_mul_u64(uint64_t a, uint64_t b, uint32_t shift) {
    math_r0_u128 half = (shift > 0U)
                            ? ((math_r0_u128)1U << (shift - 1U))
                            : (math_r0_u128)0U;
    math_r0_u128 prod = ((math_r0_u128)a * (math_r0_u128)b) + half;
    return math_r0_u128_to_u64_sat(prod >> shift);
}

MATH_R0_INL uint64_t math_r0_q_div_u128(math_r0_u128 num_raw, math_r0_u128 den_raw, uint32_t shift) {
    if (den_raw == (math_r0_u128)0U) {
        return UINT64_C(0);
    }
    if (num_raw > (((math_r0_u128)UINT64_MAX) << shift)) {
        math_r0_u128 q_int = (math_r0_u128)0U;
        math_r0_u128 rem = (math_r0_u128)0U;
        math_r0_udivmod_u128(num_raw, den_raw, &q_int, &rem);
        if (q_int > ((math_r0_u128)UINT64_MAX >> shift)) {
            return UINT64_MAX;
        }
        math_r0_u128 frac = math_r0_udiv_u128((rem << shift) + (den_raw >> 1U), den_raw);
        return math_r0_u128_to_u64_sat((q_int << shift) + frac);
    }
    math_r0_u128 scaled = (num_raw << shift) + (den_raw >> 1U);
    return math_r0_u128_to_u64_sat(math_r0_udiv_u128(scaled, den_raw));
}

MATH_R0_INL uint64_t math_r0_isqrt_u128(math_r0_u128 x, bool round_nearest) {
    math_r0_u128 rem = (math_r0_u128)0U;
    math_r0_u128 root = (math_r0_u128)0U;
    for (int i = 63; i >= 0; --i) {
        rem = (rem << 2U) | ((x >> (uint32_t)(i * 2)) & (math_r0_u128)3U);
        math_r0_u128 trial = (root << 2U) | (math_r0_u128)1U;
        root <<= 1U;
        if (rem >= trial) {
            rem -= trial;
            root |= (math_r0_u128)1U;
        }
    }
    if (round_nearest && rem > root && root < (math_r0_u128)UINT64_MAX) {
        root += (math_r0_u128)1U;
    }
    return (uint64_t)root;
}

/* --------------------------------------------------------------------------
 * 5. Fixed-Point 3D Vector Primitives (SEA, ORBIT)
 * -------------------------------------------------------------------------- */

MATH_R0_INL void math_r0_vec3_diff_sat_i64(const int64_t a[3], const int64_t b[3], int64_t out[3]) {
    out[0] = math_r0_sat_sub_i64(a[0], b[0]);
    out[1] = math_r0_sat_sub_i64(a[1], b[1]);
    out[2] = math_r0_sat_sub_i64(a[2], b[2]);
}

MATH_R0_INL math_r0_i128 math_r0_vec3_dot_i128(const int64_t a[3], const int64_t b[3]) {
    return (math_r0_i128)a[0] * (math_r0_i128)b[0] +
           (math_r0_i128)a[1] * (math_r0_i128)b[1] +
           (math_r0_i128)a[2] * (math_r0_i128)b[2];
}

MATH_R0_INL math_r0_u128 math_r0_vec3_norm2_u128(const int64_t v[3]) {
    return (math_r0_u128)math_r0_vec3_dot_i128(v, v);
}

/* --------------------------------------------------------------------------
 * 6. FLWA Packed Data Envelope Validation & Sub-Table Slicing
 * -------------------------------------------------------------------------- */

typedef enum {
    MATH_R0_FLWA_OK = 0,
    MATH_R0_FLWA_ERR_NULL = -1,
    MATH_R0_FLWA_ERR_TRUNCATED = -2,
    MATH_R0_FLWA_ERR_BAD_MAGIC = -3,
    MATH_R0_FLWA_ERR_BAD_VERSION = -4,
    MATH_R0_FLWA_ERR_BAD_SCHEMA = -5,
    MATH_R0_FLWA_ERR_SIZE_MISMATCH = -6,
    MATH_R0_FLWA_ERR_BAD_CRC = -7
} math_r0_flwa_status_t;

MATH_R0_INL math_r0_flwa_status_t math_r0_flwa_validate(
    const uint8_t *buf,
    size_t buf_len,
    uint64_t expected_schema_hash,
    flow_data_env_hdr_t *out_hdr_copy,
    const uint8_t **out_payload,
    uint32_t *out_payload_bytes) {
    if (buf == NULL) {
        return MATH_R0_FLWA_ERR_NULL;
    }
    if (buf_len < (size_t)FLOW_DATA_ENV_HDR_BYTES) {
        return MATH_R0_FLWA_ERR_TRUNCATED;
    }
    const flow_data_env_hdr_t *hdr = NULL;
    const uint8_t *payload = NULL;
    if (!flow_data_env_validate(buf, buf_len, expected_schema_hash, &hdr, &payload) ||
        hdr == NULL || payload == NULL) {
        if (flow_ir_wire_read_le32(buf + 0U) != FLOW_DATA_ENV_MAGIC) {
            return MATH_R0_FLWA_ERR_BAD_MAGIC;
        }
        if (flow_ir_wire_read_le16(buf + 4U) != FLOW_DATA_ENV_VERSION) {
            return MATH_R0_FLWA_ERR_BAD_VERSION;
        }
        if (expected_schema_hash != UINT64_C(0) &&
            flow_ir_wire_read_le64(buf + 8U) != expected_schema_hash) {
            return MATH_R0_FLWA_ERR_BAD_SCHEMA;
        }
        uint32_t rec_sz = flow_ir_wire_read_le32(buf + 24U);
        uint32_t rec_cnt = flow_ir_wire_read_le32(buf + 28U);
        uint32_t pay_b = flow_ir_wire_read_le32(buf + 32U);
        if ((uint64_t)rec_cnt * (uint64_t)rec_sz != (uint64_t)pay_b) {
            return MATH_R0_FLWA_ERR_SIZE_MISMATCH;
        }
        if (buf_len - (size_t)FLOW_DATA_ENV_HDR_BYTES < (size_t)pay_b) {
            return MATH_R0_FLWA_ERR_TRUNCATED;
        }
        if (buf_len - (size_t)FLOW_DATA_ENV_HDR_BYTES != (size_t)pay_b) {
            return MATH_R0_FLWA_ERR_SIZE_MISMATCH;
        }
        return MATH_R0_FLWA_ERR_BAD_CRC;
    }
    if (out_hdr_copy != NULL) {
        math_r0_copy_bytes(out_hdr_copy, hdr, sizeof(*out_hdr_copy));
    }
    if (out_payload != NULL) {
        *out_payload = buf + (size_t)FLOW_DATA_ENV_HDR_BYTES;
    }
    if (out_payload_bytes != NULL) {
        *out_payload_bytes = flow_ir_wire_read_le32((const uint8_t *)hdr + 32U);
    }
    return MATH_R0_FLWA_OK;
}

MATH_R0_FORCE_INL const void *math_r0_slice_table(
    const uint8_t *payload,
    size_t payload_len,
    size_t *io_offset,
    uint32_t count,
    size_t elem_size) {
    if (payload == NULL || io_offset == NULL || *io_offset > payload_len) {
        return NULL;
    }
    math_r0_u128 bytes = (math_r0_u128)count * (math_r0_u128)elem_size;
    if (bytes > (math_r0_u128)(payload_len - *io_offset)) {
        return NULL;
    }
    const void *ptr = (const void *)(payload + *io_offset);
    *io_offset += (size_t)bytes;
    return ptr;
}

#ifdef __cplusplus
}
#endif

#endif /* MATH_SOLVER_RING0_H */
