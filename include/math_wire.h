/* SPDX-License-Identifier: MIT */
#ifndef MATH_WIRE_H
#define MATH_WIRE_H

#include "flow_wire_pack.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * MATH_WIRE — Freestanding Canonical Packed Binary Wire Codec ("MTH2")
 * ============================================================================
 * Reuses FLOW/sdk/flow_wire_pack.h canonical ULEB128 varints + zigzag signed
 * encoding + FNV-1a64 integrity trailer. Zero heap, zero libc, zero div/FP.
 * ============================================================================ */

#define MATH_WIRE_MAGIC        UINT32_C(0x3248544D) /* "MTH2" */
#define MATH_WIRE_VERSION      UINT8_C(1)
#define MATH_WIRE_HEADER_BYTES 5U
#define MATH_WIRE_TAG_BYTES    8U
#define MATH_WIRE_MIN_BYTES    20U /* 5B hdr + 7 * 1B min varints + 8B FNV64 tag */
#define MATH_WIRE_MAX_BYTES    80U /* Worst-case 68B; bounded compact wire cap */

#define MATH_WIRE_KIND_LATTICE UINT32_C(0)
#define MATH_WIRE_KIND_WALSH   UINT32_C(1)
#define MATH_WIRE_KIND_QUAD    UINT32_C(2)
#define MATH_WIRE_KIND_CUSTOM  UINT32_C(3)

typedef struct {
    uint32_t kind;
    uint32_t preset_id;
    uint32_t status_flags;
    uint32_t pad;
    int64_t invariants[4];
    uint64_t tag;
} math_wire_rec_t;

static inline uint64_t math_wire_zigzag_encode(int64_t v) {
    uint64_t uv = (uint64_t)v;
    uint64_t mask = (v < 0) ? ~UINT64_C(0) : UINT64_C(0);
    return (uv << 1U) ^ mask;
}

static inline int64_t math_wire_zigzag_decode(uint64_t zz) {
    uint64_t mask = UINT64_C(0) - (zz & UINT64_C(1));
    return (int64_t)((zz >> 1U) ^ mask);
}

static inline uint64_t math_wire_compute_rec_tag(const math_wire_rec_t *rec) {
    if (!rec) {
        return UINT64_C(0);
    }
    uint8_t tmp[MATH_WIRE_MAX_BYTES];
    flow_ir_wire_write_le32(tmp + 0U, MATH_WIRE_MAGIC);
    tmp[4] = MATH_WIRE_VERSION;
    size_t pos = (size_t)MATH_WIRE_HEADER_BYTES;
    size_t cap = (size_t)MATH_WIRE_MAX_BYTES - (size_t)MATH_WIRE_TAG_BYTES;
    if (!flow_wire_put_varu64(tmp, cap, &pos, (uint64_t)rec->kind) ||
        !flow_wire_put_varu64(tmp, cap, &pos, (uint64_t)rec->preset_id) ||
        !flow_wire_put_varu64(tmp, cap, &pos, (uint64_t)rec->status_flags)) {
        return UINT64_C(0);
    }
    for (size_t i = 0U; i < 4U; ++i) {
        if (!flow_wire_put_varu64(tmp, cap, &pos, math_wire_zigzag_encode(rec->invariants[i]))) {
            return UINT64_C(0);
        }
    }
    return flow_ir_wire_fnv1a64(tmp, pos);
}

#ifdef __cplusplus
}
#endif

#endif /* MATH_WIRE_H */
