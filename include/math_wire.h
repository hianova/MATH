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
#define MATH_WIRE_HEADER_BYTES FLOW_WIRE_REC4_HEADER_BYTES
#define MATH_WIRE_TAG_BYTES    FLOW_WIRE_REC4_TAG_BYTES
#define MATH_WIRE_MIN_BYTES    FLOW_WIRE_REC4_MIN_BYTES
#define MATH_WIRE_MAX_BYTES    FLOW_WIRE_REC4_MAX_BYTES

#define MATH_WIRE_KIND_LATTICE UINT32_C(0)
#define MATH_WIRE_KIND_WALSH   UINT32_C(1)
#define MATH_WIRE_KIND_QUAD    UINT32_C(2)
#define MATH_WIRE_KIND_CUSTOM  UINT32_C(3)

typedef flow_wire_rec4_t math_wire_rec_t;

static inline uint64_t math_wire_zigzag_encode(int64_t v) {
    return flow_wire_zigzag_encode(v);
}

static inline int64_t math_wire_zigzag_decode(uint64_t zz) {
    return flow_wire_zigzag_decode(zz);
}

static inline uint64_t math_wire_compute_rec_tag(const math_wire_rec_t *rec) {
    return flow_wire_rec4_compute_tag(MATH_WIRE_MAGIC, MATH_WIRE_VERSION, rec);
}

#ifdef __cplusplus
}
#endif

#endif /* MATH_WIRE_H */
