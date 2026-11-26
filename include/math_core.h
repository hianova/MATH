/* SPDX-License-Identifier: MIT */
#ifndef MATH_CORE_H
#define MATH_CORE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "flow.h"
#include "math_schema_abi.h"
#include "searu.h"

#ifdef __cplusplus
extern "C" {
#endif

#define MATH_MAX_LAT_N             24U
#define MATH_MAX_SNF_N             32U
#define MATH_MAX_CX_F              32U
#define MATH_CX_DIMS               5U

#define MATH_OBS_ROKHLIN_FAIL      (1U << 0U)
#define MATH_OBS_DONALDSON_FAIL    (1U << 1U)
#define MATH_OBS_FURUTA_FAIL       (1U << 2U)
#define MATH_OBS_ELEVEN_8_FAIL     (1U << 3U)
#define MATH_OBS_TOPO_VALID        (1U << 4U)
#define MATH_OBS_SMOOTH_ADMISSIBLE (1U << 5U)

#define MATH_LGROUP_TRIVIAL        UINT32_C(0)
#define MATH_LGROUP_Z              UINT32_C(1)
#define MATH_LGROUP_Z2             UINT32_C(2)

#define MATH_LAT_E8                UINT32_C(0)
#define MATH_LAT_NEG_E8            UINT32_C(1)
#define MATH_LAT_H                 UINT32_C(2)
#define MATH_LAT_CP2               UINT32_C(3)
#define MATH_LAT_S2XS2             UINT32_C(4)
#define MATH_LAT_ENRIQUES          UINT32_C(5)
#define MATH_LAT_K3                UINT32_C(6)
#define MATH_LAT_2E8               UINT32_C(7)
#define MATH_LAT_COUNT             UINT32_C(8)

#define MATH_CX_S2                 UINT32_C(0)
#define MATH_CX_T2                 UINT32_C(1)
#define MATH_CX_RP2                UINT32_C(2)
#define MATH_CX_KLEIN              UINT32_C(3)
#define MATH_CX_S3                 UINT32_C(4)
#define MATH_CX_S4                 UINT32_C(5)
#define MATH_CX_COUNT              UINT32_C(6)

typedef struct {
    uint32_t rows;
    uint32_t cols;
    uint32_t rank;
    uint32_t torsion_count;
    int64_t inv_factors[MATH_MAX_SNF_N];
    uint64_t torsion[MATH_MAX_SNF_N];
} math_snf_res_t;

typedef struct {
    uint32_t n;
    uint32_t b_plus;
    uint32_t b_minus;
    uint32_t nullity;
    uint32_t is_symmetric;
    uint32_t is_even;
    uint32_t is_definite;
    uint32_t is_unimodular;
    uint32_t obstruction_flags;
    int64_t det;
    int64_t signature;
    int32_t e8_copies;
    int32_t h_copies;
} math_lattice_res_t;

typedef struct {
    uint32_t max_dim;
    uint32_t f_cnt[MATH_CX_DIMS];
    int64_t d1[MATH_MAX_CX_F * MATH_MAX_CX_F];
    int64_t d2[MATH_MAX_CX_F * MATH_MAX_CX_F];
    int64_t d3[MATH_MAX_CX_F * MATH_MAX_CX_F];
    int64_t d4[MATH_MAX_CX_F * MATH_MAX_CX_F];
} math_complex_t;

typedef struct {
    uint32_t max_dim;
    uint32_t chain_sq_ok;
    uint32_t euler_poincare_ok;
    uint32_t torsion_count;
    int32_t euler_f;
    int32_t euler_b;
    uint32_t betti[MATH_CX_DIMS];
    uint32_t torsion_dim[MATH_MAX_SNF_N];
    uint64_t torsion_order[MATH_MAX_SNF_N];
} math_homology_res_t;

typedef struct {
    uint32_t orientable;
    uint32_t genus_or_crosscap;
    uint32_t valid;
    int32_t chi;
} math_surface_res_t;

typedef struct {
    uint32_t dim;
    uint32_t pi1_trivial;
    uint32_t l_group_kind;
    uint32_t exotic_spheres;
    uint32_t decidable_class;
    uint32_t smooth_h_cobordism_ok;
    uint32_t markov_nogo;
    uint32_t pad;
} math_surgery_res_t;

uint64_t math_udivmod_u64(uint64_t num, uint64_t den, uint64_t *rem_out);
int64_t math_sdiv_i64(int64_t a, int64_t b);
uint64_t math_gcd_u64(uint64_t a, uint64_t b);
int64_t math_xgcd_i64(int64_t a, int64_t b, int64_t *x_out, int64_t *y_out);

int math_bareiss_det_i64(const int64_t *mat, uint32_t n, int64_t *det_out);
int math_snf_i64(const int64_t *mat, uint32_t rows, uint32_t cols, math_snf_res_t *out);
int math_compute_homology(const math_complex_t *cx, math_homology_res_t *out);
int math_classify_lattice(const int64_t *mat, uint32_t n, math_lattice_res_t *out);
int math_classify_surface(uint32_t orientable, int32_t chi, math_surface_res_t *out);
int math_classify_manifold_dim(uint32_t dim, uint32_t pi1_trivial, math_surgery_res_t *out);

int math_preset_lattice(uint32_t preset_id, int64_t *mat_out, uint32_t *n_out);
int math_preset_complex(uint32_t preset_id, math_complex_t *cx_out);

uint64_t math_fnv1a_u64(const void *data, size_t len);
void math_arena_record_lattice(MathArenaMap *map, uint32_t slot_idx, const math_lattice_res_t *r);
void math_arena_record_homology(MathArenaMap *map, uint32_t slot_idx, const math_homology_res_t *r);
void math_arena_record_surgery(MathArenaMap *map, uint32_t slot_idx, const math_surgery_res_t *r,
                               uint64_t mdl_inv_bits, uint64_t mdl_tri_bits);

#ifdef __cplusplus
}
#endif

#endif /* MATH_CORE_H */
