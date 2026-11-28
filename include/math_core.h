/* SPDX-License-Identifier: MIT */
#ifndef MATH_CORE_H
#define MATH_CORE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "flow.h"
#include "math_schema_abi.h"
#include "math_wire.h"
#include "searu.h"

#ifdef __cplusplus
extern "C" {
#endif

#define MATH_MAX_LAT_N             24U
#define MATH_MAX_SNF_N             32U
#define MATH_MAX_CX_F              32U
#define MATH_CX_DIMS               5U
#define MATH_MAX_PERM_N            10U
#define MATH_MAX_QUAD_N            8U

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

#define MATH_KNOT_UNKNOT           UINT32_C(0)
#define MATH_KNOT_TREFOIL          UINT32_C(1)
#define MATH_KNOT_FIGURE8          UINT32_C(2)
#define MATH_KNOT_TWIST52          UINT32_C(3)
#define MATH_KNOT_COUNT            UINT32_C(4)

#define MATH_LIE_A1                UINT32_C(0)
#define MATH_LIE_A2                UINT32_C(1)
#define MATH_LIE_A3                UINT32_C(2)
#define MATH_LIE_A4                UINT32_C(3)
#define MATH_LIE_A5                UINT32_C(4)
#define MATH_LIE_A6                UINT32_C(5)
#define MATH_LIE_A7                UINT32_C(6)
#define MATH_LIE_A8                UINT32_C(7)
#define MATH_LIE_B2                UINT32_C(8)
#define MATH_LIE_B3                UINT32_C(9)
#define MATH_LIE_B4                UINT32_C(10)
#define MATH_LIE_C3                UINT32_C(11)
#define MATH_LIE_D4                UINT32_C(12)
#define MATH_LIE_D5                UINT32_C(13)
#define MATH_LIE_D6                UINT32_C(14)
#define MATH_LIE_E6                UINT32_C(15)
#define MATH_LIE_E7                UINT32_C(16)
#define MATH_LIE_E8                UINT32_C(17)
#define MATH_LIE_F4                UINT32_C(18)
#define MATH_LIE_G2                UINT32_C(19)
#define MATH_LIE_COUNT             UINT32_C(20)

#define MATH_PERM_J4               UINT32_C(0)
#define MATH_PERM_J5               UINT32_C(1)
#define MATH_PERM_J6               UINT32_C(2)
#define MATH_PERM_E8               UINT32_C(3)
#define MATH_PERM_ID4              UINT32_C(4)
#define MATH_PERM_COUNT            UINT32_C(5)

#define MATH_TIER_DOOMSDAY         UINT32_C(1)
#define MATH_TIER_POSTQUANTUM      UINT32_C(2)
#define MATH_TIER_NICHE_LOCKS      UINT32_C(3)
#define MATH_TIER_TEXTBOOK         UINT32_C(4)
#define MATH_TIER_MILLENNIUM       UINT32_C(5)
#define MATH_TIER_NUMBERPHILE      UINT32_C(6)
#define MATH_FRONTIER_COUNT        UINT32_C(25)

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

typedef struct {
    int64_t alex_c2;
    int64_t alex_c1;
    int64_t alex_c0;
    int64_t alex_at_1;
    int64_t alex_at_neg1;
    int64_t knot_det_signed;
    int32_t signature;
    uint32_t is_chiral_witness;
    uint32_t skew_unit_ok;
    uint32_t thurston_geometries;
} math_knot_res_t;

typedef struct {
    uint32_t lie_id;
    uint32_t rank;
    uint32_t coxeter;
    uint32_t root_count;
    uint32_t lie_dim;
    uint32_t is_simply_laced;
    uint32_t is_unimodular;
    uint32_t kostant_ok;
    int64_t cartan_det;
} math_lie_res_t;

typedef struct {
    uint32_t n;
    uint32_t split_witness;
    int64_t perm_val;
    int64_t det_val;
} math_perm_det_res_t;

typedef struct {
    uint64_t p;
    uint64_t q;
    uint64_t n;
    uint64_t phi;
    uint64_t e;
    uint64_t d;
    uint64_t msg;
    uint64_t cipher;
    uint64_t recovered;
    uint32_t roundtrip_ok;
    uint32_t pad;
} math_rsa_res_t;

typedef struct {
    uint8_t input[4];
    uint8_t mixed[4];
    uint8_t unmixed[4];
    uint32_t roundtrip_ok;
} math_aes_mix_res_t;

typedef struct {
    uint32_t input[4];
    uint32_t mixed[4];
    uint32_t unmixed[4];
    uint32_t roundtrip_ok;
} math_chacha_res_t;

typedef struct {
    uint64_t start_n;
    uint64_t peak_val;
    uint32_t steps;
    uint32_t reached_one;
} math_collatz_res_t;

typedef struct {
    uint64_t even_n;
    uint64_t p;
    uint64_t q;
    uint32_t found;
    uint32_t pad;
} math_goldbach_res_t;

typedef struct {
    uint32_t problem_id;
    uint32_t tier;
    uint32_t verified_witness;
    uint32_t code;
    const char *symbol;
    const char *name;
} math_frontier_res_t;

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

int math_preset_knot(uint32_t preset_id, int64_t seifert_out[4]);
int math_classify_knot_seifert(const int64_t seifert[4], math_knot_res_t *out);
int math_preset_lie_cartan(uint32_t lie_id, int64_t *mat_out, uint32_t *rank_out,
                           uint32_t *coxeter_out, uint32_t *dim_out, uint32_t *simply_laced_out);
int math_classify_lie(uint32_t lie_id, math_lie_res_t *out);
int math_ryser_perm_i64(const int64_t *mat, uint32_t n, int64_t *perm_out);
int math_preset_perm_mat(uint32_t preset_id, int64_t *mat_out, uint32_t *n_out);
int math_compare_perm_det(const int64_t *mat, uint32_t n, math_perm_det_res_t *out);
uint64_t math_tensor_price_cut_lb(uint64_t bits, uint64_t min_dist);

uint64_t math_fnv1a_u64(const void *data, size_t len);
void math_arena_record_lattice(MathArenaMap *map, uint32_t slot_idx, const math_lattice_res_t *r);
void math_arena_record_homology(MathArenaMap *map, uint32_t slot_idx, const math_homology_res_t *r);
void math_arena_record_surgery(MathArenaMap *map, uint32_t slot_idx, const math_surgery_res_t *r,
                               uint64_t mdl_inv_bits, uint64_t mdl_tri_bits);
void math_arena_record_atlas(MathArenaMap *map, uint32_t slot_idx, const math_knot_res_t *kr,
                             const math_lie_res_t *lr, const math_perm_det_res_t *pr,
                             uint32_t quadrant);

uint8_t math_gf256_mul(uint8_t a, uint8_t b);
int math_aes_mix_roundtrip(const uint8_t in_col[4], math_aes_mix_res_t *out);
void math_chacha20_qr(uint32_t st[4]);
void math_chacha20_qr_inv(uint32_t st[4]);
uint8_t math_keccak_chi_row(uint8_t row5);
uint32_t math_keccak_chi_is_bijective(void);
uint64_t math_modmul_u64(uint64_t a, uint64_t b, uint64_t mod);
uint64_t math_modpow_u64(uint64_t base, uint64_t exp, uint64_t mod);
int math_check_rsa_toy(uint64_t p, uint64_t q, uint64_t e, uint64_t msg, math_rsa_res_t *out);
int math_collatz_steps(uint64_t n, uint32_t max_steps, math_collatz_res_t *out);
uint32_t math_is_prime_u64(uint64_t n);
int math_goldbach_split(uint64_t even_n, math_goldbach_res_t *out);
uint32_t math_count_twin_primes(uint64_t limit);
int math_classify_frontier(uint32_t problem_id, math_frontier_res_t *out);

int math_wire_encode_rec(const math_wire_rec_t *rec, uint8_t *out, size_t out_cap, size_t *out_len);
int math_wire_decode_rec(const uint8_t *in, size_t in_len, math_wire_rec_t *out);
int math_walsh_n4(uint16_t tt, int32_t out_w[16], int32_t *max_abs_out, uint32_t *parseval_out);
int math_quadform_congruence_check(uint32_t n, const int64_t *q, const int64_t *u, const int64_t *v,
                                   int64_t *lhs_out, int64_t *rhs_out);

#define MATH_MC_MAX_GATES   UINT32_C(8)
#define MATH_BENT6_C1       UINT32_C(0)
#define MATH_BENT6_C2       UINT32_C(1)
#define MATH_BENT6_C3       UINT32_C(2)
#define MATH_BENT6_C4       UINT32_C(3)
#define MATH_BENT6_COUNT    UINT32_C(4)

#define MATH_U3_PAIR_COUNT  UINT32_C(2)

#define MATH_CAPSET_N3      UINT32_C(3)
#define MATH_CAPSET_N4      UINT32_C(4)
#define MATH_CAPSET_N5      UINT32_C(5)
#define MATH_CAPSET_MAX_LEN UINT32_C(64)

typedef struct {
    uint32_t lhs_mask;
    uint32_t rhs_mask;
} math_mc_gate_t;

typedef struct {
    uint32_t num_inputs;
    uint32_t num_gates;
    uint32_t out_mask;
    uint32_t pad;
    math_mc_gate_t gates[MATH_MC_MAX_GATES];
} math_mc_circuit_t;

typedef struct {
    uint32_t class_id;
    uint32_t is_bent;
    uint32_t mc_gates;
    uint32_t circuit_ok;
    uint32_t nonlinearity;
    uint32_t alg_deg;
    uint64_t tt;
    uint64_t parseval_sum;
    uint64_t u2_sum;
    int32_t walsh[64];
} math_bent6_res_t;

typedef struct {
    uint32_t pair_id;
    uint32_t tt1;
    uint32_t tt2;
    uint32_t deg1;
    uint32_t deg2;
    uint32_t nl1;
    uint32_t nl2;
    uint32_t mc1;
    uint32_t mc2;
    uint32_t circuit1_ok;
    uint32_t circuit2_ok;
    uint32_t spectrum_match;
    uint32_t blind_spot_verified;
    uint32_t pad;
    uint64_t u2_1;
    uint64_t u2_2;
    uint64_t u3_1;
    uint64_t u3_2;
    uint64_t u3_num1;
    uint64_t u3_num2;
} math_u3_blind_spot_res_t;

typedef struct {
    uint32_t n;
    uint32_t size;
    uint32_t strictly_inc;
    uint32_t bounds_ok;
    uint32_t zero_3ap_ok;
    uint32_t is_capset;
} math_capset_res_t;

int math_fwht_u64_tt(uint32_t n, uint64_t tt, int32_t *out_w, int32_t *max_abs_out,
                     uint64_t *parseval_out, uint64_t *u2_sum_out);
uint32_t math_alg_deg_u64(uint32_t n, uint64_t tt);
int math_mc_eval_circuit(const math_mc_circuit_t *c, uint32_t x, uint32_t *bit_out);
int math_mc_circuit_matches_tt(const math_mc_circuit_t *c, uint64_t tt, uint32_t *match_out);
int math_preset_bent6(uint32_t class_id, uint64_t *tt_out, math_mc_circuit_t *circ_out);
int math_check_bent6_class(uint32_t class_id, math_bent6_res_t *out);
int math_gowers_u3_u64(uint32_t n, uint32_t tt, uint64_t *u2_out, uint64_t *u3_out,
                       uint64_t *u3_num_out);
int math_check_u3_blind_spot_pair(uint32_t pair_id, math_u3_blind_spot_res_t *out);
int math_preset_capset(uint32_t n, uint32_t *pts_out, uint32_t *len_out);
int math_check_capset(uint32_t n, const uint32_t *pts, uint32_t len, math_capset_res_t *out);

#ifdef __cplusplus
}
#endif

#endif /* MATH_CORE_H */
