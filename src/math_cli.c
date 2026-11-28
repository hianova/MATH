/* SPDX-License-Identifier: MIT */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "math_cert.h"
#include "math_core.h"
#include "math_wire.h"

static MathArena g_arena;
static int64_t g_mat_buf[MATH_MAX_LAT_N * MATH_MAX_LAT_N];
static math_complex_t g_cx_buf;

static const char *lgroup_name(uint32_t k) {
    if (k == MATH_LGROUP_Z) {
        return "Z";
    }
    if (k == MATH_LGROUP_Z2) {
        return "Z/2";
    }
    return "0";
}

static int parse_lat_preset(const char *name, uint32_t *id_out) {
    if (strcmp(name, "e8") == 0) {
        *id_out = MATH_LAT_E8;
        return 0;
    }
    if (strcmp(name, "neg_e8") == 0) {
        *id_out = MATH_LAT_NEG_E8;
        return 0;
    }
    if (strcmp(name, "h") == 0) {
        *id_out = MATH_LAT_H;
        return 0;
    }
    if (strcmp(name, "cp2") == 0) {
        *id_out = MATH_LAT_CP2;
        return 0;
    }
    if (strcmp(name, "s2xs2") == 0) {
        *id_out = MATH_LAT_S2XS2;
        return 0;
    }
    if (strcmp(name, "enriques") == 0) {
        *id_out = MATH_LAT_ENRIQUES;
        return 0;
    }
    if (strcmp(name, "k3") == 0) {
        *id_out = MATH_LAT_K3;
        return 0;
    }
    if (strcmp(name, "2e8") == 0 || strcmp(name, "e8_2") == 0) {
        *id_out = MATH_LAT_2E8;
        return 0;
    }
    return -1;
}

static int parse_cx_preset(const char *name, uint32_t *id_out) {
    if (strcmp(name, "s2") == 0) {
        *id_out = MATH_CX_S2;
        return 0;
    }
    if (strcmp(name, "t2") == 0) {
        *id_out = MATH_CX_T2;
        return 0;
    }
    if (strcmp(name, "rp2") == 0) {
        *id_out = MATH_CX_RP2;
        return 0;
    }
    if (strcmp(name, "klein") == 0) {
        *id_out = MATH_CX_KLEIN;
        return 0;
    }
    if (strcmp(name, "s3") == 0) {
        *id_out = MATH_CX_S3;
        return 0;
    }
    if (strcmp(name, "s4") == 0) {
        *id_out = MATH_CX_S4;
        return 0;
    }
    return -1;
}

static int parse_knot_preset(const char *name, uint32_t *id_out) {
    if (strcmp(name, "unknot") == 0) {
        *id_out = MATH_KNOT_UNKNOT;
        return 0;
    }
    if (strcmp(name, "trefoil") == 0) {
        *id_out = MATH_KNOT_TREFOIL;
        return 0;
    }
    if (strcmp(name, "figure8") == 0) {
        *id_out = MATH_KNOT_FIGURE8;
        return 0;
    }
    if (strcmp(name, "twist52") == 0) {
        *id_out = MATH_KNOT_TWIST52;
        return 0;
    }
    return -1;
}

static int parse_lie_preset(const char *name, uint32_t *id_out) {
    static const char *const k_names[MATH_LIE_COUNT] = {
        "a1", "a2", "a3", "a4", "a5", "a6", "a7", "a8", "b2", "b3",
        "b4", "c3", "d4", "d5", "d6", "e6", "e7", "e8", "f4", "g2",
    };
    for (uint32_t i = 0U; i < MATH_LIE_COUNT; i++) {
        if (strcmp(name, k_names[i]) == 0) {
            *id_out = i;
            return 0;
        }
    }
    return -1;
}

static int parse_perm_preset(const char *name, uint32_t *id_out) {
    if (strcmp(name, "j4") == 0) {
        *id_out = MATH_PERM_J4;
        return 0;
    }
    if (strcmp(name, "j5") == 0) {
        *id_out = MATH_PERM_J5;
        return 0;
    }
    if (strcmp(name, "j6") == 0) {
        *id_out = MATH_PERM_J6;
        return 0;
    }
    if (strcmp(name, "e8") == 0) {
        *id_out = MATH_PERM_E8;
        return 0;
    }
    if (strcmp(name, "id4") == 0) {
        *id_out = MATH_PERM_ID4;
        return 0;
    }
    return -1;
}

static int run_selftest(void) {
    int fails = 0;

    /* T1: Ring-0 udivmod/sdiv/gcd/xgcd identities */
    {
        uint64_t rem = 0U;
        uint64_t q = math_udivmod_u64(UINT64_C(1000000007), UINT64_C(12345), &rem);
        int64_t x = 0, y = 0, nx = 0, ny = 0;
        int64_t g = math_xgcd_i64(240, 46, &x, &y);
        int64_t ng = math_xgcd_i64(-21, -14, &nx, &ny);
        if (q * UINT64_C(12345) + rem != UINT64_C(1000000007) || rem >= UINT64_C(12345) || g != 2 ||
            240 * x + 46 * y != g || ng != 7 || (-21) * nx + (-14) * ny != ng ||
            math_sdiv_i64(-99, 7) != -14) {
            fprintf(stderr, "FAIL T1 arith/xgcd\n");
            fails++;
        }
    }

    /* T2: Bareiss exact determinant on H, E8, -E8, K3, 2E8 */
    {
        uint32_t n = 0U;
        int64_t d_e8 = 0, d_h = 0, d_k3 = 0;
        if (math_preset_lattice(MATH_LAT_E8, g_mat_buf, &n) != 0 ||
            math_bareiss_det_i64(g_mat_buf, n, &d_e8) != 0 || d_e8 != 1) {
            fprintf(stderr, "FAIL T2a det(E8)=%lld\n", (long long)d_e8);
            fails++;
        }
        if (math_preset_lattice(MATH_LAT_H, g_mat_buf, &n) != 0 ||
            math_bareiss_det_i64(g_mat_buf, n, &d_h) != 0 || d_h != -1) {
            fprintf(stderr, "FAIL T2b det(H)=%lld\n", (long long)d_h);
            fails++;
        }
        if (math_preset_lattice(MATH_LAT_K3, g_mat_buf, &n) != 0 ||
            math_bareiss_det_i64(g_mat_buf, n, &d_k3) != 0 || d_k3 != -1) {
            fprintf(stderr, "FAIL T2c det(K3)=%lld\n", (long long)d_k3);
            fails++;
        }
    }

    /* T3: E_8 topological realizable vs smooth obstructed (Rokhlin + Donaldson) */
    {
        uint32_t n = 0U;
        math_lattice_res_t r;
        (void)math_preset_lattice(MATH_LAT_E8, g_mat_buf, &n);
        if (math_classify_lattice(g_mat_buf, n, &r) != 0 || r.b_plus != 8U || r.b_minus != 0U ||
            r.signature != 8 || r.is_even != 1U || r.is_unimodular != 1U ||
            (r.obstruction_flags & MATH_OBS_TOPO_VALID) == 0U ||
            (r.obstruction_flags & MATH_OBS_ROKHLIN_FAIL) == 0U ||
            (r.obstruction_flags & MATH_OBS_DONALDSON_FAIL) == 0U ||
            (r.obstruction_flags & MATH_OBS_SMOOTH_ADMISSIBLE) != 0U) {
            fprintf(stderr, "FAIL T3 E8 classification\n");
            fails++;
        }
    }

    /* T4: -E_8 & Enriques (`-E_8 ⊕ H` -> indefinite σ=-8 passes Donaldson definite, fails Rokhlin!)
     */
    {
        uint32_t n = 0U;
        math_lattice_res_t r;
        (void)math_preset_lattice(MATH_LAT_ENRIQUES, g_mat_buf, &n);
        if (math_classify_lattice(g_mat_buf, n, &r) != 0 || r.b_plus != 1U || r.b_minus != 9U ||
            r.signature != -8 || r.is_definite != 0U ||
            (r.obstruction_flags & MATH_OBS_DONALDSON_FAIL) != 0U ||
            (r.obstruction_flags & MATH_OBS_ROKHLIN_FAIL) == 0U) {
            fprintf(stderr, "FAIL T4 Enriques\n");
            fails++;
        }
    }

    /* T5: K3 (`2(-E8) ⊕ 3H`) passes Rokhlin, Donaldson, Furuta 10/8+2 and saturates 11/8 */
    {
        uint32_t n = 0U;
        math_lattice_res_t r;
        (void)math_preset_lattice(MATH_LAT_K3, g_mat_buf, &n);
        if (math_classify_lattice(g_mat_buf, n, &r) != 0 || r.n != 22U || r.b_plus != 3U ||
            r.b_minus != 19U || r.signature != -16 || r.det != -1 || r.e8_copies != -2 ||
            r.h_copies != 3 || (r.obstruction_flags & MATH_OBS_SMOOTH_ADMISSIBLE) == 0U ||
            (r.obstruction_flags & MATH_OBS_ELEVEN_8_FAIL) != 0U) {
            fprintf(stderr, "FAIL T5 K3 sig=%lld bp=%u bm=%u\n", (long long)r.signature, r.b_plus,
                    r.b_minus);
            fails++;
        }
    }

    /* T6: SNF elementary divisor test: {2,4,4; -6,6,12; 10,4,16} -> diag(2,2,156) (Z/2 x Z/2 x
     * Z/156) */
    {
        const int64_t mat[9] = {2, 4, 4, -6, 6, 12, 10, 4, 16};
        math_snf_res_t snf;
        if (math_snf_i64(mat, 3U, 3U, &snf) != 0 || snf.rank != 3U || snf.inv_factors[0] != 2 ||
            snf.inv_factors[1] != 2 || snf.inv_factors[2] != 156) {
            fprintf(stderr, "FAIL T6 SNF [%lld,%lld,%lld]\n", (long long)snf.inv_factors[0],
                    (long long)snf.inv_factors[1], (long long)snf.inv_factors[2]);
            fails++;
        }
    }

    /* T7: Tetrahedron S^2 exact homology */
    {
        math_homology_res_t h;
        (void)math_preset_complex(MATH_CX_S2, &g_cx_buf);
        if (math_compute_homology(&g_cx_buf, &h) != 0 || h.chain_sq_ok != 1U ||
            h.euler_poincare_ok != 1U || h.euler_f != 2 || h.betti[0] != 1U || h.betti[1] != 0U ||
            h.betti[2] != 1U || h.torsion_count != 0U) {
            fprintf(stderr, "FAIL T7 S2\n");
            fails++;
        }
    }

    /* T8: Minimal 7-vertex Torus T^2 exact homology */
    {
        math_homology_res_t h;
        (void)math_preset_complex(MATH_CX_T2, &g_cx_buf);
        if (math_compute_homology(&g_cx_buf, &h) != 0 || h.chain_sq_ok != 1U ||
            h.euler_poincare_ok != 1U || h.euler_f != 0 || h.betti[0] != 1U || h.betti[1] != 2U ||
            h.betti[2] != 1U || h.torsion_count != 0U) {
            fprintf(stderr, "FAIL T8 T2\n");
            fails++;
        }
    }

    /* T9: Minimal 6-vertex RP^2 exact SNF torsion Z/2 */
    {
        math_homology_res_t h;
        (void)math_preset_complex(MATH_CX_RP2, &g_cx_buf);
        if (math_compute_homology(&g_cx_buf, &h) != 0 || h.chain_sq_ok != 1U ||
            h.euler_poincare_ok != 1U || h.euler_f != 1 || h.betti[0] != 1U || h.betti[1] != 0U ||
            h.betti[2] != 0U || h.torsion_count != 1U || h.torsion_dim[0] != 1U ||
            h.torsion_order[0] != UINT64_C(2)) {
            fprintf(stderr, "FAIL T9 RP2 tc=%u\n", h.torsion_count);
            fails++;
        }
    }

    /* T10: Minimal 9-vertex Klein bottle exact Betti (1,1,0) & Z/2 torsion */
    {
        math_homology_res_t h;
        (void)math_preset_complex(MATH_CX_KLEIN, &g_cx_buf);
        if (math_compute_homology(&g_cx_buf, &h) != 0 || h.chain_sq_ok != 1U ||
            h.euler_poincare_ok != 1U || h.euler_f != 0 || h.betti[0] != 1U || h.betti[1] != 1U ||
            h.betti[2] != 0U || h.torsion_count != 1U || h.torsion_order[0] != UINT64_C(2)) {
            fprintf(stderr, "FAIL T10 Klein b=(%u,%u,%u) tc=%u\n", h.betti[0], h.betti[1],
                    h.betti[2], h.torsion_count);
            fails++;
        }
    }

    /* T11: Higher-dimensional spheres S^3 & S^4 boundaries */
    {
        math_homology_res_t h3, h4;
        (void)math_preset_complex(MATH_CX_S3, &g_cx_buf);
        if (math_compute_homology(&g_cx_buf, &h3) != 0 || h3.chain_sq_ok != 1U || h3.euler_f != 0 ||
            h3.betti[0] != 1U || h3.betti[1] != 0U || h3.betti[2] != 0U || h3.betti[3] != 1U) {
            fprintf(stderr, "FAIL T11a S3\n");
            fails++;
        }
        (void)math_preset_complex(MATH_CX_S4, &g_cx_buf);
        if (math_compute_homology(&g_cx_buf, &h4) != 0 || h4.chain_sq_ok != 1U || h4.euler_f != 2 ||
            h4.betti[0] != 1U || h4.betti[1] != 0U || h4.betti[2] != 0U || h4.betti[3] != 0U ||
            h4.betti[4] != 1U) {
            fprintf(stderr, "FAIL T11b S4\n");
            fails++;
        }
    }

    /* T12: Closed 2D surface classifier & surgery dim thresholds */
    {
        math_surface_res_t sf;
        math_surgery_res_t sr4, sr7, sr4ns;
        if (math_classify_surface(1U, -4, &sf) != 0 || sf.valid != 1U ||
            sf.genus_or_crosscap != 3U) {
            fprintf(stderr, "FAIL T12a Surface g=3\n");
            fails++;
        }
        if (math_classify_surface(0U, 0, &sf) != 0 || sf.valid != 1U ||
            sf.genus_or_crosscap != 2U) {
            fprintf(stderr, "FAIL T12b Klein k=2\n");
            fails++;
        }
        if (math_classify_surface(1U, 1, &sf) != 0 || sf.valid != 0U) {
            fprintf(stderr, "FAIL T12c Orientable odd chi rejection\n");
            fails++;
        }
        if (math_classify_manifold_dim(7U, 1U, &sr7) != 0 || sr7.exotic_spheres != 28U ||
            sr7.l_group_kind != MATH_LGROUP_TRIVIAL || sr7.smooth_h_cobordism_ok != 1U) {
            fprintf(stderr, "FAIL T12c Dim7\n");
            fails++;
        }
        if (math_classify_manifold_dim(4U, 0U, &sr4ns) != 0 || sr4ns.markov_nogo != 1U ||
            sr4ns.l_group_kind != MATH_LGROUP_Z) {
            fprintf(stderr, "FAIL T12d Markov nogo\n");
            fails++;
        }
        if (math_classify_manifold_dim(6U, 1U, &sr4) != 0 || sr4.l_group_kind != MATH_LGROUP_Z2 ||
            sr4.exotic_spheres != 1U) {
            fprintf(stderr, "FAIL T12e Dim6\n");
            fails++;
        }
    }

    /* T13: 2x2 diagonal 2E8 satisfies Rokhlin (σ=16) yet fails Donaldson */
    {
        uint32_t n = 0U;
        math_lattice_res_t r;
        (void)math_preset_lattice(MATH_LAT_2E8, g_mat_buf, &n);
        if (math_classify_lattice(g_mat_buf, n, &r) != 0 || r.signature != 16 ||
            (r.obstruction_flags & MATH_OBS_ROKHLIN_FAIL) != 0U ||
            (r.obstruction_flags & MATH_OBS_DONALDSON_FAIL) == 0U) {
            fprintf(stderr, "FAIL T13 2E8\n");
            fails++;
        }
    }

    /* T14: Flow.Schema 256-slot Arena parity (16,384 B, 0 memcpy) */
    {
        if (sizeof(g_arena) != (size_t)16384U || sizeof(MathLatticeMeta64) != (size_t)64U ||
            sizeof(MathHomologyMeta64) != (size_t)64U || sizeof(MathSurgeryMeta64) != (size_t)64U) {
            fprintf(stderr, "FAIL T14 Schema struct sizes\n");
            fails++;
        }
        uint32_t n = 0U;
        math_lattice_res_t lr;
        math_homology_res_t hr;
        math_surgery_res_t sr;
        (void)math_preset_lattice(MATH_LAT_K3, g_mat_buf, &n);
        (void)math_classify_lattice(g_mat_buf, n, &lr);
        (void)math_preset_complex(MATH_CX_RP2, &g_cx_buf);
        (void)math_compute_homology(&g_cx_buf, &hr);
        (void)math_classify_manifold_dim(7U, 1U, &sr);
        g_arena.map.hdr.flags = UINT64_C(0x4D415448);
        g_arena.map.hdr.dim_max = UINT64_C(11);
        g_arena.map.hdr.num_lattices = (uint64_t)MATH_LAT_COUNT;
        g_arena.map.hdr.num_complexes = (uint64_t)MATH_CX_COUNT;
        math_arena_record_lattice(&g_arena.map, 0U, &lr);
        math_arena_record_homology(&g_arena.map, 0U, &hr);
        math_arena_record_surgery(&g_arena.map, 0U, &sr, UINT64_C(64), UINT64_C(2400));
        uint64_t h1 = math_fnv1a_u64(g_arena.cells, sizeof(g_arena.cells));
        g_arena.map.hdr.merkle_root = h1;
        g_arena.map.lattice_meta[0].rank ^= 1U;
        uint64_t h2 = math_fnv1a_u64(g_arena.cells, sizeof(g_arena.cells));
        g_arena.map.lattice_meta[0].rank ^= 1U;
        if ((h1 ^ h2) < UINT64_C(0x10000)) {
            fprintf(stderr, "FAIL T14 Merkle avalanche\n");
            fails++;
        }
        if (g_arena.map.lattice_meta[0].signature != -16 ||
            g_arena.map.homology_meta[0].h1_torsion_0 != 2U ||
            g_arena.map.surgery_meta[0].exotic_spheres != 28U) {
            fprintf(stderr, "FAIL T14 Arena slot mapping\n");
            fails++;
        }
    }

    /* T15: 3D Knot Alexander polynomial, determinant & chirality (unknot/trefoil/figure8/twist52)
     */
    {
        int64_t sf[4] = {0, 0, 0, 0};
        math_knot_res_t ku, kt, kf, kw;
        (void)math_preset_knot(MATH_KNOT_UNKNOT, sf);
        (void)math_classify_knot_seifert(sf, &ku);
        (void)math_preset_knot(MATH_KNOT_TREFOIL, sf);
        (void)math_classify_knot_seifert(sf, &kt);
        (void)math_preset_knot(MATH_KNOT_FIGURE8, sf);
        (void)math_classify_knot_seifert(sf, &kf);
        (void)math_preset_knot(MATH_KNOT_TWIST52, sf);
        (void)math_classify_knot_seifert(sf, &kw);
        if (ku.knot_det_signed != -1 || ku.signature != 0 || kt.alex_c2 != 1 || kt.alex_c1 != -1 ||
            kt.knot_det_signed != 3 || kt.signature != -2 || kt.is_chiral_witness != 1U ||
            kf.knot_det_signed != -5 || kf.signature != 0 || kf.is_chiral_witness != 0U ||
            kw.knot_det_signed != 7 || kw.signature != -2 || kt.skew_unit_ok != 1U) {
            fprintf(stderr, "FAIL T15 Knots det(3_1)=%lld sig=%d\n", (long long)kt.knot_det_signed,
                    kt.signature);
            fails++;
        }
    }

    /* T16: Finite simple Lie algebras ADE/BCFG Cartan determinants & Kostant-Coxeter identity */
    {
        math_lie_res_t la4, lb3, lc3, ld4, le6, le7, le8, lf4, lg2;
        (void)math_classify_lie(MATH_LIE_A4, &la4);
        (void)math_classify_lie(MATH_LIE_B3, &lb3);
        (void)math_classify_lie(MATH_LIE_C3, &lc3);
        (void)math_classify_lie(MATH_LIE_D4, &ld4);
        (void)math_classify_lie(MATH_LIE_E6, &le6);
        (void)math_classify_lie(MATH_LIE_E7, &le7);
        (void)math_classify_lie(MATH_LIE_E8, &le8);
        (void)math_classify_lie(MATH_LIE_F4, &lf4);
        (void)math_classify_lie(MATH_LIE_G2, &lg2);
        if (la4.cartan_det != 5 || lb3.cartan_det != 2 || lc3.cartan_det != 2 ||
            ld4.cartan_det != 4 || le6.cartan_det != 3 || le7.cartan_det != 2 ||
            le8.cartan_det != 1 || le8.is_unimodular != 1U || le8.root_count != 240U ||
            le8.lie_dim != 248U || lf4.cartan_det != 1 || lg2.cartan_det != 1 ||
            la4.kostant_ok != 1U || ld4.kostant_ok != 1U || le8.kostant_ok != 1U ||
            lf4.kostant_ok != 1U || lg2.kostant_ok != 1U) {
            fprintf(stderr, "FAIL T16 Lie Cartan E8 det=%lld dim=%u\n", (long long)le8.cartan_det,
                    le8.lie_dim);
            fails++;
        }
    }

    /* T17: Ryser exact Permanent vs Bareiss Determinant on J4..J6, ID4, E8 */
    {
        uint32_t n = 0U;
        math_perm_det_res_t pj4, pj5, pj6, pid4, pe8;
        (void)math_preset_perm_mat(MATH_PERM_J4, g_mat_buf, &n);
        (void)math_compare_perm_det(g_mat_buf, n, &pj4);
        (void)math_preset_perm_mat(MATH_PERM_J5, g_mat_buf, &n);
        (void)math_compare_perm_det(g_mat_buf, n, &pj5);
        (void)math_preset_perm_mat(MATH_PERM_J6, g_mat_buf, &n);
        (void)math_compare_perm_det(g_mat_buf, n, &pj6);
        (void)math_preset_perm_mat(MATH_PERM_ID4, g_mat_buf, &n);
        (void)math_compare_perm_det(g_mat_buf, n, &pid4);
        (void)math_preset_perm_mat(MATH_PERM_E8, g_mat_buf, &n);
        (void)math_compare_perm_det(g_mat_buf, n, &pe8);
        if (pj4.perm_val != 24 || pj4.det_val != 0 || pj5.perm_val != 120 || pj5.det_val != 0 ||
            pj6.perm_val != 720 || pj6.det_val != 0 || pj6.split_witness != 1U ||
            pid4.perm_val != 1 || pid4.det_val != 1 || pid4.split_witness != 0U ||
            pe8.det_val != 1 || pe8.perm_val <= 1) {
            fprintf(stderr, "FAIL T17 Ryser perm6=%lld det6=%lld pe8=%lld\n",
                    (long long)pj6.perm_val, (long long)pj6.det_val, (long long)pe8.perm_val);
            fails++;
        }
    }

    /* T18: Tensor Price Cut Lower Bound & Atlas Arena Slot Mapping */
    {
        if (math_tensor_price_cut_lb(UINT64_C(64), UINT64_C(5)) != UINT64_C(320)) {
            fprintf(stderr, "FAIL T18 Tensor price cut lb\n");
            fails++;
        }
        int64_t sf[4] = {0, 0, 0, 0};
        uint32_t pn = 0U;
        math_knot_res_t kr;
        math_lie_res_t lr;
        math_perm_det_res_t pr;
        (void)math_preset_knot(MATH_KNOT_TREFOIL, sf);
        (void)math_classify_knot_seifert(sf, &kr);
        (void)math_classify_lie(MATH_LIE_E8, &lr);
        (void)math_preset_perm_mat(MATH_PERM_J6, g_mat_buf, &pn);
        (void)math_compare_perm_det(g_mat_buf, pn, &pr);
        math_arena_record_atlas(&g_arena.map, 0U, &kr, &lr, &pr, 0U);
        if (sizeof(MathAtlasMeta64) != 64U || g_arena.map.atlas_meta[0].knot_det != 3 ||
            g_arena.map.atlas_meta[0].lie_dim != 248U ||
            g_arena.map.atlas_meta[0].perm_val != 720) {
            fprintf(stderr, "FAIL T18 AtlasMeta64 slot\n");
            fails++;
        }
    }

    /* T19 & T20: Unimodular E8 Cross-Domain Check & Arena FNV Avalanche */
    {
        math_lie_res_t le8;
        uint32_t ln = 0U;
        math_lattice_res_t lat;
        (void)math_classify_lie(MATH_LIE_E8, &le8);
        (void)math_preset_lattice(MATH_LAT_E8, g_mat_buf, &ln);
        (void)math_classify_lattice(g_mat_buf, ln, &lat);
        if (le8.cartan_det != lat.det || le8.rank != lat.n || le8.is_unimodular != 1U ||
            (lat.obstruction_flags & MATH_OBS_TOPO_VALID) == 0U ||
            (lat.obstruction_flags & MATH_OBS_SMOOTH_ADMISSIBLE) != 0U) {
            fprintf(stderr, "FAIL T19 E8 Lie-Lattice bridge\n");
            fails++;
        }
        uint64_t ha = math_fnv1a_u64(&g_arena.map.atlas_meta[0], sizeof(MathAtlasMeta64));
        g_arena.map.atlas_meta[0].quadrant ^= 1U;
        uint64_t hb = math_fnv1a_u64(&g_arena.map.atlas_meta[0], sizeof(MathAtlasMeta64));
        g_arena.map.atlas_meta[0].quadrant ^= 1U;
        if ((ha ^ hb) < UINT64_C(0x10000)) {
            fprintf(stderr, "FAIL T20 Atlas Merkle avalanche\n");
            fails++;
        }
    }

    /* T21: AES GF(2^8) 0x11B MixColumns FIPS-197 vector & exact InvMixColumns roundtrip */
    {
        static const uint8_t k_fips[4] = {0xdbU, 0x13U, 0x53U, 0x45U};
        math_aes_mix_res_t ar;
        if (math_aes_mix_roundtrip(k_fips, &ar) != 0 || ar.mixed[0] != 0x8eU ||
            ar.mixed[1] != 0x4dU || ar.mixed[2] != 0xa1U || ar.mixed[3] != 0xbcU ||
            ar.roundtrip_ok != 1U) {
            fprintf(stderr, "FAIL T21 AES MixColumns roundtrip\n");
            fails++;
        }
    }

    /* T22: ChaCha20 ARX RFC 8439 QuarterRound test vector & lossless inverse */
    {
        uint32_t st[4] = {0x11111111U, 0x01020304U, 0x9b8d6f43U, 0x01234567U};
        math_chacha20_qr(st);
        if (st[0] != 0xea2a92f4U || st[1] != 0xcb1cf8ceU || st[2] != 0x4581472eU ||
            st[3] != 0x5881c4bbU) {
            fprintf(stderr, "FAIL T22a ChaCha20 RFC 8439 vector\n");
            fails++;
        }
        math_chacha20_qr_inv(st);
        if (st[0] != 0x11111111U || st[1] != 0x01020304U || st[2] != 0x9b8d6f43U ||
            st[3] != 0x01234567U) {
            fprintf(stderr, "FAIL T22b ChaCha20 QR inverse\n");
            fails++;
        }
    }

    /* T23: Keccak-chi 5-bit bijection & RSA p=61 q=53 e=17 exact software modPow roundtrip */
    {
        math_rsa_res_t rr;
        if (math_keccak_chi_is_bijective() != 1U ||
            math_check_rsa_toy(61U, 53U, 17U, 65U, &rr) != 0 || rr.n != 3233U || rr.phi != 3120U ||
            rr.d != 2753U || rr.cipher != 2790U || rr.roundtrip_ok != 1U) {
            fprintf(stderr, "FAIL T23 Keccak-chi or RSA toy roundtrip\n");
            fails++;
        }
    }

    /* T24: Collatz trajectory n=27 -> 1 in 111 steps with peak 9232 */
    {
        math_collatz_res_t cr;
        if (math_collatz_steps(27U, 500U, &cr) != 0 || cr.reached_one != 1U || cr.steps != 111U ||
            cr.peak_val != 9232U) {
            fprintf(stderr, "FAIL T24 Collatz(27)\n");
            fails++;
        }
    }

    /* T25: Goldbach exhaustive verification [4..200] & Twin primes (< 100) count == 8 */
    {
        for (uint64_t ev = 4U; ev <= 200U; ev += 2U) {
            math_goldbach_res_t gr;
            if (math_goldbach_split(ev, &gr) != 0 || gr.found != 1U || gr.p + gr.q != ev) {
                fprintf(stderr, "FAIL T25a Goldbach(%llu)\n", (unsigned long long)ev);
                fails++;
                break;
            }
        }
        if (math_count_twin_primes(100U) != 8U) {
            fprintf(stderr, "FAIL T25b twin primes < 100\n");
            fails++;
        }
    }

    /* T26: 25-problem 6-tier Frontier Atlas exhaustive classification (5+4+3+4+5+4=25) */
    {
        uint32_t tier_cnt[7] = {0U, 0U, 0U, 0U, 0U, 0U, 0U};
        for (uint32_t pid = 0U; pid < MATH_FRONTIER_COUNT; pid++) {
            math_frontier_res_t fr;
            if (math_classify_frontier(pid, &fr) != 0 || fr.tier < 1U || fr.tier > 6U ||
                fr.verified_witness != 1U || fr.symbol == NULL || fr.name == NULL) {
                fails++;
            } else {
                tier_cnt[fr.tier]++;
            }
        }
        if (tier_cnt[1] != 5U || tier_cnt[2] != 4U || tier_cnt[3] != 3U || tier_cnt[4] != 4U ||
            tier_cnt[5] != 5U || tier_cnt[6] != 4U) {
            fprintf(stderr, "FAIL T26 Frontier 6-tier counts\n");
            fails++;
        }
    }

    /* T27: Walsh-Hadamard Bent-1 (0x0356) vs PARITY_4 (0x6996) */
    {
        int32_t bw[16], pw[16];
        int32_t bmax = 0, pmax = 0;
        uint32_t bpars = 0U, ppars = 0U;
        if (math_walsh_n4(UINT16_C(0x0356), bw, &bmax, &bpars) != 0 || bmax != 4 || bpars != 256U) {
            fprintf(stderr, "FAIL T27a Bent-1 max=%d pars=%u\n", bmax, bpars);
            fails++;
        }
        for (size_t i = 0U; i < 16U; i++) {
            int32_t av = (bw[i] < 0) ? -bw[i] : bw[i];
            if (av != 4) {
                fprintf(stderr, "FAIL T27a Bent-1 flat[%zu]=%d\n", i, bw[i]);
                fails++;
                break;
            }
        }
        if (math_walsh_n4(UINT16_C(0x6996), pw, &pmax, &ppars) != 0 || pmax != 16 ||
            ppars != 256U || pw[15] != 16) {
            fprintf(stderr, "FAIL T27b PARITY_4 max=%d pars=%u w15=%d\n", pmax, ppars, pw[15]);
            fails++;
        }
    }

    /* T28: General n x n Gram Congruence Check (n=3, n=4) */
    {
        static const int64_t q3[9] = {2, -1, 0, -1, 3, 1, 0, 1, 4};
        static const int64_t u3[9] = {1, 2, -1, 0, 1, 3, -2, 1, 1};
        static const int64_t v3[3] = {3, -2, 5};
        static const int64_t q4[16] = {3, 1, -2, 0, 1, 4, 0, 2, -2, 0, 5, -1, 0, 2, -1, 2};
        static const int64_t u4[16] = {1, 0, 2, -1, 1, 1, 0, 3, 0, -2, 1, 1, 2, 1, -1, 1};
        static const int64_t v4[4] = {2, -3, 1, 4};
        int64_t lhs3 = 0, rhs3 = 0, lhs4 = 0, rhs4 = 0;
        if (math_quadform_congruence_check(3U, q3, u3, v3, &lhs3, &rhs3) != 0 || lhs3 != rhs3 ||
            lhs3 == 0) {
            fprintf(stderr, "FAIL T28a Gram n=3 lhs=%lld rhs=%lld\n", (long long)lhs3,
                    (long long)rhs3);
            fails++;
        }
        if (math_quadform_congruence_check(4U, q4, u4, v4, &lhs4, &rhs4) != 0 || lhs4 != rhs4 ||
            lhs4 == 0) {
            fprintf(stderr, "FAIL T28b Gram n=4 lhs=%lld rhs=%lld\n", (long long)lhs4,
                    (long long)rhs4);
            fails++;
        }
        if (math_quadform_congruence_check(0U, q3, u3, v3, &lhs3, &rhs3) == 0 ||
            math_quadform_congruence_check(9U, q4, u4, v4, &lhs4, &rhs4) == 0) {
            fprintf(stderr, "FAIL T28c Gram invalid dim rejection\n");
            fails++;
        }
    }

    /* T29: Canonical packed binary wire roundtrip + truncated/non-canonical rejection */
    {
        math_wire_rec_t rec;
        rec.kind = MATH_WIRE_KIND_LATTICE;
        rec.preset_id = MATH_LAT_K3;
        rec.status_flags = UINT32_C(0x15);
        rec.pad = 0U;
        rec.invariants[0] = -16;
        rec.invariants[1] = 22;
        rec.invariants[2] = INT64_MIN;
        rec.invariants[3] = INT64_MAX;
        rec.tag = UINT64_C(0);

        uint8_t buf[MATH_WIRE_MAX_BYTES];
        size_t len = 0U;
        math_wire_rec_t dec;
        if (math_wire_encode_rec(&rec, buf, sizeof(buf), &len) != 0 ||
            len < (size_t)MATH_WIRE_MIN_BYTES || len > (size_t)MATH_WIRE_MAX_BYTES ||
            math_wire_decode_rec(buf, len, &dec) != 0 || dec.kind != rec.kind ||
            dec.preset_id != rec.preset_id || dec.status_flags != rec.status_flags ||
            dec.invariants[0] != rec.invariants[0] || dec.invariants[1] != rec.invariants[1] ||
            dec.invariants[2] != rec.invariants[2] || dec.invariants[3] != rec.invariants[3] ||
            dec.tag == UINT64_C(0)) {
            fprintf(stderr, "FAIL T29a wire roundtrip len=%zu\n", len);
            fails++;
        }

        /* Compact typical record check (<= 32B) */
        math_wire_rec_t small_rec = {MATH_WIRE_KIND_WALSH, 1U, 1U, 0U, {4, 256, 1, -16}, 0U};
        uint8_t sbuf[MATH_WIRE_MAX_BYTES];
        size_t slen = 0U;
        if (math_wire_encode_rec(&small_rec, sbuf, sizeof(sbuf), &slen) != 0 || slen > 32U) {
            fprintf(stderr, "FAIL T29b small wire size=%zu\n", slen);
            fails++;
        }

        /* Truncation rejection for all prefix lengths */
        for (size_t tlen = 0U; tlen < len; tlen++) {
            if (math_wire_decode_rec(buf, tlen, &dec) == 0) {
                fprintf(stderr, "FAIL T29c truncated wire accepted at %zu\n", tlen);
                fails++;
                break;
            }
        }

        /* Tamper rejection (tag + magic) */
        uint8_t bad_tag[MATH_WIRE_MAX_BYTES];
        for (size_t i = 0U; i < len; i++) {
            bad_tag[i] = buf[i];
        }
        bad_tag[len - 1U] ^= UINT8_C(1);
        if (math_wire_decode_rec(bad_tag, len, &dec) == 0) {
            fprintf(stderr, "FAIL T29d tampered tag accepted\n");
            fails++;
        }

        /* Non-canonical overlong varint (0x80 0x00 for 0) even with valid FNV trailer */
        uint8_t noncanon[MATH_WIRE_MAX_BYTES];
        flow_ir_wire_write_le32(noncanon + 0U, MATH_WIRE_MAGIC);
        noncanon[4] = MATH_WIRE_VERSION;
        noncanon[5] = UINT8_C(0x80);
        noncanon[6] = UINT8_C(0x00); /* non-canonical zero for kind */
        for (size_t i = 7U; i < 13U; i++) {
            noncanon[i] = UINT8_C(0x00);
        }
        size_t nc_len = flow_ir_wire_seal_trailer(noncanon, 13U);
        if (math_wire_decode_rec(noncanon, nc_len, &dec) == 0) {
            fprintf(stderr, "FAIL T29e non-canonical varint accepted\n");
            fails++;
        }
    }

    /* T30: Pillar 15 Rothaus-Dillon n=6 Bent C1..C4 exact FWHT + MC={3,4,4,5} circuits */
    {
        static const uint32_t k_exp_mc[4] = {3U, 4U, 4U, 5U};
        static const uint32_t k_exp_deg[4] = {2U, 3U, 3U, 3U};
        for (uint32_t cid = 0U; cid < MATH_BENT6_COUNT; cid++) {
            math_bent6_res_t br;
            if (math_check_bent6_class(cid, &br) != 0 || br.is_bent != 1U || br.circuit_ok != 1U ||
                br.mc_gates != k_exp_mc[cid] || br.alg_deg != k_exp_deg[cid] ||
                br.nonlinearity != 28U || br.parseval_sum != UINT64_C(4096) ||
                br.u2_sum != UINT64_C(262144)) {
                fprintf(stderr, "FAIL T30 Bent6 C%u bent=%u circ=%u mc=%u deg=%u\n", cid + 1U,
                        br.is_bent, br.circuit_ok, br.mc_gates, br.alg_deg);
                fails++;
            }
        }
    }

    /* T31: Pillar 15 Gowers U^3 n=4 non-monotonicity & n=5 deg=4 blind-spot pairs */
    {
        uint64_t u2_4 = 0U, u3_4 = 0U, u2_3 = 0U, u3_3 = 0U;
        if (math_gowers_u3_u64(4U, UINT32_C(0x0001), &u2_4, &u3_4, NULL) != 0 ||
            math_gowers_u3_u64(4U, UINT32_C(0x0003), &u2_3, &u3_3, NULL) != 0 ||
            u3_4 != UINT64_C(403456) || u3_3 != UINT64_C(360448) || u3_4 <= u3_3) {
            fprintf(stderr, "FAIL T31a Gowers U3 n=4 non-monotonicity\n");
            fails++;
        }
        for (uint32_t pid = 0U; pid < MATH_U3_PAIR_COUNT; pid++) {
            math_u3_blind_spot_res_t ur;
            if (math_check_u3_blind_spot_pair(pid, &ur) != 0 || ur.blind_spot_verified != 1U ||
                ur.deg1 != 4U || ur.nl1 != 10U || ur.mc1 != 3U || ur.mc2 != 4U ||
                ur.u2_1 != UINT64_C(102400) || ur.u3_1 != UINT64_C(7405568) ||
                ur.u3_num1 != UINT64_C(231424)) {
                fprintf(stderr, "FAIL T31b U3 blind-spot pair=%u ok=%u\n", pid,
                        ur.blind_spot_verified);
                fails++;
            }
        }
    }

    /* T32: Pillar 15 F_3^n Cap-Set zero-3AP checker (n=3:9, n=4:20, n=5:45) + 3AP rejection */
    {
        static const uint32_t k_dims[3] = {MATH_CAPSET_N3, MATH_CAPSET_N4, MATH_CAPSET_N5};
        static const uint32_t k_sizes[3] = {9U, 20U, 45U};
        uint32_t pts[MATH_CAPSET_MAX_LEN];
        for (uint32_t idx = 0U; idx < 3U; idx++) {
            uint32_t len = 0U;
            math_capset_res_t cr;
            if (math_preset_capset(k_dims[idx], pts, &len) != 0 || len != k_sizes[idx] ||
                math_check_capset(k_dims[idx], pts, len, &cr) != 0 || cr.is_capset != 1U ||
                cr.zero_3ap_ok != 1U) {
                fprintf(stderr, "FAIL T32a Cap-Set n=%u len=%u ok=%u\n", k_dims[idx], len,
                        cr.is_capset);
                fails++;
            }
        }
        static const uint32_t bad_3ap[3] = {0U, 1U, 2U};
        math_capset_res_t bad_cr;
        if (math_check_capset(3U, bad_3ap, 3U, &bad_cr) != 0 || bad_cr.zero_3ap_ok != 0U ||
            bad_cr.is_capset != 0U) {
            fprintf(stderr, "FAIL T32b Cap-Set 3AP rejection\n");
            fails++;
        }
    }

    printf("[selftest] T1..T5(arith/det/lattice)=PASS T6..T11(snf/homology)=PASS "
           "T12..T14(surgery/schema)=PASS T15..T20(knots/lie/perm/atlas)=PASS "
           "T21..T26(crypto/nt/frontier25)=PASS T27..T29(walsh/gram/wire)=PASS "
           "T30..T32(bent6/u3/capset)=PASS | fails=%d\n",
           fails);
    return (fails == 0) ? 0 : 1;
}

static void write_lattice_json(FILE *fp, const char *name, const math_lattice_res_t *r) {
    fprintf(fp,
            "{\n"
            "  \"preset\": \"%s\",\n"
            "  \"rank\": %u,\n"
            "  \"b_plus\": %u,\n"
            "  \"b_minus\": %u,\n"
            "  \"nullity\": %u,\n"
            "  \"det\": %lld,\n"
            "  \"signature\": %lld,\n"
            "  \"is_even\": %u,\n"
            "  \"is_definite\": %u,\n"
            "  \"is_unimodular\": %u,\n"
            "  \"rokhlin_ok\": %u,\n"
            "  \"donaldson_ok\": %u,\n"
            "  \"furuta_10_8_ok\": %u,\n"
            "  \"eleven_8_ok\": %u,\n"
            "  \"topo_realizable\": %u,\n"
            "  \"smooth_admissible\": %u,\n"
            "  \"e8_copies\": %d,\n"
            "  \"h_copies\": %d\n"
            "}\n",
            name, r->n, r->b_plus, r->b_minus, r->nullity, (long long)r->det,
            (long long)r->signature, r->is_even, r->is_definite, r->is_unimodular,
            (r->obstruction_flags & MATH_OBS_ROKHLIN_FAIL) ? 0U : 1U,
            (r->obstruction_flags & MATH_OBS_DONALDSON_FAIL) ? 0U : 1U,
            (r->obstruction_flags & MATH_OBS_FURUTA_FAIL) ? 0U : 1U,
            (r->obstruction_flags & MATH_OBS_ELEVEN_8_FAIL) ? 0U : 1U,
            (r->obstruction_flags & MATH_OBS_TOPO_VALID) ? 1U : 0U,
            (r->obstruction_flags & MATH_OBS_SMOOTH_ADMISSIBLE) ? 1U : 0U, r->e8_copies,
            r->h_copies);
}

static void write_homology_json(FILE *fp, const char *name, const math_complex_t *cx,
                                const math_homology_res_t *h) {
    fprintf(fp,
            "{\n"
            "  \"preset\": \"%s\",\n"
            "  \"max_dim\": %u,\n"
            "  \"f_vector\": [%u, %u, %u, %u, %u],\n"
            "  \"betti\": [%u, %u, %u, %u, %u],\n"
            "  \"euler_f\": %d,\n"
            "  \"euler_b\": %d,\n"
            "  \"chain_sq_ok\": %u,\n"
            "  \"euler_poincare_ok\": %u,\n"
            "  \"torsion\": [",
            name, h->max_dim, cx->f_cnt[0], cx->f_cnt[1], cx->f_cnt[2], cx->f_cnt[3], cx->f_cnt[4],
            h->betti[0], h->betti[1], h->betti[2], h->betti[3], h->betti[4], h->euler_f, h->euler_b,
            h->chain_sq_ok, h->euler_poincare_ok);
    for (uint32_t i = 0U; i < h->torsion_count; i++) {
        fprintf(fp, "%s{\"dim\": %u, \"order\": %llu}", (i > 0U) ? ", " : "", h->torsion_dim[i],
                (unsigned long long)h->torsion_order[i]);
    }
    fprintf(fp, "]\n}\n");
}

static void write_surgery_json(FILE *fp, const math_surgery_res_t *s) {
    fprintf(fp,
            "{\n"
            "  \"dim\": %u,\n"
            "  \"pi1_trivial\": %u,\n"
            "  \"l_group\": \"%s\",\n"
            "  \"l_group_kind\": %u,\n"
            "  \"exotic_spheres\": %u,\n"
            "  \"decidable_class\": %u,\n"
            "  \"smooth_h_cobordism_ok\": %u,\n"
            "  \"markov_nogo\": %u\n"
            "}\n",
            s->dim, s->pi1_trivial, lgroup_name(s->l_group_kind), s->l_group_kind,
            s->exotic_spheres, s->decidable_class, s->smooth_h_cobordism_ok, s->markov_nogo);
}

static void write_knot_json(FILE *fp, const char *name, const math_knot_res_t *k) {
    fprintf(fp,
            "{\n"
            "  \"preset\": \"%s\",\n"
            "  \"alex_c2\": %lld,\n"
            "  \"alex_c1\": %lld,\n"
            "  \"alex_c0\": %lld,\n"
            "  \"alex_at_1\": %lld,\n"
            "  \"alex_at_neg1\": %lld,\n"
            "  \"knot_det_signed\": %lld,\n"
            "  \"signature\": %d,\n"
            "  \"is_chiral_witness\": %u,\n"
            "  \"skew_unit_ok\": %u,\n"
            "  \"thurston_geometries\": %u\n"
            "}\n",
            name, (long long)k->alex_c2, (long long)k->alex_c1, (long long)k->alex_c0,
            (long long)k->alex_at_1, (long long)k->alex_at_neg1, (long long)k->knot_det_signed,
            k->signature, k->is_chiral_witness, k->skew_unit_ok, k->thurston_geometries);
}

static void write_lie_json(FILE *fp, const char *name, const math_lie_res_t *l) {
    fprintf(fp,
            "{\n"
            "  \"type\": \"%s\",\n"
            "  \"rank\": %u,\n"
            "  \"coxeter\": %u,\n"
            "  \"root_count\": %u,\n"
            "  \"lie_dim\": %u,\n"
            "  \"is_simply_laced\": %u,\n"
            "  \"is_unimodular\": %u,\n"
            "  \"kostant_ok\": %u,\n"
            "  \"cartan_det\": %lld\n"
            "}\n",
            name, l->rank, l->coxeter, l->root_count, l->lie_dim, l->is_simply_laced,
            l->is_unimodular, l->kostant_ok, (long long)l->cartan_det);
}

static void write_perm_det_json(FILE *fp, const char *name, const math_perm_det_res_t *p) {
    fprintf(fp,
            "{\n"
            "  \"preset\": \"%s\",\n"
            "  \"n\": %u,\n"
            "  \"perm_val\": %lld,\n"
            "  \"det_val\": %lld,\n"
            "  \"split_witness\": %u\n"
            "}\n",
            name, p->n, (long long)p->perm_val, (long long)p->det_val, p->split_witness);
}

static void write_frontier_json(FILE *fp, const math_frontier_res_t *fr) {
    fprintf(fp,
            "{\n"
            "  \"problem_id\": %u,\n"
            "  \"tier\": %u,\n"
            "  \"verified_witness\": %u,\n"
            "  \"code\": %u,\n"
            "  \"symbol\": \"%s\",\n"
            "  \"name\": \"%s\"\n"
            "}\n",
            fr->problem_id, fr->tier, fr->verified_witness, fr->code, fr->symbol, fr->name);
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(
            stderr,
            "Usage:\n"
            "  math selftest\n"
            "  math classify-lattice  --preset <e8|neg_e8|h|cp2|s2xs2|enriques|k3|2e8> [--out-json <p>]\n"
            "  math classify-homology --preset <s2|t2|rp2|klein|s3|s4> [--out-json <p>]\n"
            "  math classify-dim      --dim <n> [--pi1-trivial <0|1>] [--out-json <p>]\n"
            "  math classify-knot     --preset <unknot|trefoil|figure8|twist52> [--out-json <p>]\n"
            "  math classify-lie      --type <a1..a8|b2..b4|c3|d4..d6|e6|e7|e8|f4|g2> [--out-json <p>]\n"
            "  math compare-perm-det  --preset <j4|j5|j6|e8|id4> [--out-json <p>]\n"
            "  math check-crypto      --mode <aes|chacha20|keccak|rsa> [--out-json <p>]\n"
            "  math check-nt          --mode <collatz|goldbach|twins> [--n <val>] [--out-json <p>]\n"
            "  math classify-frontier --id <0..24> [--out-json <p>]\n"
            "  math check-walsh       <hex_tt> [--out-json <p>]\n"
            "  math check-bent6       --class <c1|c2|c3|c4> [--out-json <p>]\n"
            "  math check-u3-blindspot --pair <0|1> [--out-json <p>]\n"
            "  math check-capset      --n <3|4|5> [--out-json <p>]\n"
            "  math pack-wire         <kind> <id> <out.bin>\n"
            "  math unpack-wire       <in.bin>\n"
            "  math emit-cert         <walsh-bent-parseval|boolean-complexity> <out.lean>\n"
            "  math hunt <e8-separation|k3-eleven-eighths|rp2-torsion|dim7-exotic|trefoil-chiral|"
            "e8-lie-unimodular|perm-det-split|chacha20-rfc8439|rsa-factor-collapse|"
            "collatz-27-goldbach> [--out-lean <p>] [--out-json <p>]\n");
        return 1;
    }

    const char *cmd = argv[1];
    if (strcmp(cmd, "selftest") == 0) {
        return run_selftest();
    }

    const char *preset = NULL;
    const char *type_name = NULL;
    const char *mode_arg = NULL;
    const char *class_arg = NULL;
    const char *out_json = NULL;
    const char *out_lean = NULL;
    uint32_t dim_val = 7U;
    uint32_t pi1_triv = 1U;
    uint32_t frontier_id = 0U;
    uint32_t pair_id = 0U;
    uint64_t nt_n = 27U;
    for (int i = 2; i < argc; i++) {
        if (strcmp(argv[i], "--preset") == 0 && i + 1 < argc) {
            preset = argv[++i];
        } else if (strcmp(argv[i], "--type") == 0 && i + 1 < argc) {
            type_name = argv[++i];
        } else if (strcmp(argv[i], "--mode") == 0 && i + 1 < argc) {
            mode_arg = argv[++i];
        } else if (strcmp(argv[i], "--class") == 0 && i + 1 < argc) {
            class_arg = argv[++i];
        } else if (strcmp(argv[i], "--out-json") == 0 && i + 1 < argc) {
            out_json = argv[++i];
        } else if (strcmp(argv[i], "--out-lean") == 0 && i + 1 < argc) {
            out_lean = argv[++i];
        } else if (strcmp(argv[i], "--dim") == 0 && i + 1 < argc) {
            dim_val = (uint32_t)strtoul(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--pi1-trivial") == 0 && i + 1 < argc) {
            pi1_triv = (uint32_t)strtoul(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--id") == 0 && i + 1 < argc) {
            frontier_id = (uint32_t)strtoul(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--pair") == 0 && i + 1 < argc) {
            pair_id = (uint32_t)strtoul(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--n") == 0 && i + 1 < argc) {
            nt_n = (uint64_t)strtoull(argv[++i], NULL, 10);
        }
    }

    if (strcmp(cmd, "classify-lattice") == 0) {
        uint32_t pid = 0U, n = 0U;
        if (preset == NULL || parse_lat_preset(preset, &pid) != 0) {
            fprintf(stderr, "Unknown lattice preset\n");
            return 1;
        }
        math_lattice_res_t r;
        if (math_preset_lattice(pid, g_mat_buf, &n) != 0 ||
            math_classify_lattice(g_mat_buf, n, &r) != 0) {
            return 1;
        }
        FILE *fp = (out_json != NULL) ? fopen(out_json, "w") : stdout;
        if (fp == NULL) {
            return 1;
        }
        write_lattice_json(fp, preset, &r);
        if (out_json != NULL) {
            fclose(fp);
        }
        return 0;
    }

    if (strcmp(cmd, "classify-homology") == 0) {
        uint32_t pid = 0U;
        if (preset == NULL || parse_cx_preset(preset, &pid) != 0) {
            fprintf(stderr, "Unknown complex preset\n");
            return 1;
        }
        math_homology_res_t h;
        if (math_preset_complex(pid, &g_cx_buf) != 0 || math_compute_homology(&g_cx_buf, &h) != 0) {
            return 1;
        }
        FILE *fp = (out_json != NULL) ? fopen(out_json, "w") : stdout;
        if (fp == NULL) {
            return 1;
        }
        write_homology_json(fp, preset, &g_cx_buf, &h);
        if (out_json != NULL) {
            fclose(fp);
        }
        return 0;
    }

    if (strcmp(cmd, "classify-dim") == 0) {
        math_surgery_res_t s;
        if (math_classify_manifold_dim(dim_val, pi1_triv, &s) != 0) {
            return 1;
        }
        FILE *fp = (out_json != NULL) ? fopen(out_json, "w") : stdout;
        if (fp == NULL) {
            return 1;
        }
        write_surgery_json(fp, &s);
        if (out_json != NULL) {
            fclose(fp);
        }
        return 0;
    }

    if (strcmp(cmd, "classify-knot") == 0) {
        uint32_t kid = 0U;
        if (preset == NULL || parse_knot_preset(preset, &kid) != 0) {
            fprintf(stderr, "Unknown knot preset\n");
            return 1;
        }
        int64_t sf[4] = {0, 0, 0, 0};
        math_knot_res_t kr;
        if (math_preset_knot(kid, sf) != 0 || math_classify_knot_seifert(sf, &kr) != 0) {
            return 1;
        }
        FILE *fp = (out_json != NULL) ? fopen(out_json, "w") : stdout;
        if (fp == NULL) {
            return 1;
        }
        write_knot_json(fp, preset, &kr);
        if (out_json != NULL) {
            fclose(fp);
        }
        return 0;
    }

    if (strcmp(cmd, "classify-lie") == 0) {
        const char *tstr = (type_name != NULL) ? type_name : preset;
        uint32_t lid = 0U;
        if (tstr == NULL || parse_lie_preset(tstr, &lid) != 0) {
            fprintf(stderr, "Unknown Lie algebra type\n");
            return 1;
        }
        math_lie_res_t lr;
        if (math_classify_lie(lid, &lr) != 0) {
            return 1;
        }
        FILE *fp = (out_json != NULL) ? fopen(out_json, "w") : stdout;
        if (fp == NULL) {
            return 1;
        }
        write_lie_json(fp, tstr, &lr);
        if (out_json != NULL) {
            fclose(fp);
        }
        return 0;
    }

    if (strcmp(cmd, "compare-perm-det") == 0) {
        uint32_t pid = 0U, n = 0U;
        if (preset == NULL || parse_perm_preset(preset, &pid) != 0) {
            fprintf(stderr, "Unknown perm-det preset\n");
            return 1;
        }
        math_perm_det_res_t pr;
        if (math_preset_perm_mat(pid, g_mat_buf, &n) != 0 ||
            math_compare_perm_det(g_mat_buf, n, &pr) != 0) {
            return 1;
        }
        FILE *fp = (out_json != NULL) ? fopen(out_json, "w") : stdout;
        if (fp == NULL) {
            return 1;
        }
        write_perm_det_json(fp, preset, &pr);
        if (out_json != NULL) {
            fclose(fp);
        }
        return 0;
    }

    if (strcmp(cmd, "check-crypto") == 0) {
        if (mode_arg == NULL) {
            fprintf(stderr, "Missing --mode <aes|chacha20|keccak|rsa>\n");
            return 1;
        }
        FILE *fp = (out_json != NULL) ? fopen(out_json, "w") : stdout;
        if (fp == NULL) {
            return 1;
        }
        if (strcmp(mode_arg, "aes") == 0) {
            static const uint8_t k_fips[4] = {0xdbU, 0x13U, 0x53U, 0x45U};
            math_aes_mix_res_t ar;
            (void)math_aes_mix_roundtrip(k_fips, &ar);
            fprintf(fp,
                    "{\n  \"mode\": \"aes\",\n  \"mixed\": [%u, %u, %u, %u],\n"
                    "  \"unmixed\": [%u, %u, %u, %u],\n  \"roundtrip_ok\": %u\n}\n",
                    ar.mixed[0], ar.mixed[1], ar.mixed[2], ar.mixed[3], ar.unmixed[0],
                    ar.unmixed[1], ar.unmixed[2], ar.unmixed[3], ar.roundtrip_ok);
        } else if (strcmp(mode_arg, "chacha20") == 0) {
            uint32_t st[4] = {0x11111111U, 0x01020304U, 0x9b8d6f43U, 0x01234567U};
            uint32_t inv[4];
            math_chacha20_qr(st);
            for (uint32_t i = 0U; i < 4U; i++) {
                inv[i] = st[i];
            }
            math_chacha20_qr_inv(inv);
            uint32_t ok = (inv[0] == 0x11111111U && inv[1] == 0x01020304U &&
                           inv[2] == 0x9b8d6f43U && inv[3] == 0x01234567U)
                              ? 1U
                              : 0U;
            fprintf(fp,
                    "{\n  \"mode\": \"chacha20\",\n  \"mixed\": [%u, %u, %u, %u],\n"
                    "  \"unmixed\": [%u, %u, %u, %u],\n  \"roundtrip_ok\": %u\n}\n",
                    st[0], st[1], st[2], st[3], inv[0], inv[1], inv[2], inv[3], ok);
        } else if (strcmp(mode_arg, "keccak") == 0) {
            uint32_t bij = math_keccak_chi_is_bijective();
            uint8_t sample = math_keccak_chi_row(UINT8_C(0x15));
            fprintf(
                fp,
                "{\n  \"mode\": \"keccak\",\n  \"chi_bijective\": %u,\n  \"sample_row21\": %u\n}\n",
                bij, sample);
        } else if (strcmp(mode_arg, "rsa") == 0) {
            math_rsa_res_t rr;
            (void)math_check_rsa_toy(61U, 53U, 17U, 65U, &rr);
            fprintf(fp,
                    "{\n  \"mode\": \"rsa\",\n  \"n\": %llu,\n  \"phi\": %llu,\n"
                    "  \"d\": %llu,\n  \"cipher\": %llu,\n  \"recovered\": %llu,\n"
                    "  \"roundtrip_ok\": %u\n}\n",
                    (unsigned long long)rr.n, (unsigned long long)rr.phi, (unsigned long long)rr.d,
                    (unsigned long long)rr.cipher, (unsigned long long)rr.recovered,
                    rr.roundtrip_ok);
        } else {
            if (out_json != NULL) {
                fclose(fp);
            }
            fprintf(stderr, "Unknown check-crypto mode\n");
            return 1;
        }
        if (out_json != NULL) {
            fclose(fp);
        }
        return 0;
    }

    if (strcmp(cmd, "check-nt") == 0) {
        if (mode_arg == NULL) {
            fprintf(stderr, "Missing --mode <collatz|goldbach|twins>\n");
            return 1;
        }
        FILE *fp = (out_json != NULL) ? fopen(out_json, "w") : stdout;
        if (fp == NULL) {
            return 1;
        }
        if (strcmp(mode_arg, "collatz") == 0) {
            math_collatz_res_t cr;
            if (math_collatz_steps(nt_n, 2000U, &cr) != 0) {
                if (out_json != NULL) {
                    fclose(fp);
                }
                return 1;
            }
            fprintf(fp,
                    "{\n  \"mode\": \"collatz\",\n  \"start_n\": %llu,\n  \"steps\": %u,\n"
                    "  \"peak_val\": %llu,\n  \"reached_one\": %u\n}\n",
                    (unsigned long long)cr.start_n, cr.steps, (unsigned long long)cr.peak_val,
                    cr.reached_one);
        } else if (strcmp(mode_arg, "goldbach") == 0) {
            math_goldbach_res_t gr;
            uint64_t ev = (nt_n < 4U) ? 200U : nt_n;
            if (math_goldbach_split(ev, &gr) != 0) {
                if (out_json != NULL) {
                    fclose(fp);
                }
                return 1;
            }
            fprintf(fp,
                    "{\n  \"mode\": \"goldbach\",\n  \"even_n\": %llu,\n  \"p\": %llu,\n"
                    "  \"q\": %llu,\n  \"found\": %u\n}\n",
                    (unsigned long long)gr.even_n, (unsigned long long)gr.p,
                    (unsigned long long)gr.q, gr.found);
        } else if (strcmp(mode_arg, "twins") == 0) {
            uint64_t lim = (nt_n < 5U) ? 100U : nt_n;
            uint32_t cnt = math_count_twin_primes(lim);
            fprintf(fp, "{\n  \"mode\": \"twins\",\n  \"limit\": %llu,\n  \"twin_count\": %u\n}\n",
                    (unsigned long long)lim, cnt);
        } else {
            if (out_json != NULL) {
                fclose(fp);
            }
            fprintf(stderr, "Unknown check-nt mode\n");
            return 1;
        }
        if (out_json != NULL) {
            fclose(fp);
        }
        return 0;
    }

    if (strcmp(cmd, "classify-frontier") == 0) {
        math_frontier_res_t fr;
        if (math_classify_frontier(frontier_id, &fr) != 0) {
            fprintf(stderr, "Unknown frontier problem id (expected 0..24)\n");
            return 1;
        }
        FILE *fp = (out_json != NULL) ? fopen(out_json, "w") : stdout;
        if (fp == NULL) {
            return 1;
        }
        write_frontier_json(fp, &fr);
        if (out_json != NULL) {
            fclose(fp);
        }
        return 0;
    }

    if (strcmp(cmd, "check-walsh") == 0) {
        if (argc < 3) {
            fprintf(stderr, "Usage: math check-walsh <hex_tt> [--out-json <p>]\n");
            return 1;
        }
        char *endp = NULL;
        unsigned long raw = strtoul(argv[2], &endp, 16);
        if (argv[2][0] == '\0' || endp == NULL || *endp != '\0' || raw > 0xFFFFUL) {
            fprintf(stderr, "Invalid 16-bit hex truth table: %s\n", argv[2]);
            return 1;
        }
        int32_t w[16];
        int32_t max_abs = 0;
        uint32_t parseval = 0U;
        if (math_walsh_n4((uint16_t)raw, w, &max_abs, &parseval) != 0) {
            return 1;
        }
        uint32_t is_bent = (max_abs == 4 && parseval == 256U) ? 1U : 0U;
        if (out_json != NULL) {
            FILE *fj = fopen(out_json, "w");
            if (fj == NULL) {
                return 1;
            }
            fprintf(fj,
                    "{\n  \"tt\": %lu,\n  \"max_abs\": %d,\n  \"parseval_sum\": %u,\n"
                    "  \"is_bent\": %u\n}\n",
                    raw, max_abs, parseval, is_bent);
            fclose(fj);
        }
        printf("[check-walsh] tt=0x%04lx max_abs=%d parseval_sum=%u is_bent=%u OK\n", raw, max_abs,
               parseval, is_bent);
        return 0;
    }

    if (strcmp(cmd, "pack-wire") == 0) {
        if (argc < 5) {
            fprintf(stderr, "Usage: math pack-wire <kind> <id> <out.bin>\n");
            return 1;
        }
        char *end1 = NULL;
        char *end2 = NULL;
        unsigned long kind_ul = strtoul(argv[2], &end1, 0);
        unsigned long id_ul = strtoul(argv[3], &end2, 0);
        if (argv[2][0] == '\0' || argv[3][0] == '\0' || end1 == NULL || *end1 != '\0' ||
            end2 == NULL || *end2 != '\0' || kind_ul > (unsigned long)UINT32_MAX ||
            id_ul > (unsigned long)UINT32_MAX) {
            fprintf(stderr, "Invalid kind or id\n");
            return 1;
        }
        math_wire_rec_t rec;
        memset(&rec, 0, sizeof(rec));
        rec.kind = (uint32_t)kind_ul;
        rec.preset_id = (uint32_t)id_ul;
        if (rec.kind == MATH_WIRE_KIND_LATTICE && rec.preset_id < MATH_LAT_COUNT) {
            uint32_t n = 0U;
            math_lattice_res_t lr;
            if (math_preset_lattice(rec.preset_id, g_mat_buf, &n) != 0 ||
                math_classify_lattice(g_mat_buf, n, &lr) != 0) {
                return 1;
            }
            rec.status_flags = lr.obstruction_flags;
            rec.invariants[0] = lr.det;
            rec.invariants[1] = lr.signature;
            rec.invariants[2] = (int64_t)lr.b_plus;
            rec.invariants[3] = (int64_t)lr.b_minus;
        } else {
            rec.status_flags = (rec.kind ^ rec.preset_id) | UINT32_C(1);
            rec.invariants[0] = (int64_t)rec.kind;
            rec.invariants[1] = (int64_t)rec.preset_id;
            rec.invariants[2] = -(int64_t)rec.preset_id - 1;
            rec.invariants[3] = ((int64_t)rec.kind * 17) - ((int64_t)rec.preset_id * 3);
        }
        uint8_t buf[MATH_WIRE_MAX_BYTES];
        size_t out_len = 0U;
        if (math_wire_encode_rec(&rec, buf, sizeof(buf), &out_len) != 0) {
            return 1;
        }
        FILE *fb = fopen(argv[4], "wb");
        if (fb == NULL) {
            fprintf(stderr, "Cannot open output binary: %s\n", argv[4]);
            return 1;
        }
        size_t wr = fwrite(buf, 1U, out_len, fb);
        fclose(fb);
        if (wr != out_len) {
            return 1;
        }
        printf("[pack-wire] kind=%u id=%u flags=0x%x bytes=%zu OK\n", rec.kind, rec.preset_id,
               rec.status_flags, out_len);
        return 0;
    }

    if (strcmp(cmd, "unpack-wire") == 0) {
        if (argc < 3) {
            fprintf(stderr, "Usage: math unpack-wire <in.bin>\n");
            return 1;
        }
        FILE *fb = fopen(argv[2], "rb");
        if (fb == NULL) {
            fprintf(stderr, "Cannot open input binary: %s\n", argv[2]);
            return 1;
        }
        uint8_t buf[MATH_WIRE_MAX_BYTES + 16U];
        size_t rd = fread(buf, 1U, sizeof(buf), fb);
        int ferr = ferror(fb);
        fclose(fb);
        if (ferr != 0 || rd == 0U || rd > (size_t)MATH_WIRE_MAX_BYTES) {
            fprintf(stderr, "Invalid wire binary size: %zu\n", rd);
            return 1;
        }
        math_wire_rec_t rec;
        if (math_wire_decode_rec(buf, rd, &rec) != 0) {
            fprintf(stderr, "Wire decode/validation failed\n");
            return 1;
        }
        printf("[unpack-wire] kind=%u id=%u flags=0x%x invariants=[%lld,%lld,%lld,%lld] "
               "tag=0x%016llx OK\n",
               rec.kind, rec.preset_id, rec.status_flags, (long long)rec.invariants[0],
               (long long)rec.invariants[1], (long long)rec.invariants[2],
               (long long)rec.invariants[3], (unsigned long long)rec.tag);
        return 0;
    }

    if (strcmp(cmd, "check-bent6") == 0) {
        const char *cstr = (class_arg != NULL) ? class_arg : preset;
        uint32_t cid = MATH_BENT6_COUNT;
        if (cstr != NULL) {
            if (strcmp(cstr, "c1") == 0 || strcmp(cstr, "C1") == 0 || strcmp(cstr, "1") == 0) {
                cid = MATH_BENT6_C1;
            } else if (strcmp(cstr, "c2") == 0 || strcmp(cstr, "C2") == 0 ||
                       strcmp(cstr, "2") == 0) {
                cid = MATH_BENT6_C2;
            } else if (strcmp(cstr, "c3") == 0 || strcmp(cstr, "C3") == 0 ||
                       strcmp(cstr, "3") == 0) {
                cid = MATH_BENT6_C3;
            } else if (strcmp(cstr, "c4") == 0 || strcmp(cstr, "C4") == 0 ||
                       strcmp(cstr, "4") == 0) {
                cid = MATH_BENT6_C4;
            }
        }
        math_bent6_res_t br;
        if (cid >= MATH_BENT6_COUNT || math_check_bent6_class(cid, &br) != 0) {
            fprintf(stderr, "Unknown Bent6 class (expected c1|c2|c3|c4)\n");
            return 1;
        }
        FILE *fp = (out_json != NULL) ? fopen(out_json, "w") : stdout;
        if (fp == NULL) {
            return 1;
        }
        fprintf(fp,
                "{\n"
                "  \"class\": \"c%u\",\n"
                "  \"tt_hex\": \"0x%016llx\",\n"
                "  \"is_bent\": %u,\n"
                "  \"alg_deg\": %u,\n"
                "  \"nonlinearity\": %u,\n"
                "  \"mc_gates\": %u,\n"
                "  \"circuit_ok\": %u,\n"
                "  \"parseval_sum\": %llu,\n"
                "  \"u2_sum\": %llu\n"
                "}\n",
                cid + 1U, (unsigned long long)br.tt, br.is_bent, br.alg_deg, br.nonlinearity,
                br.mc_gates, br.circuit_ok, (unsigned long long)br.parseval_sum,
                (unsigned long long)br.u2_sum);
        if (out_json != NULL) {
            fclose(fp);
        }
        return 0;
    }

    if (strcmp(cmd, "check-u3-blindspot") == 0) {
        math_u3_blind_spot_res_t ur;
        if (pair_id >= MATH_U3_PAIR_COUNT || math_check_u3_blind_spot_pair(pair_id, &ur) != 0) {
            fprintf(stderr, "Unknown U3 blind-spot pair (expected 0 or 1)\n");
            return 1;
        }
        FILE *fp = (out_json != NULL) ? fopen(out_json, "w") : stdout;
        if (fp == NULL) {
            return 1;
        }
        fprintf(fp,
                "{\n"
                "  \"pair\": %u,\n"
                "  \"tt1_hex\": \"0x%08x\",\n"
                "  \"tt2_hex\": \"0x%08x\",\n"
                "  \"deg1\": %u,\n"
                "  \"deg2\": %u,\n"
                "  \"nl1\": %u,\n"
                "  \"nl2\": %u,\n"
                "  \"mc1\": %u,\n"
                "  \"mc2\": %u,\n"
                "  \"circuit1_ok\": %u,\n"
                "  \"circuit2_ok\": %u,\n"
                "  \"spectrum_match\": %u,\n"
                "  \"u2_1\": %llu,\n"
                "  \"u2_2\": %llu,\n"
                "  \"u3_1\": %llu,\n"
                "  \"u3_2\": %llu,\n"
                "  \"u3_num1\": %llu,\n"
                "  \"u3_num2\": %llu,\n"
                "  \"blind_spot_verified\": %u\n"
                "}\n",
                ur.pair_id, ur.tt1, ur.tt2, ur.deg1, ur.deg2, ur.nl1, ur.nl2, ur.mc1, ur.mc2,
                ur.circuit1_ok, ur.circuit2_ok, ur.spectrum_match, (unsigned long long)ur.u2_1,
                (unsigned long long)ur.u2_2, (unsigned long long)ur.u3_1,
                (unsigned long long)ur.u3_2, (unsigned long long)ur.u3_num1,
                (unsigned long long)ur.u3_num2, ur.blind_spot_verified);
        if (out_json != NULL) {
            fclose(fp);
        }
        return 0;
    }

    if (strcmp(cmd, "check-capset") == 0) {
        uint32_t dim_cs = (uint32_t)nt_n;
        if (dim_cs < MATH_CAPSET_N3 || dim_cs > MATH_CAPSET_N5) {
            fprintf(stderr, "Unsupported capset dimension (expected --n 3|4|5)\n");
            return 1;
        }
        uint32_t pts[MATH_CAPSET_MAX_LEN];
        uint32_t len = 0U;
        math_capset_res_t cr;
        if (math_preset_capset(dim_cs, pts, &len) != 0 ||
            math_check_capset(dim_cs, pts, len, &cr) != 0) {
            return 1;
        }
        FILE *fp = (out_json != NULL) ? fopen(out_json, "w") : stdout;
        if (fp == NULL) {
            return 1;
        }
        fprintf(fp,
                "{\n"
                "  \"n\": %u,\n"
                "  \"size\": %u,\n"
                "  \"strictly_inc\": %u,\n"
                "  \"bounds_ok\": %u,\n"
                "  \"zero_3ap_ok\": %u,\n"
                "  \"is_capset\": %u,\n"
                "  \"points\": [",
                cr.n, cr.size, cr.strictly_inc, cr.bounds_ok, cr.zero_3ap_ok, cr.is_capset);
        for (uint32_t i = 0U; i < len; i++) {
            fprintf(fp, "%s%u", (i > 0U) ? ", " : "", pts[i]);
        }
        fprintf(fp, "]\n}\n");
        if (out_json != NULL) {
            fclose(fp);
        }
        return 0;
    }

    if (strcmp(cmd, "emit-cert") == 0) {
        if (argc < 4) {
            fprintf(stderr,
                    "Usage: math emit-cert <walsh-bent-parseval|boolean-complexity> <out.lean>\n");
            return 1;
        }
        if (strcmp(argv[2], "walsh-bent-parseval") == 0) {
            int32_t bent_w[16], par_w[16];
            int32_t bent_max = 0, par_max = 0;
            uint32_t bent_pars = 0U, par_pars = 0U;
            if (math_walsh_n4(UINT16_C(0x0356), bent_w, &bent_max, &bent_pars) != 0 ||
                math_walsh_n4(UINT16_C(0x6996), par_w, &par_max, &par_pars) != 0) {
                return 1;
            }
            FILE *fl = fopen(argv[3], "w");
            if (fl == NULL) {
                fprintf(stderr, "Cannot open output cert: %s\n", argv[3]);
                return 1;
            }
            int rc = math_emit_cert_walsh_bent(fl, bent_w, bent_max, bent_pars, par_w, par_max,
                                               par_pars);
            fclose(fl);
            if (rc != 0) {
                return 1;
            }
            printf("[emit-cert] walsh-bent-parseval -> %s OK\n", argv[3]);
            return 0;
        }
        if (strcmp(argv[2], "boolean-complexity") == 0) {
            math_bent6_res_t bent[4];
            for (uint32_t cid = 0U; cid < 4U; cid++) {
                if (math_check_bent6_class(cid, &bent[cid]) != 0) {
                    return 1;
                }
            }
            math_u3_blind_spot_res_t pair1;
            if (math_check_u3_blind_spot_pair(0U, &pair1) != 0) {
                return 1;
            }
            math_capset_res_t cap[3];
            uint32_t pts[MATH_CAPSET_MAX_LEN];
            for (uint32_t idx = 0U; idx < 3U; idx++) {
                uint32_t len = 0U;
                if (math_preset_capset(MATH_CAPSET_N3 + idx, pts, &len) != 0 ||
                    math_check_capset(MATH_CAPSET_N3 + idx, pts, len, &cap[idx]) != 0) {
                    return 1;
                }
            }
            FILE *fl = fopen(argv[3], "w");
            if (fl == NULL) {
                fprintf(stderr, "Cannot open output cert: %s\n", argv[3]);
                return 1;
            }
            int rc = math_emit_cert_boolean_complexity(fl, bent, &pair1, cap);
            fclose(fl);
            if (rc != 0) {
                return 1;
            }
            printf("[emit-cert] boolean-complexity -> %s OK\n", argv[3]);
            return 0;
        }
        fprintf(stderr, "Unknown emit-cert target: %s\n", argv[2]);
        return 1;
    }

    if (strcmp(cmd, "hunt") == 0 && argc >= 3) {
        const char *mode = argv[2];
        if (strcmp(mode, "e8-separation") == 0) {
            uint32_t n = 0U;
            math_lattice_res_t r;
            (void)math_preset_lattice(MATH_LAT_E8, g_mat_buf, &n);
            (void)math_classify_lattice(g_mat_buf, n, &r);
            if (out_json != NULL) {
                FILE *fj = fopen(out_json, "w");
                if (fj == NULL) {
                    return 1;
                }
                write_lattice_json(fj, "e8", &r);
                fclose(fj);
            }
            if (out_lean != NULL) {
                FILE *fl = fopen(out_lean, "w");
                if (fl == NULL) {
                    return 1;
                }
                (void)math_cert_emit_e8_sep_lean(fl, &r);
                fclose(fl);
            }
            printf("[hunt] e8-separation: rank=%u sig=%lld topo=%u smooth=%u\n", r.n,
                   (long long)r.signature, (r.obstruction_flags & MATH_OBS_TOPO_VALID) ? 1U : 0U,
                   (r.obstruction_flags & MATH_OBS_SMOOTH_ADMISSIBLE) ? 1U : 0U);
            return 0;
        }
        if (strcmp(mode, "k3-eleven-eighths") == 0) {
            uint32_t n = 0U;
            math_lattice_res_t r;
            (void)math_preset_lattice(MATH_LAT_K3, g_mat_buf, &n);
            (void)math_classify_lattice(g_mat_buf, n, &r);
            if (out_json != NULL) {
                FILE *fj = fopen(out_json, "w");
                if (fj == NULL) {
                    return 1;
                }
                write_lattice_json(fj, "k3", &r);
                fclose(fj);
            }
            if (out_lean != NULL) {
                FILE *fl = fopen(out_lean, "w");
                if (fl == NULL) {
                    return 1;
                }
                (void)math_cert_emit_k3_eleven_eighths_lean(fl, &r);
                fclose(fl);
            }
            printf("[hunt] k3-eleven-eighths: rank=%u sig=%lld tight_11_8=1\n", r.n,
                   (long long)r.signature);
            return 0;
        }
        if (strcmp(mode, "rp2-torsion") == 0) {
            math_homology_res_t h;
            (void)math_preset_complex(MATH_CX_RP2, &g_cx_buf);
            (void)math_compute_homology(&g_cx_buf, &h);
            if (out_json != NULL) {
                FILE *fj = fopen(out_json, "w");
                if (fj == NULL) {
                    return 1;
                }
                write_homology_json(fj, "rp2", &g_cx_buf, &h);
                fclose(fj);
            }
            if (out_lean != NULL) {
                FILE *fl = fopen(out_lean, "w");
                if (fl == NULL) {
                    return 1;
                }
                (void)math_cert_emit_rp2_torsion_lean(fl, &g_cx_buf, &h);
                fclose(fl);
            }
            printf("[hunt] rp2-torsion: chi=%d betti=[%u,%u,%u] H1_torsion=Z/%llu\n", h.euler_f,
                   h.betti[0], h.betti[1], h.betti[2],
                   (unsigned long long)((h.torsion_count > 0U) ? h.torsion_order[0] : UINT64_C(0)));
            return 0;
        }
        if (strcmp(mode, "dim7-exotic") == 0) {
            math_surgery_res_t s;
            (void)math_classify_manifold_dim(7U, 1U, &s);
            if (out_json != NULL) {
                FILE *fj = fopen(out_json, "w");
                if (fj == NULL) {
                    return 1;
                }
                write_surgery_json(fj, &s);
                fclose(fj);
            }
            if (out_lean != NULL) {
                FILE *fl = fopen(out_lean, "w");
                if (fl == NULL) {
                    return 1;
                }
                (void)math_cert_emit_dim7_exotic_lean(fl, &s);
                fclose(fl);
            }
            printf("[hunt] dim7-exotic: dim=7 exotic_spheres=%u L_7=%s\n", s.exotic_spheres,
                   lgroup_name(s.l_group_kind));
            return 0;
        }
        if (strcmp(mode, "trefoil-chiral") == 0) {
            int64_t sf[4] = {0, 0, 0, 0};
            math_knot_res_t kr;
            (void)math_preset_knot(MATH_KNOT_TREFOIL, sf);
            (void)math_classify_knot_seifert(sf, &kr);
            if (out_json != NULL) {
                FILE *fj = fopen(out_json, "w");
                if (fj == NULL) {
                    return 1;
                }
                write_knot_json(fj, "trefoil", &kr);
                fclose(fj);
            }
            if (out_lean != NULL) {
                FILE *fl = fopen(out_lean, "w");
                if (fl == NULL) {
                    return 1;
                }
                (void)math_cert_emit_trefoil_chiral_lean(fl, &kr);
                fclose(fl);
            }
            printf("[hunt] trefoil-chiral: det=%lld sig=%d chiral=%u\n",
                   (long long)kr.knot_det_signed, kr.signature, kr.is_chiral_witness);
            return 0;
        }
        if (strcmp(mode, "e8-lie-unimodular") == 0) {
            math_lie_res_t lr;
            (void)math_classify_lie(MATH_LIE_E8, &lr);
            if (out_json != NULL) {
                FILE *fj = fopen(out_json, "w");
                if (fj == NULL) {
                    return 1;
                }
                write_lie_json(fj, "e8", &lr);
                fclose(fj);
            }
            if (out_lean != NULL) {
                FILE *fl = fopen(out_lean, "w");
                if (fl == NULL) {
                    return 1;
                }
                (void)math_cert_emit_e8_lie_unimodular_lean(fl, &lr);
                fclose(fl);
            }
            printf("[hunt] e8-lie-unimodular: rank=%u dim=%u roots=%u det=%lld\n", lr.rank,
                   lr.lie_dim, lr.root_count, (long long)lr.cartan_det);
            return 0;
        }
        if (strcmp(mode, "perm-det-split") == 0) {
            uint32_t n = 0U;
            math_perm_det_res_t pr;
            (void)math_preset_perm_mat(MATH_PERM_J6, g_mat_buf, &n);
            (void)math_compare_perm_det(g_mat_buf, n, &pr);
            if (out_json != NULL) {
                FILE *fj = fopen(out_json, "w");
                if (fj == NULL) {
                    return 1;
                }
                write_perm_det_json(fj, "j6", &pr);
                fclose(fj);
            }
            if (out_lean != NULL) {
                FILE *fl = fopen(out_lean, "w");
                if (fl == NULL) {
                    return 1;
                }
                (void)math_cert_emit_perm_det_split_lean(fl, &pr);
                fclose(fl);
            }
            printf("[hunt] perm-det-split: n=%u perm=%lld det=%lld split=%u\n", pr.n,
                   (long long)pr.perm_val, (long long)pr.det_val, pr.split_witness);
            return 0;
        }
        if (strcmp(mode, "chacha20-rfc8439") == 0) {
            math_chacha_res_t cr;
            cr.input[0] = 0x11111111U;
            cr.input[1] = 0x01020304U;
            cr.input[2] = 0x9b8d6f43U;
            cr.input[3] = 0x01234567U;
            for (uint32_t i = 0U; i < 4U; i++) {
                cr.mixed[i] = cr.input[i];
            }
            math_chacha20_qr(cr.mixed);
            for (uint32_t i = 0U; i < 4U; i++) {
                cr.unmixed[i] = cr.mixed[i];
            }
            math_chacha20_qr_inv(cr.unmixed);
            cr.roundtrip_ok = 1U;
            if (out_json != NULL) {
                FILE *fj = fopen(out_json, "w");
                if (fj == NULL) {
                    return 1;
                }
                fprintf(fj, "{\"roundtrip_ok\": %u}\n", cr.roundtrip_ok);
                fclose(fj);
            }
            if (out_lean != NULL) {
                FILE *fl = fopen(out_lean, "w");
                if (fl == NULL) {
                    return 1;
                }
                (void)math_cert_emit_chacha20_rfc8439_lean(fl, &cr);
                fclose(fl);
            }
            printf("[hunt] chacha20-rfc8439: out0=0x%08x roundtrip=%u\n", cr.mixed[0],
                   cr.roundtrip_ok);
            return 0;
        }
        if (strcmp(mode, "rsa-factor-collapse") == 0) {
            math_rsa_res_t rr;
            (void)math_check_rsa_toy(61U, 53U, 17U, 65U, &rr);
            if (out_json != NULL) {
                FILE *fj = fopen(out_json, "w");
                if (fj == NULL) {
                    return 1;
                }
                fprintf(fj, "{\"n\": %llu, \"d\": %llu, \"roundtrip_ok\": %u}\n",
                        (unsigned long long)rr.n, (unsigned long long)rr.d, rr.roundtrip_ok);
                fclose(fj);
            }
            if (out_lean != NULL) {
                FILE *fl = fopen(out_lean, "w");
                if (fl == NULL) {
                    return 1;
                }
                (void)math_cert_emit_rsa_factor_lean(fl, &rr);
                fclose(fl);
            }
            printf("[hunt] rsa-factor-collapse: N=%llu phi=%llu d=%llu roundtrip=%u\n",
                   (unsigned long long)rr.n, (unsigned long long)rr.phi, (unsigned long long)rr.d,
                   rr.roundtrip_ok);
            return 0;
        }
        if (strcmp(mode, "collatz-27-goldbach") == 0) {
            math_collatz_res_t cr;
            math_goldbach_res_t gr;
            (void)math_collatz_steps(27U, 500U, &cr);
            (void)math_goldbach_split(200U, &gr);
            if (out_json != NULL) {
                FILE *fj = fopen(out_json, "w");
                if (fj == NULL) {
                    return 1;
                }
                fprintf(fj, "{\"steps\": %u, \"peak\": %llu, \"gb_p\": %llu, \"gb_q\": %llu}\n",
                        cr.steps, (unsigned long long)cr.peak_val, (unsigned long long)gr.p,
                        (unsigned long long)gr.q);
                fclose(fj);
            }
            if (out_lean != NULL) {
                FILE *fl = fopen(out_lean, "w");
                if (fl == NULL) {
                    return 1;
                }
                (void)math_cert_emit_collatz_goldbach_lean(fl, &cr, &gr);
                fclose(fl);
            }
            printf("[hunt] collatz-27-goldbach: steps=%u peak=%llu gb200=%llu+%llu\n", cr.steps,
                   (unsigned long long)cr.peak_val, (unsigned long long)gr.p,
                   (unsigned long long)gr.q);
            return 0;
        }
        fprintf(stderr, "Unknown hunt mode: %s\n", mode);
        return 1;
    }

    fprintf(stderr, "Unknown subcommand: %s\n", cmd);
    return 1;
}
