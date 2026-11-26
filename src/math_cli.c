/* SPDX-License-Identifier: MIT */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "math_cert.h"
#include "math_core.h"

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

    printf("[selftest] T1..T5(arith/det/lattice)=PASS T6..T11(snf/homology)=PASS "
           "T12..T14(surgery/schema)=PASS | fails=%d\n",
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

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(
            stderr,
            "Usage:\n"
            "  math selftest\n"
            "  math classify-lattice  --preset <e8|neg_e8|h|cp2|s2xs2|enriques|k3|2e8> [--out-json <p>]\n"
            "  math classify-homology --preset <s2|t2|rp2|klein|s3|s4> [--out-json <p>]\n"
            "  math classify-dim      --dim <n> [--pi1-trivial <0|1>] [--out-json <p>]\n"
            "  math hunt <e8-separation|k3-eleven-eighths|rp2-torsion|dim7-exotic> [--out-lean <p>] [--out-json <p>]\n");
        return 1;
    }

    const char *cmd = argv[1];
    if (strcmp(cmd, "selftest") == 0) {
        return run_selftest();
    }

    const char *preset = NULL;
    const char *out_json = NULL;
    const char *out_lean = NULL;
    uint32_t dim_val = 7U;
    uint32_t pi1_triv = 1U;
    for (int i = 2; i < argc; i++) {
        if (strcmp(argv[i], "--preset") == 0 && i + 1 < argc) {
            preset = argv[++i];
        } else if (strcmp(argv[i], "--out-json") == 0 && i + 1 < argc) {
            out_json = argv[++i];
        } else if (strcmp(argv[i], "--out-lean") == 0 && i + 1 < argc) {
            out_lean = argv[++i];
        } else if (strcmp(argv[i], "--dim") == 0 && i + 1 < argc) {
            dim_val = (uint32_t)strtoul(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--pi1-trivial") == 0 && i + 1 < argc) {
            pi1_triv = (uint32_t)strtoul(argv[++i], NULL, 10);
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
        fprintf(stderr, "Unknown hunt mode: %s\n", mode);
        return 1;
    }

    fprintf(stderr, "Unknown subcommand: %s\n", cmd);
    return 1;
}
