/* SPDX-License-Identifier: MIT */
/*
 * test_sota_fmm_cert.c — Pure-C17 Exact Matrix-Multiplication Tensor Certifier
 *                        with Standalone Pure-Init Lean 4 Certificate Emission
 *
 * Verifies exact integer bilinear matrix-multiplication decompositions:
 *   1. Strassen <2, 2, 2> rank-7  (ternary {-1, 0, 1}, 64 basis entries, 7 < 8)
 *   2. Optimal  <2, 3, 2> rank-11 (ternary {-1, 0, 1}, 144 basis entries, 11 < 12)
 *      built from Strassen <2, 2, 2> rank-7 + 4 rank-1 outer-product terms.
 * Also runs negative mutation tests verifying that single-entry corruptions are
 * rejected, and emits a standalone pure-Init Lean 4 verification certificate
 * (zero import, zero sorry, zero axiom, zero native_decide, zero set_option).
 */

#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define FMM_MAX_RANK 16U
#define FMM_MAX_DIM  9U

typedef struct {
    const char *name;
    const char *lean_suffix;
    uint32_t m;
    uint32_t n;
    uint32_t p;
    uint32_t rank;
    uint32_t pow2_depth;
    int8_t u[FMM_MAX_RANK][FMM_MAX_DIM];
    int8_t v[FMM_MAX_RANK][FMM_MAX_DIM];
    int8_t w[FMM_MAX_RANK][FMM_MAX_DIM];
} fmm_scheme_t;

typedef struct {
    uint32_t total_entries;
    uint32_t mismatches;
    uint32_t first_a;
    uint32_t first_b;
    uint32_t first_c;
    int32_t first_got;
    int32_t first_want;
    int32_t max_abs;
    uint32_t nnz_u;
    uint32_t nnz_v;
    uint32_t nnz_w;
} fmm_check_result_t;

static int32_t i32_add_wrap(int32_t a, int32_t b) {
    uint32_t ua = (uint32_t)a;
    uint32_t ub = (uint32_t)b;
    return (int32_t)(ua + ub);
}

static int32_t i32_mul_wrap(int32_t a, int32_t b) {
    uint32_t ua = (uint32_t)a;
    uint32_t ub = (uint32_t)b;
    return (int32_t)(ua * ub);
}

static int32_t i32_abs_clamped(int32_t x) {
    if (x < 0) {
        uint32_t ux = (uint32_t)x;
        return (int32_t)(0U - ux);
    }
    return x;
}

static int32_t matmul_target(uint32_t n, uint32_t p, uint32_t a, uint32_t b, uint32_t c) {
    uint32_t ai = a / n;
    uint32_t ak = a % n;
    uint32_t bk = b / p;
    uint32_t bj = b % p;
    uint32_t ci = c / p;
    uint32_t cj = c % p;
    return (ai == ci && ak == bk && bj == cj) ? 1 : 0;
}

static int32_t eval_tensor(const fmm_scheme_t *s, uint32_t a, uint32_t b, uint32_t c) {
    int32_t acc = 0;
    for (uint32_t r = 0U; r < s->rank; ++r) {
        int32_t ua = (int32_t)s->u[r][a];
        int32_t vb = (int32_t)s->v[r][b];
        if (ua != 0 && vb != 0) {
            int32_t wc = (int32_t)s->w[r][c];
            int32_t term = i32_mul_wrap(i32_mul_wrap(ua, vb), wc);
            acc = i32_add_wrap(acc, term);
        }
    }
    return acc;
}

static int verify_scheme(const fmm_scheme_t *s, int32_t max_allowed_abs, fmm_check_result_t *out) {
    uint32_t na = s->m * s->n;
    uint32_t nb = s->n * s->p;
    uint32_t nc = s->m * s->p;
    memset(out, 0, sizeof(*out));
    if (s->rank > FMM_MAX_RANK || na > FMM_MAX_DIM || nb > FMM_MAX_DIM || nc > FMM_MAX_DIM) {
        return 0;
    }

    for (uint32_t r = 0U; r < s->rank; ++r) {
        for (uint32_t a = 0U; a < na; ++a) {
            int32_t val = (int32_t)s->u[r][a];
            int32_t av = i32_abs_clamped(val);
            if (av > out->max_abs) {
                out->max_abs = av;
            }
            if (val != 0) {
                out->nnz_u += 1U;
            }
        }
        for (uint32_t b = 0U; b < nb; ++b) {
            int32_t val = (int32_t)s->v[r][b];
            int32_t av = i32_abs_clamped(val);
            if (av > out->max_abs) {
                out->max_abs = av;
            }
            if (val != 0) {
                out->nnz_v += 1U;
            }
        }
        for (uint32_t c = 0U; c < nc; ++c) {
            int32_t val = (int32_t)s->w[r][c];
            int32_t av = i32_abs_clamped(val);
            if (av > out->max_abs) {
                out->max_abs = av;
            }
            if (val != 0) {
                out->nnz_w += 1U;
            }
        }
    }

    for (uint32_t a = 0U; a < na; ++a) {
        for (uint32_t b = 0U; b < nb; ++b) {
            for (uint32_t c = 0U; c < nc; ++c) {
                int32_t got = eval_tensor(s, a, b, c);
                int32_t want = matmul_target(s->n, s->p, a, b, c);
                out->total_entries += 1U;
                if (got != want) {
                    if (out->mismatches == 0U) {
                        out->first_a = a;
                        out->first_b = b;
                        out->first_c = c;
                        out->first_got = got;
                        out->first_want = want;
                    }
                    out->mismatches += 1U;
                }
            }
        }
    }

    return (out->mismatches == 0U && out->max_abs <= max_allowed_abs) ? 1 : 0;
}

static void init_strassen_2x2x2(fmm_scheme_t *s) {
    /*
     * Classic Strassen <2, 2, 2> rank-7 over Z (ternary {-1, 0, 1}):
     *   A flat: [A00, A01, A10, A11] (indices 0, 1, 2, 3)
     *   B flat: [B00, B01, B10, B11] (indices 0, 1, 2, 3)
     *   C flat: [C00, C01, C10, C11] (indices 0, 1, 2, 3)
     *
     *   M0 = (A00 + A11) * (B00 + B11) -> +C00 +C11
     *   M1 = (A10 + A11) *  B00        -> +C10 -C11
     *   M2 =  A00        * (B01 - B11) -> +C01 +C11
     *   M3 =  A11        * (B10 - B00) -> +C00 +C10
     *   M4 = (A00 + A01) *  B11        -> -C00 +C01
     *   M5 = (A10 - A00) * (B00 + B01) -> +C11
     *   M6 = (A01 - A11) * (B10 + B11) -> +C00
     */
    static const int8_t U[7][4] = {
        {1, 0, 0, 1}, {0, 0, 1, 1},  {1, 0, 0, 0},  {0, 0, 0, 1},
        {1, 1, 0, 0}, {-1, 0, 1, 0}, {0, 1, 0, -1},
    };
    static const int8_t V[7][4] = {
        {1, 0, 0, 1}, {1, 0, 0, 0}, {0, 1, 0, -1}, {-1, 0, 1, 0},
        {0, 0, 0, 1}, {1, 1, 0, 0}, {0, 0, 1, 1},
    };
    static const int8_t W[7][4] = {
        {1, 0, 0, 1},  {0, 0, 1, -1}, {0, 1, 0, 1}, {1, 0, 1, 0},
        {-1, 1, 0, 0}, {0, 0, 0, 1},  {1, 0, 0, 0},
    };
    memset(s, 0, sizeof(*s));
    s->name = "Strassen <2,2,2> rank-7";
    s->lean_suffix = "222";
    s->m = 2U;
    s->n = 2U;
    s->p = 2U;
    s->rank = 7U;
    s->pow2_depth = 6U; /* 64 <= 2^6 */
    for (uint32_t r = 0U; r < 7U; ++r) {
        for (uint32_t i = 0U; i < 4U; ++i) {
            s->u[r][i] = U[r][i];
            s->v[r][i] = V[r][i];
            s->w[r][i] = W[r][i];
        }
    }
}

static void init_ternary_2x3x2_r11(fmm_scheme_t *s) {
    /*
     * Ternary {-1, 0, 1} optimal <2, 3, 2> rank-11 decomposition over Z:
     *   A (2x3) = [A00 A01 | A02]  flat: [0, 1, 2,  3, 4, 5]
     *             [A10 A11 | A12]
     *   B (3x2) = [B00 B01]        flat: [0, 1,  2, 3,  4, 5]
     *             [B10 B11]
     *             [-------]
     *             [B20 B21]
     *   C (2x2) = A_2x2 * B_2x2 (7 Strassen terms) + col(A)*row(B) (4 rank-1 terms).
     */
    fmm_scheme_t s222;
    init_strassen_2x2x2(&s222);
    static const uint32_t map_a[4] = {0U, 1U, 3U, 4U};
    static const uint32_t map_b[4] = {0U, 1U, 2U, 3U};

    memset(s, 0, sizeof(*s));
    s->name = "Ternary <2,3,2> rank-11";
    s->lean_suffix = "232";
    s->m = 2U;
    s->n = 3U;
    s->p = 2U;
    s->rank = 11U;
    s->pow2_depth = 8U; /* 144 <= 2^8 = 256 */

    /* Lift the 7 Strassen terms into the leading 2x2x2 sub-block */
    for (uint32_t r = 0U; r < 7U; ++r) {
        for (uint32_t i = 0U; i < 4U; ++i) {
            s->u[r][map_a[i]] = s222.u[r][i];
            s->v[r][map_b[i]] = s222.v[r][i];
            s->w[r][i] = s222.w[r][i];
        }
    }

    /* 4 outer-product terms for A[:, 2] * B[2, :] */
    s->u[7][2] = 1;
    s->v[7][4] = 1;
    s->w[7][0] = 1; /* A02 * B20 -> C00 */

    s->u[8][2] = 1;
    s->v[8][5] = 1;
    s->w[8][1] = 1; /* A02 * B21 -> C01 */

    s->u[9][5] = 1;
    s->v[9][4] = 1;
    s->w[9][2] = 1; /* A12 * B20 -> C10 */

    s->u[10][5] = 1;
    s->v[10][5] = 1;
    s->w[10][3] = 1; /* A12 * B21 -> C11 */
}

static void emit_matrix(FILE *fp, const char *def_name, const int8_t mat[FMM_MAX_RANK][FMM_MAX_DIM],
                        uint32_t rows, uint32_t cols) {
    fprintf(fp, "def %s : List (List Int) := [\n", def_name);
    for (uint32_t r = 0U; r < rows; ++r) {
        fprintf(fp, "  [");
        for (uint32_t c = 0U; c < cols; ++c) {
            if (c > 0U) {
                fprintf(fp, ", ");
            }
            fprintf(fp, "%d", (int)mat[r][c]);
        }
        fprintf(fp, "]%s\n", (r + 1U < rows) ? "," : "");
    }
    fprintf(fp, "]\n");
}

static int emit_lean_cert(const char *out_path, const fmm_scheme_t *schemes, uint32_t count) {
    FILE *fp = fopen(out_path, "w");
    if (!fp) {
        fprintf(stderr, "[SOTA-FMM] ERROR: cannot open %s for writing\n", out_path);
        return 0;
    }

    static const char *const k_preamble[] = {
        "/-\n",
        "  SotaFmmCert — Generated Pure-Init Lean 4 Matrix-Multiplication Tensor Certificates\n",
        "  ==================================================================================\n",
        "  Auto-generated by tests/test_sota_fmm_cert.c (zero Python, zero external deps).\n",
        "  Pure-`Init` Lean 4: zero `import`, zero `sorry`, zero `axiom`,\n",
        "  zero `native_decide`, zero `set_option`, zero `.olean` required.\n",
        "-/\n\n",
        "namespace Math.SotaFmmCert\n\n",
        "def forallPow2 (p : Nat → Bool) : Nat → Nat → Bool\n",
        "  | 0, lo => p lo\n",
        "  | d + 1, lo => forallPow2 p d lo && forallPow2 p d (lo + 2 ^ d)\n\n",
        "theorem forallPow2_sound (p : Nat → Bool) :\n",
        "    ∀ d lo : Nat, forallPow2 p d lo = true →\n",
        "      ∀ k : Nat, lo ≤ k → k < lo + 2 ^ d → p k = true\n",
        "  | 0, lo, h, k, hlo, hhi => by\n",
        "    have hk : k = lo := by omega\n",
        "    subst hk\n",
        "    exact h\n",
        "  | d + 1, lo, h, k, hlo, hhi => by\n",
        "    unfold forallPow2 at h\n",
        "    rw [Bool.and_eq_true] at h\n",
        "    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by\n",
        "      rw [Nat.pow_succ]; omega\n",
        "    by_cases hmid : k < lo + 2 ^ d\n",
        "    · exact forallPow2_sound p d lo h.1 k hlo hmid\n",
        "    · have hlo2 : lo + 2 ^ d ≤ k := by omega\n",
        "      have hhi2 : k < lo + 2 ^ d + 2 ^ d := by omega\n",
        "      exact forallPow2_sound p d (lo + 2 ^ d) h.2 k hlo2 hhi2\n\n",
        "def matmulTarget (n p a b c : Nat) : Int :=\n",
        "  if a / n == c / p && a % n == b / p && b % p == c % p then 1 else 0\n\n",
        "def evalTensor (us vs ws : List (List Int)) (a b c : Nat) : Int :=\n",
        "  match us, vs, ws with\n",
        "  | u :: ur, v :: vr, w :: wr =>\n",
        "    let ua := u.getD a 0\n",
        "    let vb := v.getD b 0\n",
        "    let contrib := if ua == 0 || vb == 0 then 0 else ua * vb * w.getD c 0\n",
        "    contrib + evalTensor ur vr wr a b c\n",
        "  | _, _, _ => 0\n\n",
        "def allIntBound (bound : Int) (xs : List (List Int)) : Bool :=\n",
        "  xs.all (fun row => row.all (fun v => decide (-bound ≤ v ∧ v ≤ bound)))\n\n",
        "theorem allIntBound_sound (bound : Int) :\n",
        "    ∀ xs : List (List Int), allIntBound bound xs = true →\n",
        "      ∀ row ∈ xs, ∀ v ∈ row, -bound ≤ v ∧ v ≤ bound := by\n",
        "  intro xs h row hrow v hv\n",
        "  unfold allIntBound at h\n",
        "  rw [List.all_eq_true] at h\n",
        "  have hr := h row hrow\n",
        "  rw [List.all_eq_true] at hr\n",
        "  exact of_decide_eq_true (hr v hv)\n\n",
        "private theorem checkTensor3D_sound\n",
        "    (m n p d : Nat) (us vs ws : List (List Int))\n",
        "    (hBound : (m * n) * (n * p) * (m * p) ≤ 2 ^ d)\n",
        "    (hAll : forallPow2 (fun idx =>\n",
        "      let nb := n * p\n",
        "      let nc := m * p\n",
        "      let a := idx / (nb * nc)\n",
        "      let rem := idx % (nb * nc)\n",
        "      let b := rem / nc\n",
        "      let c := rem % nc\n",
        "      if idx < (m * n) * (nb * nc) then\n",
        "        decide (evalTensor us vs ws a b c = matmulTarget n p a b c)\n",
        "      else true) d 0 = true) :\n",
        "    ∀ a b c : Nat, a < m * n → b < n * p → c < m * p →\n",
        "      evalTensor us vs ws a b c = matmulTarget n p a b c := by\n",
        "  intro a b c ha hb hc\n",
        "  let nb := n * p\n",
        "  let nc := m * p\n",
        "  let idx := a * (nb * nc) + (b * nc + c)\n",
        "  have hnb_pos : 0 < nb := Nat.zero_lt_of_lt hb\n",
        "  have hnc_pos : 0 < nc := Nat.zero_lt_of_lt hc\n",
        "  have hbc_lt : b * nc + c < nb * nc := by\n",
        "    have h1 : b + 1 ≤ nb := hb\n",
        "    calc b * nc + c < b * nc + nc := Nat.add_lt_add_left hc (b * nc)\n",
        "      _ = (b + 1) * nc := by rw [Nat.succ_mul]\n",
        "      _ ≤ nb * nc := Nat.mul_le_mul_right nc h1\n",
        "  have hidx_lt : idx < (m * n) * (nb * nc) := by\n",
        "    have h1 : a + 1 ≤ m * n := ha\n",
        "    calc a * (nb * nc) + (b * nc + c)\n",
        "        < a * (nb * nc) + nb * nc := Nat.add_lt_add_left hbc_lt (a * (nb * nc))\n",
        "      _ = (a + 1) * (nb * nc) := by rw [Nat.succ_mul]\n",
        "      _ ≤ (m * n) * (nb * nc) := Nat.mul_le_mul_right (nb * nc) h1\n",
        "  have hidx_pow : idx < 0 + 2 ^ d := by\n",
        "    have hmul : (m * n) * (nb * nc) = (m * n) * (n * p) * (m * p) := by\n",
        "      dsimp [nb, nc]; rw [← Nat.mul_assoc]\n",
        "    omega\n",
        "  have hp := forallPow2_sound _ d 0 hAll idx (Nat.zero_le idx) hidx_pow\n",
        "  dsimp only at hp\n",
        "  have hcond : (idx < m * n * (n * p * (m * p))) := hidx_lt\n",
        "  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hp\n",
        "  have ha_eq : idx / (nb * nc) = a := by\n",
        "    dsimp [idx]\n",
        "    rw [Nat.add_comm, Nat.mul_comm a (nb * nc)]\n",
        "    rw [Nat.add_mul_div_left _ _ (Nat.mul_pos hnb_pos hnc_pos)]\n",
        "    rw [Nat.div_eq_of_lt hbc_lt, Nat.zero_add]\n",
        "  have hrem_eq : idx % (nb * nc) = b * nc + c := by\n",
        "    dsimp [idx]\n",
        "    rw [Nat.add_comm, Nat.mul_comm a (nb * nc)]\n",
        "    rw [Nat.add_mul_mod_self_left]\n",
        "    exact Nat.mod_eq_of_lt hbc_lt\n",
        "  have hb_eq : (idx % (nb * nc)) / nc = b := by\n",
        "    rw [hrem_eq, Nat.add_comm, Nat.mul_comm b nc]\n",
        "    rw [Nat.add_mul_div_left _ _ hnc_pos]\n",
        "    rw [Nat.div_eq_of_lt hc, Nat.zero_add]\n",
        "  have hc_eq : (idx % (nb * nc)) % nc = c := by\n",
        "    rw [hrem_eq, Nat.add_comm, Nat.mul_comm b nc]\n",
        "    rw [Nat.add_mul_mod_self_left]\n",
        "    exact Nat.mod_eq_of_lt hc\n",
        "  rw [ha_eq, hb_eq, hc_eq] at hp\n",
        "  exact of_decide_eq_true hp\n\n",
    };
    for (size_t i = 0U; i < sizeof(k_preamble) / sizeof(k_preamble[0]); ++i) {
        if (fputs(k_preamble[i], fp) == EOF) {
            (void)fclose(fp);
            return 0;
        }
    }

    for (uint32_t i = 0U; i < count; ++i) {
        const fmm_scheme_t *s = &schemes[i];
        uint32_t na = s->m * s->n;
        uint32_t nb = s->n * s->p;
        uint32_t nc = s->m * s->p;
        char uname[32], vname[32], wname[32];
        snprintf(uname, sizeof(uname), "u%s", s->lean_suffix);
        snprintf(vname, sizeof(vname), "v%s", s->lean_suffix);
        snprintf(wname, sizeof(wname), "w%s", s->lean_suffix);

        fprintf(fp, "/-! ## %s -/\n\n", s->name);
        emit_matrix(fp, uname, s->u, s->rank, na);
        emit_matrix(fp, vname, s->v, s->rank, nb);
        emit_matrix(fp, wname, s->w, s->rank, nc);
        fprintf(fp,
                "\ntheorem matmul_%ux%ux%u_r%u_len :\n"
                "    %s.length = %u ∧ %s.length = %u ∧ %s.length = %u := by decide\n\n"
                "theorem matmul_%ux%ux%u_r%u_height_one :\n"
                "    (∀ row ∈ %s, ∀ x ∈ row, -1 ≤ x ∧ x ≤ 1) ∧\n"
                "    (∀ row ∈ %s, ∀ x ∈ row, -1 ≤ x ∧ x ≤ 1) ∧\n"
                "    (∀ row ∈ %s, ∀ x ∈ row, -1 ≤ x ∧ x ≤ 1) :=\n"
                "  ⟨allIntBound_sound 1 %s (by decide),\n"
                "   allIntBound_sound 1 %s (by decide),\n"
                "   allIntBound_sound 1 %s (by decide)⟩\n\n"
                "theorem matmul_%ux%ux%u_r%u_exact :\n"
                "    ∀ a b c : Nat, a < %u → b < %u → c < %u →\n"
                "      evalTensor %s %s %s a b c = matmulTarget %u %u a b c :=\n"
                "  checkTensor3D_sound %u %u %u %u %s %s %s (by decide) (by decide)\n\n",
                s->m, s->n, s->p, s->rank, uname, s->rank, vname, s->rank, wname, s->rank, s->m,
                s->n, s->p, s->rank, uname, vname, wname, uname, vname, wname, s->m, s->n, s->p,
                s->rank, na, nb, nc, uname, vname, wname, s->n, s->p, s->m, s->n, s->p,
                s->pow2_depth, uname, vname, wname);
    }

    fprintf(fp, "end Math.SotaFmmCert\n");
    if (fclose(fp) != 0) {
        fprintf(stderr, "[SOTA-FMM] ERROR: failed to close %s\n", out_path);
        return 0;
    }
    return 1;
}

int main(int argc, char **argv) {
    const char *lean_out = "build/SotaFmmCert.lean";
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--emit-lean") == 0 && i + 1 < argc) {
            lean_out = argv[i + 1];
            ++i;
        } else {
            fprintf(stderr, "Usage: %s [--emit-lean <path>]\n", argv[0]);
            return 2;
        }
    }

    fmm_scheme_t schemes[2];
    init_strassen_2x2x2(&schemes[0]);
    init_ternary_2x3x2_r11(&schemes[1]);

    int fails = 0;
    for (uint32_t i = 0U; i < 2U; ++i) {
        fmm_check_result_t res;
        int ok = verify_scheme(&schemes[i], 1, &res);
        uint32_t schoolbook = schemes[i].m * schemes[i].n * schemes[i].p;
        if (!ok || schemes[i].rank >= schoolbook) {
            fprintf(stderr,
                    "[SOTA-FMM] FAIL %s: mismatches=%u first=(%u,%u,%u) got=%d want=%d "
                    "max_abs=%d rank=%u schoolbook=%u\n",
                    schemes[i].name, res.mismatches, res.first_a, res.first_b, res.first_c,
                    res.first_got, res.first_want, res.max_abs, schemes[i].rank, schoolbook);
            fails += 1;
        } else {
            printf("[SOTA-FMM] OK %s: entries=%u exact=1 max_abs=%d rank=%u<%u nnz=(%u,%u,%u)\n",
                   schemes[i].name, res.total_entries, res.max_abs, schemes[i].rank, schoolbook,
                   res.nnz_u, res.nnz_v, res.nnz_w);
        }

        /* Negative test: flipping a single nonzero coefficient must fail exactness */
        fmm_scheme_t bad = schemes[i];
        bad.w[0][0] = (int8_t)(bad.w[0][0] == 1 ? -1 : 1);
        fmm_check_result_t bad_res;
        int bad_ok = verify_scheme(&bad, 1, &bad_res);
        if (bad_ok != 0 || bad_res.mismatches == 0U) {
            fprintf(stderr, "[SOTA-FMM] FAIL negative mutation test for %s\n", schemes[i].name);
            fails += 1;
        }
    }

    if (fails == 0) {
        if (!emit_lean_cert(lean_out, schemes, 2U)) {
            fails += 1;
        } else {
            printf("[SOTA-FMM] Emitted pure-Init Lean 4 certificate: %s\n", lean_out);
        }
    }

    if (fails != 0) {
        fprintf(stderr, "[SOTA-FMM] FAILED (fails=%d)\n", fails);
        return 1;
    }
    printf("[SOTA-FMM] PASS (fails=0, schemes=2, negative_mutations_rejected=2)\n");
    return 0;
}
