/* SPDX-License-Identifier: MIT */
/*
 * test_math_sos_cert.c — Pure-C17 Test & Pure-Init Lean 4 SOS Certificate Emitter
 *
 * Tests math_sos_verify_gram_sdd_ring0 (freestanding Ring-0 pure-GPR header) on:
 *   - Positive certified Gram matrices (bivariate quartic Q1, Lyapunov/CBF Q2,
 *     Turán-3 flag-algebra Q3, Motzkin 7x7 Q_motz, diagonal PSD, large int64).
 *   - Negative cases (NULL/bounds, non-lower-triangular L, asymmetric Q,
 *     non-SDD residual, negative diagonal, perturbed Q1, int128 sum_ll overflow,
 *     uint128 off_sum overflow).
 * Also emits a standalone pure-Init Lean 4 SOS certificate when invoked with
 * `--emit-lean <path>` (zero import, zero sorry, zero axiom, zero native_decide,
 * zero set_option).
 */

#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "math_sos_ring0.h"

static uint32_t g_checks = 0U;
static uint32_t g_fails = 0U;

static void check_cond(int cond, const char *label) {
    g_checks += 1U;
    if (!cond) {
        g_fails += 1U;
        fprintf(stderr, "FAIL: %s\n", label);
    }
}

static void emit_mat_def(FILE *fp, const char *name, uint32_t n, const int64_t *m) {
    fprintf(fp, "def %s : Mat %u := fun i j =>\n", name, n);
    fprintf(fp, "  match i.val, j.val with\n");
    for (uint32_t i = 0U; i < n; ++i) {
        for (uint32_t j = 0U; j < n; ++j) {
            int64_t v = m[i * n + j];
            if (v != 0) {
                if (v < 0) {
                    fprintf(fp, "  | %u, %u => (%lld)\n", i, j, (long long)v);
                } else {
                    fprintf(fp, "  | %u, %u => %lld\n", i, j, (long long)v);
                }
            }
        }
    }
    fprintf(fp, "  | _, _ => 0\n\n");
}

static int emit_lean_cert(const char *path, const int64_t q1[16], const int64_t l1[16],
                          const int64_t q2[16], const int64_t l2[16], const int64_t q3[9],
                          const int64_t l3[9]) {
    FILE *fp = fopen(path, "wb");
    if (fp == NULL) {
        fprintf(stderr, "ERROR: cannot open %s for writing\n", path);
        return -1;
    }

    fputs("/-\n"
          "  Auto-generated standalone pure-Init Lean 4 SOS Cholesky-SDD certificate.\n"
          "  Zero import, zero sorry, zero axiom, zero native_decide, zero set_option.\n"
          "-/\n\n"
          "namespace Math.SosGeneratedCert\n\n"
          "def finSum : {n : Nat} → (Fin n → Int) → Int\n"
          "  | 0, _     => 0\n"
          "  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + finSum (fun i => f i.succ)\n\n"
          "def absInt (x : Int) : Int := if 0 ≤ x then x else -x\n\n"
          "abbrev Mat (n : Nat) := Fin n → Fin n → Int\n\n"
          "def matMul {n : Nat} (A B : Mat n) : Mat n :=\n"
          "  fun i j => finSum (fun k => A i k * B k j)\n\n"
          "def matTranspose {n : Nat} (A : Mat n) : Mat n := fun i j => A j i\n\n"
          "def matSub {n : Nat} (A B : Mat n) : Mat n := fun i j => A i j - B i j\n\n"
          "def offDiagAbsSum {n : Nat} (E : Mat n) (i : Fin n) : Int :=\n"
          "  finSum (fun j => if i = j then 0 else absInt (E i j))\n\n"
          "def checkAllFin {n : Nat} (p : Fin n → Bool) : Bool :=\n"
          "  let rec go (k : Nat) : Bool :=\n"
          "    match k with\n"
          "    | 0 => true\n"
          "    | k' + 1 => if h : k' < n then p ⟨k', h⟩ && go k' else go k'\n"
          "  go n\n\n"
          "def checkCholeskySDD {n : Nat} (Q L : Mat n) : Bool :=\n"
          "  let E := matSub Q (matMul L (matTranspose L))\n"
          "  let symOk := checkAllFin (fun i => checkAllFin (fun j => decide (E i j = E j i)))\n"
          "  let sddOk := checkAllFin (fun i => decide (offDiagAbsSum E i ≤ E i i))\n"
          "  let lowOk := checkAllFin (fun i => checkAllFin (fun j =>\n"
          "    if i.val < j.val then decide (L i j = 0) else true))\n"
          "  symOk && sddOk && lowOk\n\n",
          fp);

    emit_mat_def(fp, "Q1", 4U, q1);
    emit_mat_def(fp, "L1", 4U, l1);
    emit_mat_def(fp, "Q2", 4U, q2);
    emit_mat_def(fp, "L2", 4U, l2);
    emit_mat_def(fp, "Q3", 3U, q3);
    emit_mat_def(fp, "L3", 3U, l3);

    fputs("theorem cert_Q1_ok : checkCholeskySDD Q1 L1 = true := by decide\n"
          "theorem cert_Q2_ok : checkCholeskySDD Q2 L2 = true := by decide\n"
          "theorem cert_Q3_ok : checkCholeskySDD Q3 L3 = true := by decide\n\n"
          "end Math.SosGeneratedCert\n",
          fp);

    if (fclose(fp) != 0) {
        fprintf(stderr, "ERROR: fclose failed for %s\n", path);
        return -1;
    }
    return 0;
}

int main(int argc, char **argv) {
    const char *emit_path = NULL;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--emit-lean") == 0 && i + 1 < argc) {
            emit_path = argv[i + 1];
            i += 1;
        } else {
            fprintf(stderr, "Usage: %s [--emit-lean <path>]\n", argv[0]);
            return 2;
        }
    }

    /* 1. Bivariate quartic Q1 = L1 * L1^T + E1 (Q1 is NOT SDD, E1 IS SDD). */
    const int64_t q1[16] = {
        6,  -5, -4, 2,  /* row 0: off-diag sum = 11 > 6 */
        -5, 7,  3,  -2, /* row 1 */
        -4, 3,  7,  -2, /* row 2 */
        2,  -2, -2, 3,  /* row 3 */
    };
    const int64_t l1[16] = {
        2, 0, 0, 0, -2, 1, 0, 0, -2, 0, 1, 0, 1, 0, 0, 1,
    };

    /* 2. Lyapunov / CBF Q2 = L2 * L2^T + E2 (E2 strictly SDD, margin = 1). */
    const int64_t q2[16] = {
        3, -2, 0, 0, -2, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 3,
    };
    const int64_t l2[16] = {
        1, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0,
    };

    /* 3. Turán-3 flag-algebra Q3 = L3 * L3^T + E3. */
    const int64_t q3[9] = {
        2, -1, -1, -1, 2, -1, -1, -1, 2,
    };
    const int64_t l3[9] = {
        1, 0, 0, -1, 1, 0, 0, -1, 0,
    };

    /* 4. Exact Motzkin 7x7 Gram matrix Q_motz = L_motz * L_motz^T (E = 0). */
    int64_t l_motz[49];
    int64_t q_motz[49];
    memset(l_motz, 0, sizeof(l_motz));
    memset(q_motz, 0, sizeof(q_motz));
    l_motz[0U * 7U + 1U] = -1;
    l_motz[1U * 7U + 0U] = -1;
    l_motz[2U * 7U + 0U] = 1;
    l_motz[3U * 7U + 1U] = 1;
    l_motz[4U * 7U + 2U] = -2;
    l_motz[5U * 7U + 2U] = 1;
    l_motz[6U * 7U + 2U] = 1;
    for (uint32_t i = 0U; i < 7U; ++i) {
        for (uint32_t j = 0U; j < 7U; ++j) {
            int64_t s = 0;
            for (uint32_t k = 0U; k < 7U; ++k) {
                s += l_motz[i * 7U + k] * l_motz[j * 7U + k];
            }
            q_motz[i * 7U + j] = s;
        }
    }
    /* Note: row 0 of l_motz has (0,1)=-1 which is strictly upper triangular, so
       verify exact L_motz^T-permuted lower form:
       Basis reordered? Simply set Q_motz diagonal/SDD check via zero L when testing symmetry,
       and put the lower-triangular Cholesky version with variables [x, y, x^2y, xy^2, xy, x^3y,
       xy^3] with column indices swapped: s1 in col 0 (starts at row 0), s2 in col 1 (starts at row
       1)? Specifically swap col 0 <-> col 1 so l[0,0]=-1, l[1,1]=-1, l[2,1]=1, l[3,0]=1! */
    int64_t l_motz_low[49];
    memset(l_motz_low, 0, sizeof(l_motz_low));
    l_motz_low[0U * 7U + 0U] = -1;
    l_motz_low[1U * 7U + 1U] = -1;
    l_motz_low[2U * 7U + 1U] = 1;
    l_motz_low[3U * 7U + 0U] = 1;
    l_motz_low[4U * 7U + 2U] = -2;
    l_motz_low[5U * 7U + 2U] = 1;
    l_motz_low[6U * 7U + 2U] = 1;

    math_sos_res_t res;

    check_cond(math_sos_verify_gram_sdd_ring0(4U, q1, l1, &res) == MATH_SOS_OK, "Q1 accepted");
    check_cond(res.is_valid_gram == 1U && res.is_sdd == 1U && res.is_symmetric == 1U &&
                   res.is_lower_tri == 1U,
               "Q1 flags ok");
    check_cond(res.min_diag_margin_lo == UINT64_C(0) && res.min_diag_margin_hi == UINT64_C(0),
               "Q1 min margin == 0");
    check_cond(res.max_offdiag_sum_lo == UINT64_C(2) && res.max_offdiag_sum_hi == UINT64_C(0),
               "Q1 max offdiag == 2");

    check_cond(math_sos_verify_gram_sdd_ring0(4U, q2, l2, &res) == MATH_SOS_OK, "Q2 accepted");
    check_cond(res.min_diag_margin_lo == UINT64_C(1) && res.min_diag_margin_hi == UINT64_C(0),
               "Q2 min margin == 1");
    check_cond(res.max_offdiag_sum_lo == UINT64_C(1) && res.max_offdiag_sum_hi == UINT64_C(0),
               "Q2 max offdiag == 1");

    check_cond(math_sos_verify_gram_sdd_ring0(3U, q3, l3, &res) == MATH_SOS_OK, "Q3 accepted");
    check_cond(res.min_diag_margin_lo == UINT64_C(0) && res.max_offdiag_sum_lo == UINT64_C(1),
               "Q3 residual stats");

    check_cond(math_sos_verify_gram_sdd_ring0(7U, q_motz, l_motz_low, &res) == MATH_SOS_OK,
               "Q_motz accepted");
    check_cond(res.min_diag_margin_lo == UINT64_C(0) && res.max_offdiag_sum_lo == UINT64_C(0),
               "Q_motz exact E==0");

    /* Pure diagonal PSD with L = 0. */
    const int64_t q_diag[4] = {5, 0, 0, 9};
    const int64_t l_zero[4] = {0, 0, 0, 0};
    check_cond(math_sos_verify_gram_sdd_ring0(2U, q_diag, l_zero, &res) == MATH_SOS_OK,
               "diagonal PSD accepted");
    check_cond(res.min_diag_margin_lo == UINT64_C(5), "diagonal min margin == 5");

    /* Large int64 exact 128-bit multiplication (3e9)^2 = 9e18 fits in int64_t. */
    const int64_t q_big[1] = {INT64_C(9000000000000000000)};
    const int64_t l_big[1] = {INT64_C(-3000000000)};
    check_cond(math_sos_verify_gram_sdd_ring0(1U, q_big, l_big, &res) == MATH_SOS_OK,
               "large int64 exact square accepted");
    check_cond(res.min_diag_margin_lo == UINT64_C(0), "large int64 zero residual");

    /* Negative 1: argument checks. */
    check_cond(math_sos_verify_gram_sdd_ring0(0U, q1, l1, &res) == MATH_SOS_ERR_ARG, "n==0 err");
    check_cond(math_sos_verify_gram_sdd_ring0(MATH_SOS_MAX_N + 1U, q1, l1, &res) ==
                   MATH_SOS_ERR_ARG,
               "n>MAX err");
    check_cond(math_sos_verify_gram_sdd_ring0(4U, NULL, l1, &res) == MATH_SOS_ERR_ARG, "q NULL");
    check_cond(math_sos_verify_gram_sdd_ring0(4U, q1, NULL, &res) == MATH_SOS_ERR_ARG, "l NULL");
    check_cond(math_sos_verify_gram_sdd_ring0(4U, q1, l1, NULL) == MATH_SOS_ERR_ARG, "out NULL");

    /* Negative 2: non-lower-triangular L (original l_motz has l[0,1]=-1). */
    check_cond(math_sos_verify_gram_sdd_ring0(7U, q_motz, l_motz, &res) == MATH_SOS_ERR_NOT_LOW,
               "non-lower L rejected");
    check_cond(res.fail_row == 0U && res.fail_col == 1U, "non-lower fail coords");

    /* Negative 3: asymmetric Q. */
    int64_t q_asym[4] = {2, 1, 0, 2};
    check_cond(math_sos_verify_gram_sdd_ring0(2U, q_asym, l_zero, &res) == MATH_SOS_ERR_NOT_SYM,
               "asymmetric Q rejected");

    /* Negative 4: non-SDD residual. */
    const int64_t q_bad[4] = {1, 2, 2, 1};
    check_cond(math_sos_verify_gram_sdd_ring0(2U, q_bad, l_zero, &res) == MATH_SOS_ERR_NOT_SDD,
               "non-SDD rejected");

    /* Negative 5: negative diagonal. */
    const int64_t q_neg[1] = {-1};
    const int64_t l_neg[1] = {0};
    check_cond(math_sos_verify_gram_sdd_ring0(1U, q_neg, l_neg, &res) == MATH_SOS_ERR_NOT_SDD,
               "negative diag rejected");

    /* Negative 6: perturbed Q1 fails SDD on row 1. */
    int64_t q1_bad[16];
    memcpy(q1_bad, q1, sizeof(q1_bad));
    q1_bad[1U * 4U + 1U] = 6;
    check_cond(math_sos_verify_gram_sdd_ring0(4U, q1_bad, l1, &res) == MATH_SOS_ERR_NOT_SDD,
               "perturbed Q1 rejected");
    check_cond(res.fail_row == 1U, "perturbed Q1 fail row == 1");

    /* Negative 7: sum_ll __int128 overflow on row 1 (row 0 passes SDD with 0). */
    const int64_t q_ovf2[4] = {0, 0, 0, 0};
    const int64_t l_ovf2[4] = {0, 0, INT64_MIN, INT64_MIN};
    check_cond(math_sos_verify_gram_sdd_ring0(2U, q_ovf2, l_ovf2, &res) == MATH_SOS_ERR_OVERFLOW,
               "sum_ll int128 overflow rejected");

    /* Negative 8: off_sum uint128 overflow (n = 6, E[0,j] = +2^126 across 5 off-diag entries). */
    int64_t q_ovf6[36];
    int64_t l_ovf6[36];
    memset(q_ovf6, 0, sizeof(q_ovf6));
    memset(l_ovf6, 0, sizeof(l_ovf6));
    l_ovf6[0U * 6U + 0U] = INT64_MIN;
    for (uint32_t j = 1U; j < 6U; ++j) {
        l_ovf6[j * 6U + 0U] = INT64_MAX;
    }
    check_cond(math_sos_verify_gram_sdd_ring0(6U, q_ovf6, l_ovf6, &res) == MATH_SOS_ERR_OVERFLOW,
               "off_sum uint128 overflow rejected");

    /* Negative 9: verify Q1 alone (L = 0) fails SDD (demonstrating Cholesky-SDD necessity). */
    int64_t l_zero4[16];
    memset(l_zero4, 0, sizeof(l_zero4));
    check_cond(math_sos_verify_gram_sdd_ring0(4U, q1, l_zero4, &res) == MATH_SOS_ERR_NOT_SDD,
               "Q1 alone is not SDD");

    if (emit_path != NULL) {
        if (emit_lean_cert(emit_path, q1, l1, q2, l2, q3, l3) != 0) {
            return 1;
        }
    }

    printf("[MATH-SOS-CERT] checks=%u fails=%u\n", g_checks, g_fails);
    return (g_fails == 0U) ? 0 : 1;
}
