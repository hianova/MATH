/* SPDX-License-Identifier: MIT */
#include "math_core.h"

/* ============================================================================
 * Ring-0 Freestanding Pure-GPR Helpers (Zero Libc, Zero Div/Mod Instructions)
 * ============================================================================ */

static void math_memzero(void *dst, size_t len) {
    volatile uint8_t *p = (volatile uint8_t *)dst;
    for (size_t i = 0; i < len; i++) {
        p[i] = 0U;
    }
}

static uint64_t math_abs_i64_u64(int64_t v) {
    if (v < 0) {
        return UINT64_C(0) - (uint64_t)v;
    }
    return (uint64_t)v;
}

uint64_t math_udivmod_u64(uint64_t num, uint64_t den, uint64_t *rem_out) {
    if (den == 0U) {
        if (rem_out != NULL) {
            *rem_out = 0U;
        }
        return 0U;
    }
    uint64_t q = 0U;
    uint64_t r = 0U;
    for (int bit = 63; bit >= 0; bit--) {
        r = (r << 1U) | ((num >> (uint32_t)bit) & UINT64_C(1));
        if (r >= den) {
            r -= den;
            q |= (UINT64_C(1) << (uint32_t)bit);
        }
    }
    if (rem_out != NULL) {
        *rem_out = r;
    }
    return q;
}

int64_t math_sdiv_i64(int64_t a, int64_t b) {
    if (b == 0) {
        return 0;
    }
    if (a == INT64_MIN && b == -1) {
        return INT64_MAX;
    }
    uint64_t ua = math_abs_i64_u64(a);
    uint64_t ub = math_abs_i64_u64(b);
    uint64_t uq = math_udivmod_u64(ua, ub, NULL);
    int neg = ((a < 0) != (b < 0)) ? 1 : 0;
    if (neg != 0) {
        return -(int64_t)uq;
    }
    return (int64_t)uq;
}

typedef unsigned __int128 math_u128;
typedef __int128 math_i128;

static math_u128 math_abs_i128_u128(math_i128 v) {
    if (v < 0) {
        return (math_u128)0 - (math_u128)v;
    }
    return (math_u128)v;
}

static math_u128 math_udivmod_u128(math_u128 num, math_u128 den, math_u128 *rem_out) {
    if (den == (math_u128)0) {
        if (rem_out != NULL) {
            *rem_out = 0;
        }
        return 0;
    }
    math_u128 q = 0;
    math_u128 r = 0;
    for (int bit = 127; bit >= 0; bit--) {
        r = (r << 1U) | ((num >> (uint32_t)bit) & (math_u128)1);
        if (r >= den) {
            r -= den;
            q |= ((math_u128)1 << (uint32_t)bit);
        }
    }
    if (rem_out != NULL) {
        *rem_out = r;
    }
    return q;
}

static math_i128 math_sdiv_i128(math_i128 a, math_i128 b) {
    if (b == 0) {
        return 0;
    }
    math_u128 ua = math_abs_i128_u128(a);
    math_u128 ub = math_abs_i128_u128(b);
    math_u128 uq = math_udivmod_u128(ua, ub, NULL);
    int neg = ((a < 0) != (b < 0)) ? 1 : 0;
    if (neg != 0) {
        return -(math_i128)uq;
    }
    return (math_i128)uq;
}

static math_i128 math_smod_i128(math_i128 a, math_i128 b) {
    if (b == 0) {
        return 0;
    }
    math_i128 q = math_sdiv_i128(a, b);
    return a - q * b;
}

static math_u128 math_gcd_u128(math_u128 a, math_u128 b) {
    while (b != (math_u128)0) {
        math_u128 r = 0;
        (void)math_udivmod_u128(a, b, &r);
        a = b;
        b = r;
    }
    return a;
}

uint64_t math_gcd_u64(uint64_t a, uint64_t b) {
    while (b != UINT64_C(0)) {
        uint64_t r = UINT64_C(0);
        (void)math_udivmod_u64(a, b, &r);
        a = b;
        b = r;
    }
    return a;
}

int64_t math_xgcd_i64(int64_t a, int64_t b, int64_t *x_out, int64_t *y_out) {
    int64_t old_r = a;
    int64_t r = b;
    int64_t old_s = 1;
    int64_t s = 0;
    int64_t old_t = 0;
    int64_t t = 1;
    while (r != 0) {
        int64_t q = math_sdiv_i64(old_r, r);
        int64_t next_r = old_r - q * r;
        int64_t next_s = old_s - q * s;
        int64_t next_t = old_t - q * t;
        old_r = r;
        r = next_r;
        old_s = s;
        s = next_s;
        old_t = t;
        t = next_t;
    }
    if (old_r < 0) {
        old_r = -old_r;
        old_s = -old_s;
        old_t = -old_t;
    }
    if (x_out != NULL) {
        *x_out = old_s;
    }
    if (y_out != NULL) {
        *y_out = old_t;
    }
    return old_r;
}

/* ============================================================================
 * 1. Exact Bareiss Fraction-Free Determinant (up to 24x24)
 * ============================================================================ */

int math_bareiss_det_i64(const int64_t *mat, uint32_t n, int64_t *det_out) {
    if (mat == NULL || det_out == NULL || n == 0U || n > MATH_MAX_LAT_N) {
        return -1;
    }
    size_t nu = (size_t)(n & UINT32_C(31));
    if (nu == 0U || nu > (size_t)MATH_MAX_LAT_N) {
        return -1;
    }
    math_i128 a[MATH_MAX_LAT_N][MATH_MAX_LAT_N];
    for (size_t i = 0U; i < nu; i++) {
        for (size_t j = 0U; j < nu; j++) {
            a[i][j] = (math_i128)mat[i * nu + j];
        }
    }
    int sign = 1;
    math_i128 prev_piv = (math_i128)1;
    for (size_t k = 0U; k + 1U < nu; k++) {
        if (a[k][k] == 0) {
            size_t swap_r = k;
            for (size_t r = k + 1U; r < nu; r++) {
                if (a[r][k] != 0) {
                    swap_r = r;
                    break;
                }
            }
            if (swap_r == k) {
                *det_out = 0;
                return 0;
            }
            for (size_t j = k; j < nu; j++) {
                math_i128 tmp = a[k][j];
                a[k][j] = a[swap_r][j];
                a[swap_r][j] = tmp;
            }
            sign = -sign;
        }
        math_i128 piv = a[k][k];
        for (size_t i = k + 1U; i < nu; i++) {
            for (size_t j = k + 1U; j < nu; j++) {
                math_i128 num = a[i][j] * piv - a[i][k] * a[k][j];
                a[i][j] = math_sdiv_i128(num, prev_piv);
            }
        }
        prev_piv = piv;
    }
    math_i128 det = (sign < 0) ? -a[nu - 1U][nu - 1U] : a[nu - 1U][nu - 1U];
    if (det < (math_i128)INT64_MIN || det > (math_i128)INT64_MAX) {
        return -1;
    }
    *det_out = (int64_t)det;
    return 0;
}

/* ============================================================================
 * 2. Exact Integer Smith Normal Form & Simplicial Homology (up to 32x32)
 * ============================================================================ */

static void snf_swap_rows(math_i128 w[MATH_MAX_SNF_N][MATH_MAX_SNF_N], uint32_t cols, uint32_t r1,
                          uint32_t r2) {
    if (r1 == r2) {
        return;
    }
    for (uint32_t j = 0U; j < cols; j++) {
        math_i128 t = w[r1][j];
        w[r1][j] = w[r2][j];
        w[r2][j] = t;
    }
}

static void snf_swap_cols(math_i128 w[MATH_MAX_SNF_N][MATH_MAX_SNF_N], uint32_t rows, uint32_t c1,
                          uint32_t c2) {
    if (c1 == c2) {
        return;
    }
    for (uint32_t i = 0U; i < rows; i++) {
        math_i128 t = w[i][c1];
        w[i][c1] = w[i][c2];
        w[i][c2] = t;
    }
}

int math_snf_i64(const int64_t *mat, uint32_t rows, uint32_t cols, math_snf_res_t *out) {
    if (out == NULL || rows > MATH_MAX_SNF_N || cols > MATH_MAX_SNF_N) {
        return -1;
    }
    if ((rows > 0U && cols > 0U) && mat == NULL) {
        return -1;
    }
    math_memzero(out, sizeof(*out));
    out->rows = rows;
    out->cols = cols;
    if (rows == 0U || cols == 0U) {
        return 0;
    }

    math_i128 w[MATH_MAX_SNF_N][MATH_MAX_SNF_N];
    for (uint32_t i = 0U; i < rows; i++) {
        for (uint32_t j = 0U; j < cols; j++) {
            w[i][j] = (math_i128)mat[(size_t)i * (size_t)cols + (size_t)j];
        }
    }

    uint32_t k = 0U;
    while (k < rows && k < cols) {
        uint32_t best_r = rows;
        uint32_t best_c = cols;
        math_u128 best_abs = 0;
        for (uint32_t i = k; i < rows; i++) {
            for (uint32_t j = k; j < cols; j++) {
                if (w[i][j] != 0) {
                    math_u128 av = math_abs_i128_u128(w[i][j]);
                    if (best_r == rows || av < best_abs) {
                        best_r = i;
                        best_c = j;
                        best_abs = av;
                    }
                }
            }
        }
        if (best_r == rows) {
            break;
        }
        snf_swap_rows(w, cols, k, best_r);
        snf_swap_cols(w, rows, k, best_c);
        if (w[k][k] < 0) {
            for (uint32_t j = k; j < cols; j++) {
                w[k][j] = -w[k][j];
            }
        }

        for (;;) {
            int progress = 0;
            for (uint32_t i = k + 1U; i < rows; i++) {
                if (w[i][k] != 0) {
                    math_i128 q = math_sdiv_i128(w[i][k], w[k][k]);
                    if (q != 0) {
                        for (uint32_t j = k; j < cols; j++) {
                            w[i][j] -= q * w[k][j];
                        }
                    }
                    if (w[i][k] != 0) {
                        snf_swap_rows(w, cols, k, i);
                        if (w[k][k] < 0) {
                            for (uint32_t j = k; j < cols; j++) {
                                w[k][j] = -w[k][j];
                            }
                        }
                        progress = 1;
                        break;
                    }
                }
            }
            if (progress != 0) {
                continue;
            }
            for (uint32_t j = k + 1U; j < cols; j++) {
                if (w[k][j] != 0) {
                    math_i128 q = math_sdiv_i128(w[k][j], w[k][k]);
                    if (q != 0) {
                        for (uint32_t i = k; i < rows; i++) {
                            w[i][j] -= q * w[i][k];
                        }
                    }
                    if (w[k][j] != 0) {
                        snf_swap_cols(w, rows, k, j);
                        if (w[k][k] < 0) {
                            for (uint32_t i = k; i < rows; i++) {
                                w[i][k] = -w[i][k];
                            }
                        }
                        progress = 1;
                        break;
                    }
                }
            }
            if (progress != 0) {
                continue;
            }
            uint32_t bad_i = rows;
            for (uint32_t i = k + 1U; i < rows && bad_i == rows; i++) {
                for (uint32_t j = k + 1U; j < cols; j++) {
                    if (math_smod_i128(w[i][j], w[k][k]) != 0) {
                        bad_i = i;
                        break;
                    }
                }
            }
            if (bad_i != rows) {
                for (uint32_t j = k; j < cols; j++) {
                    w[k][j] += w[bad_i][j];
                }
                progress = 1;
            }
            if (progress == 0) {
                break;
            }
        }
        if (w[k][k] < 0) {
            w[k][k] = -w[k][k];
        }
        if (w[k][k] > (math_i128)INT64_MAX) {
            return -1;
        }
        out->inv_factors[k] = (int64_t)w[k][k];
        if (out->inv_factors[k] > 1) {
            out->torsion[out->torsion_count++] = (uint64_t)out->inv_factors[k];
        }
        k++;
    }
    out->rank = k;
    return 0;
}

static const int64_t *cx_boundary_ptr(const math_complex_t *cx, uint32_t k) {
    if (k == 1U) {
        return cx->d1;
    }
    if (k == 2U) {
        return cx->d2;
    }
    if (k == 3U) {
        return cx->d3;
    }
    if (k == 4U) {
        return cx->d4;
    }
    return NULL;
}

static uint32_t check_chain_pair_zero(const int64_t *a, const int64_t *b, uint32_t m, uint32_t n,
                                      uint32_t p) {
    if (m == 0U || n == 0U || p == 0U) {
        return 1U;
    }
    if (a == NULL || b == NULL) {
        return 0U;
    }
    for (uint32_t i = 0U; i < m; i++) {
        for (uint32_t j = 0U; j < p; j++) {
            math_i128 sum = 0;
            for (uint32_t r = 0U; r < n; r++) {
                sum += (math_i128)a[(size_t)i * (size_t)n + (size_t)r] *
                       (math_i128)b[(size_t)r * (size_t)p + (size_t)j];
            }
            if (sum != 0) {
                return 0U;
            }
        }
    }
    return 1U;
}

int math_compute_homology(const math_complex_t *cx, math_homology_res_t *out) {
    if (cx == NULL || out == NULL || cx->max_dim >= MATH_CX_DIMS) {
        return -1;
    }
    math_memzero(out, sizeof(*out));
    out->max_dim = cx->max_dim;
    for (uint32_t d = 0U; d <= cx->max_dim; d++) {
        if (cx->f_cnt[d] > MATH_MAX_CX_F) {
            return -1;
        }
    }

    out->chain_sq_ok = 1U;
    for (uint32_t k = 1U; k < cx->max_dim; k++) {
        const int64_t *dk = cx_boundary_ptr(cx, k);
        const int64_t *dk1 = cx_boundary_ptr(cx, k + 1U);
        if (check_chain_pair_zero(dk, dk1, cx->f_cnt[k - 1U], cx->f_cnt[k], cx->f_cnt[k + 1U]) ==
            0U) {
            out->chain_sq_ok = 0U;
        }
    }

    uint32_t ranks[MATH_CX_DIMS + 1U] = {0U, 0U, 0U, 0U, 0U, 0U};
    for (uint32_t k = 1U; k <= cx->max_dim; k++) {
        math_snf_res_t snf;
        const int64_t *dk = cx_boundary_ptr(cx, k);
        if (math_snf_i64(dk, cx->f_cnt[k - 1U], cx->f_cnt[k], &snf) != 0) {
            return -1;
        }
        ranks[k] = snf.rank;
        for (uint32_t ti = 0U; ti < snf.torsion_count; ti++) {
            if (out->torsion_count < MATH_MAX_SNF_N) {
                out->torsion_dim[out->torsion_count] = k - 1U;
                out->torsion_order[out->torsion_count] = snf.torsion[ti];
                out->torsion_count++;
            }
        }
    }

    int32_t ef = 0;
    int32_t eb = 0;
    for (uint32_t d = 0U; d <= cx->max_dim; d++) {
        int32_t bk = (int32_t)cx->f_cnt[d] - (int32_t)ranks[d] - (int32_t)ranks[d + 1U];
        if (bk < 0) {
            return -1;
        }
        out->betti[d] = (uint32_t)bk;
        if ((d & 1U) == 0U) {
            ef += (int32_t)cx->f_cnt[d];
            eb += bk;
        } else {
            ef -= (int32_t)cx->f_cnt[d];
            eb -= bk;
        }
    }
    out->euler_f = ef;
    out->euler_b = eb;
    out->euler_poincare_ok = (ef == eb) ? 1U : 0U;
    return 0;
}

/* ============================================================================
 * 3. Exact Rational Bunch-Kaufman Congruence & Unimodular Lattice Classifier
 * ============================================================================ */

typedef struct {
    math_i128 n;
    math_i128 d;
} math_frac_t;

static math_frac_t frac_norm(math_i128 n, math_i128 d) {
    math_frac_t r;
    if (n == 0 || d == 0) {
        r.n = 0;
        r.d = 1;
        return r;
    }
    if (d < 0) {
        n = -n;
        d = -d;
    }
    math_u128 g = math_gcd_u128(math_abs_i128_u128(n), (math_u128)d);
    if (g > 1) {
        n = math_sdiv_i128(n, (math_i128)g);
        d = math_sdiv_i128(d, (math_i128)g);
    }
    r.n = n;
    r.d = d;
    return r;
}

static math_frac_t frac_sub_mul_div(math_frac_t a, math_frac_t b, math_frac_t c, math_frac_t p) {
    math_i128 sub_n = b.n * c.n * p.d;
    math_i128 sub_d = b.d * c.d * p.n;
    math_frac_t q = frac_norm(sub_n, sub_d);
    math_u128 gd = math_gcd_u128((math_u128)a.d, (math_u128)q.d);
    math_i128 ad_g = math_sdiv_i128(a.d, (math_i128)gd);
    math_i128 qd_g = math_sdiv_i128(q.d, (math_i128)gd);
    return frac_norm(a.n * qd_g - q.n * ad_g, ad_g * q.d);
}

static math_frac_t frac_add(math_frac_t a, math_frac_t b) {
    math_u128 gd = math_gcd_u128((math_u128)a.d, (math_u128)b.d);
    math_i128 ad_g = math_sdiv_i128(a.d, (math_i128)gd);
    math_i128 bd_g = math_sdiv_i128(b.d, (math_i128)gd);
    return frac_norm(a.n * bd_g + b.n * ad_g, ad_g * b.d);
}

static math_frac_t frac_mul(math_frac_t a, math_frac_t b) {
    return frac_norm(a.n * b.n, a.d * b.d);
}

static void sym_swap(math_frac_t f[MATH_MAX_LAT_N][MATH_MAX_LAT_N], uint32_t n, uint32_t p,
                     uint32_t q) {
    if (p == q) {
        return;
    }
    for (uint32_t j = 0U; j < n; j++) {
        math_frac_t t = f[p][j];
        f[p][j] = f[q][j];
        f[q][j] = t;
    }
    for (uint32_t i = 0U; i < n; i++) {
        math_frac_t t = f[i][p];
        f[i][p] = f[i][q];
        f[i][q] = t;
    }
}

int math_classify_lattice(const int64_t *mat, uint32_t n, math_lattice_res_t *out) {
    if (mat == NULL || out == NULL || n == 0U || n > MATH_MAX_LAT_N) {
        return -1;
    }
    math_memzero(out, sizeof(*out));
    out->n = n;

    out->is_symmetric = 1U;
    out->is_even = 1U;
    for (uint32_t i = 0U; i < n; i++) {
        int64_t diag = mat[(size_t)i * (size_t)n + (size_t)i];
        if ((math_abs_i64_u64(diag) & UINT64_C(1)) != 0U) {
            out->is_even = 0U;
        }
        for (uint32_t j = i + 1U; j < n; j++) {
            int64_t aij = mat[(size_t)i * (size_t)n + (size_t)j];
            int64_t aji = mat[(size_t)j * (size_t)n + (size_t)i];
            if (aij != aji) {
                out->is_symmetric = 0U;
            }
        }
    }
    if (out->is_symmetric == 0U) {
        return -1;
    }

    if (math_bareiss_det_i64(mat, n, &out->det) != 0) {
        return -1;
    }
    out->is_unimodular = (out->det == 1 || out->det == -1) ? 1U : 0U;

    math_frac_t f[MATH_MAX_LAT_N][MATH_MAX_LAT_N];
    for (uint32_t i = 0U; i < n; i++) {
        for (uint32_t j = 0U; j < n; j++) {
            f[i][j] = frac_norm((math_i128)mat[(size_t)i * (size_t)n + (size_t)j], 1);
        }
    }

    uint32_t k = 0U;
    while (k < n) {
        uint32_t piv = n;
        for (uint32_t p = k; p < n; p++) {
            if (f[p][p].n != 0) {
                piv = p;
                break;
            }
        }
        if (piv < n) {
            sym_swap(f, n, k, piv);
            math_frac_t pval = f[k][k];
            if (pval.n > 0) {
                out->b_plus++;
            } else {
                out->b_minus++;
            }
            for (uint32_t i = k + 1U; i < n; i++) {
                for (uint32_t j = i; j < n; j++) {
                    math_frac_t upd = frac_sub_mul_div(f[i][j], f[i][k], f[k][j], pval);
                    f[i][j] = upd;
                    f[j][i] = upd;
                }
            }
            k++;
            continue;
        }

        /* All remaining diagonal entries are zero: pick non-zero off-diagonal pair (p, q) */
        uint32_t hp = n;
        uint32_t hq = n;
        for (uint32_t p = k; p < n && hp == n; p++) {
            for (uint32_t q = p + 1U; q < n; q++) {
                if (f[p][q].n != 0) {
                    hp = p;
                    hq = q;
                    break;
                }
            }
        }
        if (hp == n) {
            out->nullity = (n > k) ? (uint32_t)((size_t)n - (size_t)k) : 0U;
            break;
        }
        sym_swap(f, n, k, hp);
        if (hq == k) {
            hq = hp;
        }
        sym_swap(f, n, k + 1U, hq);

        math_frac_t cval = f[k][k + 1U];
        out->b_plus++;
        out->b_minus++;
        for (uint32_t i = k + 2U; i < n; i++) {
            for (uint32_t j = i; j < n; j++) {
                math_frac_t num_sum =
                    frac_add(frac_mul(f[i][k], f[k + 1U][j]), frac_mul(f[i][k + 1U], f[k][j]));
                math_frac_t term = frac_norm(num_sum.n * cval.d, num_sum.d * cval.n);
                math_frac_t upd = frac_sub_mul_div(f[i][j], term, frac_norm(1, 1), frac_norm(1, 1));
                f[i][j] = upd;
                f[j][i] = upd;
            }
        }
        k += 2U;
    }

    out->signature = (int64_t)out->b_plus - (int64_t)out->b_minus;
    out->is_definite = (out->nullity == 0U && (out->b_plus == 0U || out->b_minus == 0U)) ? 1U : 0U;

    uint32_t obs = 0U;
    uint64_t abs_sig = math_abs_i64_u64(out->signature);
    if (out->is_unimodular != 0U) {
        obs |= MATH_OBS_TOPO_VALID;
    }
    if (out->is_even != 0U) {
        uint64_t sig_mod16 = abs_sig & UINT64_C(15);
        if (sig_mod16 != UINT64_C(0)) {
            obs |= MATH_OBS_ROKHLIN_FAIL;
        }
        if (out->is_definite != 0U && n > 0U) {
            obs |= MATH_OBS_DONALDSON_FAIL;
        }
        if (abs_sig > UINT64_C(0) &&
            ((uint64_t)n << 3U) < (UINT64_C(10) * abs_sig + UINT64_C(16))) {
            obs |= MATH_OBS_FURUTA_FAIL;
        }
        if (((uint64_t)n << 3U) < UINT64_C(11) * abs_sig) {
            obs |= MATH_OBS_ELEVEN_8_FAIL;
        }
    }
    if (out->is_unimodular != 0U &&
        (obs & (MATH_OBS_ROKHLIN_FAIL | MATH_OBS_DONALDSON_FAIL)) == 0U) {
        obs |= MATH_OBS_SMOOTH_ADMISSIBLE;
    }
    out->obstruction_flags = obs;

    if (out->is_unimodular != 0U && out->is_even != 0U) {
        out->e8_copies = (int32_t)math_sdiv_i64(out->signature, 8);
        uint32_t min_pm = (out->b_plus < out->b_minus) ? out->b_plus : out->b_minus;
        out->h_copies = (int32_t)min_pm;
    }
    return 0;
}

/* ============================================================================
 * 4. Closed 2D Surface & High-Dimensional Surgery Classifiers
 * ============================================================================ */

int math_classify_surface(uint32_t orientable, int32_t chi, math_surface_res_t *out) {
    if (out == NULL) {
        return -1;
    }
    math_memzero(out, sizeof(*out));
    out->orientable = (orientable != 0U) ? 1U : 0U;
    out->chi = chi;
    if (out->orientable != 0U) {
        if (chi > 2 || ((math_abs_i64_u64((int64_t)chi) & UINT64_C(1)) != 0U)) {
            out->valid = 0U;
            return 0;
        }
        out->valid = 1U;
        out->genus_or_crosscap = (2U - (uint32_t)chi) >> 1U;
    } else {
        if (chi > 1) {
            out->valid = 0U;
            return 0;
        }
        out->valid = 1U;
        out->genus_or_crosscap = 2U - (uint32_t)chi;
    }
    return 0;
}

int math_classify_manifold_dim(uint32_t dim, uint32_t pi1_trivial, math_surgery_res_t *out) {
    if (out == NULL) {
        return -1;
    }
    math_memzero(out, sizeof(*out));
    out->dim = dim;
    out->pi1_trivial = (pi1_trivial != 0U) ? 1U : 0U;

    uint32_t mod4 = dim & UINT32_C(3);
    if (mod4 == 0U) {
        out->l_group_kind = MATH_LGROUP_Z;
    } else if (mod4 == 2U) {
        out->l_group_kind = MATH_LGROUP_Z2;
    } else {
        out->l_group_kind = MATH_LGROUP_TRIVIAL;
    }

    static const uint32_t k_theta[12] = {1U, 1U, 1U, 1U, 0U, 1U, 1U, 28U, 2U, 8U, 6U, 992U};
    if (dim < 12U) {
        out->exotic_spheres = k_theta[dim];
    } else {
        out->exotic_spheres = 0U;
    }

    out->markov_nogo = (dim >= 4U && out->pi1_trivial == 0U) ? 1U : 0U;
    out->decidable_class = (dim <= 3U || out->pi1_trivial != 0U) ? 1U : 0U;
    out->smooth_h_cobordism_ok = (dim >= 5U && out->pi1_trivial != 0U) ? 1U : 0U;
    return 0;
}

/* ============================================================================
 * 5. Built-In Canonical Lattices & Simplicial Triangulations
 * ============================================================================ */

static void write_e8_block(int64_t *mat, uint32_t stride, uint32_t off, int64_t sign) {
    static const uint32_t edges[7][2] = {
        {0U, 1U}, {1U, 2U}, {2U, 3U}, {3U, 4U}, {4U, 5U}, {5U, 6U}, {2U, 7U},
    };
    for (uint32_t i = 0U; i < 8U; i++) {
        mat[(size_t)(off + i) * (size_t)stride + (size_t)(off + i)] = 2 * sign;
    }
    for (uint32_t e = 0U; e < 7U; e++) {
        uint32_t u = off + edges[e][0];
        uint32_t v = off + edges[e][1];
        mat[(size_t)u * (size_t)stride + (size_t)v] = -sign;
        mat[(size_t)v * (size_t)stride + (size_t)u] = -sign;
    }
}

static void write_h_block(int64_t *mat, uint32_t stride, uint32_t off) {
    mat[(size_t)off * (size_t)stride + (size_t)(off + 1U)] = 1;
    mat[(size_t)(off + 1U) * (size_t)stride + (size_t)off] = 1;
}

int math_preset_lattice(uint32_t preset_id, int64_t *mat_out, uint32_t *n_out) {
    if (mat_out == NULL || n_out == NULL || preset_id >= MATH_LAT_COUNT) {
        return -1;
    }
    static const uint32_t dims[MATH_LAT_COUNT] = {8U, 8U, 2U, 1U, 2U, 10U, 22U, 16U};
    uint32_t n = dims[preset_id];
    *n_out = n;
    math_memzero(mat_out, (size_t)n * (size_t)n * sizeof(int64_t));

    if (preset_id == MATH_LAT_E8) {
        write_e8_block(mat_out, n, 0U, 1);
    } else if (preset_id == MATH_LAT_NEG_E8) {
        write_e8_block(mat_out, n, 0U, -1);
    } else if (preset_id == MATH_LAT_H || preset_id == MATH_LAT_S2XS2) {
        write_h_block(mat_out, n, 0U);
    } else if (preset_id == MATH_LAT_CP2) {
        mat_out[0] = 1;
    } else if (preset_id == MATH_LAT_ENRIQUES) {
        write_e8_block(mat_out, n, 0U, -1);
        write_h_block(mat_out, n, 8U);
    } else if (preset_id == MATH_LAT_K3) {
        write_e8_block(mat_out, n, 0U, -1);
        write_e8_block(mat_out, n, 8U, -1);
        write_h_block(mat_out, n, 16U);
        write_h_block(mat_out, n, 18U);
        write_h_block(mat_out, n, 20U);
    } else if (preset_id == MATH_LAT_2E8) {
        write_e8_block(mat_out, n, 0U, 1);
        write_e8_block(mat_out, n, 8U, 1);
    }
    return 0;
}

typedef struct {
    uint8_t v[5];
} math_simp_t;

static void sort_simplex(math_simp_t *s, uint32_t len) {
    for (uint32_t i = 0U; i < len; i++) {
        for (uint32_t j = i + 1U; j < len; j++) {
            if (s->v[j] < s->v[i]) {
                uint8_t tmp = s->v[i];
                s->v[i] = s->v[j];
                s->v[j] = tmp;
            }
        }
    }
}

static int simp_equal(const math_simp_t *a, const math_simp_t *b, uint32_t len) {
    for (uint32_t i = 0U; i < len; i++) {
        if (a->v[i] != b->v[i]) {
            return 0;
        }
    }
    return 1;
}

static uint32_t insert_unique_simp(math_simp_t list[MATH_MAX_CX_F], uint32_t cnt,
                                   const math_simp_t *s, uint32_t len) {
    for (uint32_t i = 0U; i < cnt; i++) {
        if (simp_equal(&list[i], s, len) != 0) {
            return cnt;
        }
    }
    if (cnt < MATH_MAX_CX_F) {
        list[cnt] = *s;
        return cnt + 1U;
    }
    return cnt;
}

static void build_boundary_mat(const math_simp_t lower[MATH_MAX_CX_F], uint32_t low_cnt,
                               const math_simp_t upper[MATH_MAX_CX_F], uint32_t up_cnt,
                               uint32_t up_dim, int64_t *out_mat) {
    for (uint32_t col = 0U; col < up_cnt; col++) {
        for (uint32_t omit = 0U; omit <= up_dim; omit++) {
            math_simp_t sub;
            uint32_t wi = 0U;
            for (uint32_t p = 0U; p <= up_dim; p++) {
                if (p != omit) {
                    sub.v[wi++] = upper[col].v[p];
                }
            }
            for (uint32_t row = 0U; row < low_cnt; row++) {
                if (simp_equal(&lower[row], &sub, up_dim) != 0) {
                    out_mat[(size_t)row * (size_t)up_cnt + (size_t)col] +=
                        ((omit & 1U) == 0U) ? 1 : -1;
                    break;
                }
            }
        }
    }
}

static void populate_complex_from_top(math_complex_t *cx, uint32_t num_v, uint32_t top_dim,
                                      const math_simp_t *top_simps, uint32_t top_cnt) {
    if (top_dim >= MATH_CX_DIMS) {
        return;
    }
    math_simp_t simps[MATH_CX_DIMS][MATH_MAX_CX_F];
    uint32_t cnt[MATH_CX_DIMS] = {0U, 0U, 0U, 0U, 0U};
    math_memzero(simps, sizeof(simps));

    for (uint32_t v = 0U; v < num_v; v++) {
        math_simp_t s;
        math_memzero(&s, sizeof(s));
        s.v[0] = (uint8_t)v;
        cnt[0] = insert_unique_simp(simps[0], cnt[0], &s, 1U);
    }
    for (uint32_t i = 0U; i < top_cnt; i++) {
        math_simp_t s = top_simps[i];
        sort_simplex(&s, top_dim + 1U);
        cnt[top_dim] = insert_unique_simp(simps[top_dim], cnt[top_dim], &s, top_dim + 1U);
    }
    for (uint32_t d = top_dim; d >= 2U; d--) {
        for (uint32_t i = 0U; i < cnt[d]; i++) {
            for (uint32_t omit = 0U; omit <= d; omit++) {
                math_simp_t sub;
                math_memzero(&sub, sizeof(sub));
                uint32_t wi = 0U;
                for (uint32_t p = 0U; p <= d; p++) {
                    if (p != omit) {
                        sub.v[wi++] = simps[d][i].v[p];
                    }
                }
                cnt[d - 1U] = insert_unique_simp(simps[d - 1U], cnt[d - 1U], &sub, d);
            }
        }
    }

    cx->max_dim = top_dim;
    for (uint32_t d = 0U; d <= top_dim; d++) {
        cx->f_cnt[d] = cnt[d];
    }
    if (top_dim >= 1U) {
        build_boundary_mat(simps[0], cnt[0], simps[1], cnt[1], 1U, cx->d1);
    }
    if (top_dim >= 2U) {
        build_boundary_mat(simps[1], cnt[1], simps[2], cnt[2], 2U, cx->d2);
    }
    if (top_dim >= 3U) {
        build_boundary_mat(simps[2], cnt[2], simps[3], cnt[3], 3U, cx->d3);
    }
    if (top_dim >= 4U) {
        build_boundary_mat(simps[3], cnt[3], simps[4], cnt[4], 4U, cx->d4);
    }
}

int math_preset_complex(uint32_t preset_id, math_complex_t *cx_out) {
    if (cx_out == NULL || preset_id >= MATH_CX_COUNT) {
        return -1;
    }
    math_memzero(cx_out, sizeof(*cx_out));
    math_simp_t top[MATH_MAX_CX_F];
    math_memzero(top, sizeof(top));

    if (preset_id == MATH_CX_S2) {
        static const uint8_t s2_f[4][3] = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}};
        for (uint32_t i = 0U; i < 4U; i++) {
            top[i].v[0] = s2_f[i][0];
            top[i].v[1] = s2_f[i][1];
            top[i].v[2] = s2_f[i][2];
        }
        populate_complex_from_top(cx_out, 4U, 2U, top, 4U);
    } else if (preset_id == MATH_CX_T2) {
        uint32_t idx = 0U;
        for (uint32_t v = 0U; v < 7U; v++) {
            uint32_t v1 = (v + 1U >= 7U) ? (v + 1U - 7U) : (v + 1U);
            uint32_t v2 = (v + 2U >= 7U) ? (v + 2U - 7U) : (v + 2U);
            uint32_t v3 = (v + 3U >= 7U) ? (v + 3U - 7U) : (v + 3U);
            top[idx].v[0] = (uint8_t)v;
            top[idx].v[1] = (uint8_t)v1;
            top[idx].v[2] = (uint8_t)v3;
            idx++;
            top[idx].v[0] = (uint8_t)v;
            top[idx].v[1] = (uint8_t)v2;
            top[idx].v[2] = (uint8_t)v3;
            idx++;
        }
        populate_complex_from_top(cx_out, 7U, 2U, top, 14U);
    } else if (preset_id == MATH_CX_RP2) {
        static const uint8_t rp2_f[10][3] = {
            {0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 5, 1},
            {1, 2, 4}, {2, 3, 5}, {3, 4, 1}, {4, 5, 2}, {5, 1, 3},
        };
        for (uint32_t i = 0U; i < 10U; i++) {
            top[i].v[0] = rp2_f[i][0];
            top[i].v[1] = rp2_f[i][1];
            top[i].v[2] = rp2_f[i][2];
        }
        populate_complex_from_top(cx_out, 6U, 2U, top, 10U);
    } else if (preset_id == MATH_CX_KLEIN) {
        static const uint8_t k_f[18][3] = {
            {0, 3, 4}, {0, 1, 4}, {1, 4, 5}, {1, 2, 5}, {2, 3, 5}, {0, 2, 3},
            {3, 6, 7}, {3, 4, 7}, {4, 7, 8}, {4, 5, 8}, {5, 6, 8}, {3, 5, 6},
            {0, 2, 6}, {2, 6, 7}, {1, 2, 7}, {1, 7, 8}, {0, 1, 8}, {0, 6, 8},
        };
        for (uint32_t i = 0U; i < 18U; i++) {
            top[i].v[0] = k_f[i][0];
            top[i].v[1] = k_f[i][1];
            top[i].v[2] = k_f[i][2];
        }
        populate_complex_from_top(cx_out, 9U, 2U, top, 18U);
    } else if (preset_id == MATH_CX_S3) {
        uint32_t idx = 0U;
        for (uint32_t skip = 0U; skip < 5U; skip++) {
            uint32_t w = 0U;
            for (uint32_t v = 0U; v < 5U; v++) {
                if (v != skip) {
                    top[idx].v[w++] = (uint8_t)v;
                }
            }
            idx++;
        }
        populate_complex_from_top(cx_out, 5U, 3U, top, 5U);
    } else if (preset_id == MATH_CX_S4) {
        uint32_t idx = 0U;
        for (uint32_t skip = 0U; skip < 6U; skip++) {
            uint32_t w = 0U;
            for (uint32_t v = 0U; v < 6U; v++) {
                if (v != skip) {
                    top[idx].v[w++] = (uint8_t)v;
                }
            }
            idx++;
        }
        populate_complex_from_top(cx_out, 6U, 4U, top, 6U);
    }
    return 0;
}

/* ============================================================================
 * 6. Schema-Verified Arena Serialization (0 memcpy)
 * ============================================================================ */

uint64_t math_fnv1a_u64(const void *data, size_t len) {
    const uint8_t *p = (const uint8_t *)data;
    uint64_t h = UINT64_C(14695981039346656037);
    for (size_t i = 0; i < len; i++) {
        h ^= (uint64_t)p[i];
        h *= UINT64_C(1099511628211);
    }
    return h;
}

void math_arena_record_lattice(MathArenaMap *map, uint32_t slot_idx, const math_lattice_res_t *r) {
    if (map == NULL || r == NULL || slot_idx >= MATH_COUNT_LATTICE_META) {
        return;
    }
    map->lattice_meta[slot_idx].rank = r->n;
    map->lattice_meta[slot_idx].b_plus = r->b_plus;
    map->lattice_meta[slot_idx].b_minus = r->b_minus;
    map->lattice_meta[slot_idx].is_even = r->is_even;
    map->lattice_meta[slot_idx].is_unimodular = r->is_unimodular;
    map->lattice_meta[slot_idx].obstruction_flags = r->obstruction_flags;
    map->lattice_meta[slot_idx].det = r->det;
    map->lattice_meta[slot_idx].signature = r->signature;
    map->lattice_meta[slot_idx].e8_copies = r->e8_copies;
    map->lattice_meta[slot_idx].h_copies = r->h_copies;
    map->lattice_meta[slot_idx].pad0 = UINT64_C(0);
    map->lattice_meta[slot_idx].pad1 = UINT64_C(0);
}

void math_arena_record_homology(MathArenaMap *map, uint32_t slot_idx,
                                const math_homology_res_t *r) {
    if (map == NULL || r == NULL || slot_idx >= MATH_COUNT_HOMOLOGY_META) {
        return;
    }
    map->homology_meta[slot_idx].max_dim = r->max_dim;
    map->homology_meta[slot_idx].euler_f = r->euler_f;
    map->homology_meta[slot_idx].euler_b = r->euler_b;
    map->homology_meta[slot_idx].euler_ok = r->euler_poincare_ok;
    map->homology_meta[slot_idx].chain_sq_ok = r->chain_sq_ok;
    map->homology_meta[slot_idx].torsion_count = r->torsion_count;
    map->homology_meta[slot_idx].betti0 = r->betti[0];
    map->homology_meta[slot_idx].betti1 = r->betti[1];
    map->homology_meta[slot_idx].betti2 = r->betti[2];
    map->homology_meta[slot_idx].betti3 = r->betti[3];
    map->homology_meta[slot_idx].betti4 = r->betti[4];
    map->homology_meta[slot_idx].h1_torsion_0 =
        (r->torsion_count >= 1U) ? (uint32_t)r->torsion_order[0] : 0U;
    map->homology_meta[slot_idx].h1_torsion_1 =
        (r->torsion_count >= 2U) ? (uint32_t)r->torsion_order[1] : 0U;
    map->homology_meta[slot_idx].h2_torsion_0 = 0U;
    map->homology_meta[slot_idx].pad0 = UINT64_C(0);
}

void math_arena_record_surgery(MathArenaMap *map, uint32_t slot_idx, const math_surgery_res_t *r,
                               uint64_t mdl_inv_bits, uint64_t mdl_tri_bits) {
    if (map == NULL || r == NULL || slot_idx >= MATH_COUNT_SURGERY_META) {
        return;
    }
    map->surgery_meta[slot_idx].dim = r->dim;
    map->surgery_meta[slot_idx].pi1_trivial = r->pi1_trivial;
    map->surgery_meta[slot_idx].l_group_kind = r->l_group_kind;
    map->surgery_meta[slot_idx].exotic_spheres = r->exotic_spheres;
    map->surgery_meta[slot_idx].decidable_class = r->decidable_class;
    map->surgery_meta[slot_idx].reserved_pad = 0U;
    map->surgery_meta[slot_idx].mdl_inv_bits = mdl_inv_bits;
    map->surgery_meta[slot_idx].mdl_tri_bits = mdl_tri_bits;
    map->surgery_meta[slot_idx].pad0 = UINT64_C(0);
    map->surgery_meta[slot_idx].pad1 = UINT64_C(0);
    map->surgery_meta[slot_idx].pad2 = UINT64_C(0);
}
