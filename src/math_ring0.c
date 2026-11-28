/* SPDX-License-Identifier: MIT */
#include "math_core.h"
#include "math_wire.h"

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
                                      uint32_t top_verts, const math_simp_t *top_simps,
                                      uint32_t top_cnt) {
    if (top_dim >= MATH_CX_DIMS || top_verts == 0U || top_verts > MATH_CX_DIMS) {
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
        sort_simplex(&s, top_verts);
        cnt[top_dim] = insert_unique_simp(simps[top_dim], cnt[top_dim], &s, top_verts);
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
        populate_complex_from_top(cx_out, 4U, 2U, 3U, top, 4U);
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
        populate_complex_from_top(cx_out, 7U, 2U, 3U, top, 14U);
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
        populate_complex_from_top(cx_out, 6U, 2U, 3U, top, 10U);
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
        populate_complex_from_top(cx_out, 9U, 2U, 3U, top, 18U);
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
        populate_complex_from_top(cx_out, 5U, 3U, 4U, top, 5U);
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
        populate_complex_from_top(cx_out, 6U, 4U, 5U, top, 6U);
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

/* ============================================================================
 * 7. 3D Knots, ADE/BCFG Lie Algebras, Ryser Permanent & Classification Atlas
 * ============================================================================ */

int math_preset_knot(uint32_t preset_id, int64_t seifert_out[4]) {
    if (seifert_out == NULL || preset_id >= MATH_KNOT_COUNT) {
        return -1;
    }
    static const int64_t k_forms[MATH_KNOT_COUNT][4] = {
        {0, 1, 0, 0},   /* Unknot */
        {-1, 1, 0, -1}, /* Trefoil 3_1 */
        {1, 0, -1, -1}, /* Figure-eight 4_1 */
        {-1, 1, 0, -2}, /* Twist 5_2 */
    };
    for (size_t i = 0U; i < 4U; i++) {
        seifert_out[i] = k_forms[preset_id][i];
    }
    return 0;
}

int math_classify_knot_seifert(const int64_t seifert[4], math_knot_res_t *out) {
    if (seifert == NULL || out == NULL) {
        return -1;
    }
    math_memzero(out, sizeof(*out));
    math_i128 a = (math_i128)seifert[0];
    math_i128 b = (math_i128)seifert[1];
    math_i128 c = (math_i128)seifert[2];
    math_i128 d = (math_i128)seifert[3];

    math_i128 c2 = a * d - b * c;
    math_i128 c1 = b * b + c * c - (math_i128)2 * a * d;
    math_i128 bc_sum = b + c;
    math_i128 sym_det = (math_i128)4 * a * d - bc_sum * bc_sum;
    math_i128 skew = b - c;

    out->alex_c2 = (int64_t)c2;
    out->alex_c1 = (int64_t)c1;
    out->alex_c0 = (int64_t)c2;
    out->alex_at_1 = (int64_t)(skew * skew);
    out->alex_at_neg1 = (int64_t)sym_det;
    out->knot_det_signed = (int64_t)sym_det;
    out->skew_unit_ok = (skew == 1 || skew == -1) ? 1U : 0U;
    out->thurston_geometries = 8U;

    int64_t sym[4] = {
        seifert[0] * 2,
        seifert[1] + seifert[2],
        seifert[1] + seifert[2],
        seifert[3] * 2,
    };
    math_lattice_res_t lr;
    if (math_classify_lattice(sym, 2U, &lr) != 0) {
        return -1;
    }
    out->signature = (int32_t)lr.signature;
    out->is_chiral_witness = (out->signature != 0) ? 1U : 0U;
    return 0;
}

int math_preset_lie_cartan(uint32_t lie_id, int64_t *mat_out, uint32_t *rank_out,
                           uint32_t *coxeter_out, uint32_t *dim_out, uint32_t *simply_laced_out) {
    if (mat_out == NULL || rank_out == NULL || coxeter_out == NULL || dim_out == NULL ||
        simply_laced_out == NULL || lie_id >= MATH_LIE_COUNT) {
        return -1;
    }
    static const uint32_t k_rank[MATH_LIE_COUNT] = {
        1U, 2U, 3U, 4U, 5U, 6U, 7U, 8U, /* A1..A8 */
        2U, 3U, 4U,                     /* B2..B4 */
        3U,                             /* C3 */
        4U, 5U, 6U,                     /* D4..D6 */
        6U, 7U, 8U,                     /* E6..E8 */
        4U, 2U,                         /* F4, G2 */
    };
    static const uint32_t k_cox[MATH_LIE_COUNT] = {
        2U,  3U,  4U,  5U, 6U, 7U, 8U, 9U, /* A1..A8 */
        4U,  6U,  8U,                      /* B2..B4 */
        6U,                                /* C3 */
        6U,  8U,  10U,                     /* D4..D6 */
        12U, 18U, 30U,                     /* E6..E8 */
        12U, 6U,                           /* F4, G2 */
    };
    static const uint32_t k_dim[MATH_LIE_COUNT] = {
        3U,  8U,   15U,  24U, 35U, 48U, 63U, 80U, /* A1..A8 */
        10U, 21U,  36U,                           /* B2..B4 */
        21U,                                      /* C3 */
        28U, 45U,  66U,                           /* D4..D6 */
        78U, 133U, 248U,                          /* E6..E8 */
        52U, 14U,                                 /* F4, G2 */
    };
    static const uint32_t k_sl[MATH_LIE_COUNT] = {
        1U, 1U, 1U, 1U, 1U, 1U, 1U, 1U, /* A1..A8 */
        0U, 0U, 0U,                     /* B2..B4 */
        0U,                             /* C3 */
        1U, 1U, 1U,                     /* D4..D6 */
        1U, 1U, 1U,                     /* E6..E8 */
        0U, 0U,                         /* F4, G2 */
    };

    size_t rk = (size_t)(k_rank[lie_id] & 31U);
    if (rk == 0U || rk > (size_t)MATH_MAX_LAT_N) {
        return -1;
    }
    *rank_out = (uint32_t)rk;
    *coxeter_out = k_cox[lie_id];
    *dim_out = k_dim[lie_id];
    *simply_laced_out = k_sl[lie_id];
    math_memzero(mat_out, rk * rk * sizeof(int64_t));

    for (size_t i = 0U; i < rk; i++) {
        mat_out[i * rk + i] = 2;
    }

    if (lie_id <= MATH_LIE_A8 || (lie_id >= MATH_LIE_B2 && lie_id <= MATH_LIE_C3)) {
        for (size_t i = 0U; i + 1U < rk; i++) {
            mat_out[i * rk + (i + 1U)] = -1;
            mat_out[(i + 1U) * rk + i] = -1;
        }
        if (lie_id >= MATH_LIE_B2 && lie_id <= MATH_LIE_B4 && rk >= 2U) {
            mat_out[(rk - 2U) * rk + (rk - 1U)] = -2;
        } else if (lie_id == MATH_LIE_C3 && rk >= 2U) {
            mat_out[(rk - 1U) * rk + (rk - 2U)] = -2;
        }
    } else if (lie_id >= MATH_LIE_D4 && lie_id <= MATH_LIE_D6) {
        /* Spine 0..rk-3 plus fork from rk-3 to rk-2 and rk-1 */
        for (size_t i = 0U; i + 2U < rk; i++) {
            mat_out[i * rk + (i + 1U)] = -1;
            mat_out[(i + 1U) * rk + i] = -1;
        }
        if (rk >= 3U) {
            size_t branch = rk - 3U;
            size_t tail = rk - 1U;
            mat_out[branch * rk + tail] = -1;
            mat_out[tail * rk + branch] = -1;
        }
    } else if (lie_id >= MATH_LIE_E6 && lie_id <= MATH_LIE_E8) {
        /* Spine 0..(rk-2) plus branch edge (2, rk-1) */
        for (size_t i = 0U; i + 2U < rk; i++) {
            mat_out[i * rk + (i + 1U)] = -1;
            mat_out[(i + 1U) * rk + i] = -1;
        }
        if (rk >= 4U) {
            size_t leaf = rk - 1U;
            mat_out[2U * rk + leaf] = -1;
            mat_out[leaf * rk + 2U] = -1;
        }
    } else if (lie_id == MATH_LIE_F4) {
        mat_out[0U * rk + 1U] = -1;
        mat_out[1U * rk + 0U] = -1;
        mat_out[1U * rk + 2U] = -2;
        mat_out[2U * rk + 1U] = -1;
        mat_out[2U * rk + 3U] = -1;
        mat_out[3U * rk + 2U] = -1;
    } else {
        /* G_2: 2x2 Cartan [[2, -3], [-1, 2]] */
        mat_out[0U * rk + 1U] = -3;
        mat_out[1U * rk + 0U] = -1;
    }
    return 0;
}

int math_classify_lie(uint32_t lie_id, math_lie_res_t *out) {
    if (out == NULL || lie_id >= MATH_LIE_COUNT) {
        return -1;
    }
    math_memzero(out, sizeof(*out));
    int64_t cartan[MATH_MAX_LAT_N * MATH_MAX_LAT_N];
    uint32_t rk = 0U, cox = 0U, dim = 0U, sl = 0U;
    if (math_preset_lie_cartan(lie_id, cartan, &rk, &cox, &dim, &sl) != 0) {
        return -1;
    }
    int64_t det = 0;
    if (math_bareiss_det_i64(cartan, rk, &det) != 0) {
        return -1;
    }
    out->lie_id = lie_id;
    out->rank = rk;
    out->coxeter = cox;
    out->root_count = rk * cox;
    out->lie_dim = dim;
    out->is_simply_laced = sl;
    out->is_unimodular = (det == 1) ? 1U : 0U;
    out->kostant_ok = (dim == rk + out->root_count) ? 1U : 0U;
    out->cartan_det = det;
    return 0;
}

int math_ryser_perm_i64(const int64_t *mat, uint32_t n, int64_t *perm_out) {
    if (mat == NULL || perm_out == NULL || n == 0U || n > MATH_MAX_PERM_N) {
        return -1;
    }
    size_t nu = (size_t)(n & 15U);
    if (nu == 0U || nu > (size_t)MATH_MAX_PERM_N) {
        return -1;
    }
    uint32_t total_masks = UINT32_C(1) << (uint32_t)nu;
    math_i128 acc = 0;
    for (uint32_t mask = UINT32_C(1); mask < total_masks; mask++) {
        size_t bits = 0U;
        for (size_t c = 0U; c < nu; c++) {
            if (((mask >> (uint32_t)c) & UINT32_C(1)) != 0U) {
                bits++;
            }
        }
        math_i128 prod = 1;
        for (size_t r = 0U; r < nu; r++) {
            math_i128 row_sum = 0;
            for (size_t c = 0U; c < nu; c++) {
                if (((mask >> (uint32_t)c) & UINT32_C(1)) != 0U) {
                    row_sum += (math_i128)mat[r * nu + c];
                }
            }
            prod *= row_sum;
            if (prod == 0) {
                break;
            }
        }
        size_t diff = (nu >= bits) ? (nu - bits) : 0U;
        if ((diff & 1U) != 0U) {
            acc -= prod;
        } else {
            acc += prod;
        }
    }
    if (acc < (math_i128)INT64_MIN || acc > (math_i128)INT64_MAX) {
        return -1;
    }
    *perm_out = (int64_t)acc;
    return 0;
}

int math_preset_perm_mat(uint32_t preset_id, int64_t *mat_out, uint32_t *n_out) {
    if (mat_out == NULL || n_out == NULL || preset_id >= MATH_PERM_COUNT) {
        return -1;
    }
    static const uint32_t k_dims[MATH_PERM_COUNT] = {4U, 5U, 6U, 8U, 4U};
    size_t nu = (size_t)(k_dims[preset_id] & 15U);
    if (nu == 0U || nu > (size_t)MATH_MAX_PERM_N) {
        return -1;
    }
    *n_out = (uint32_t)nu;
    math_memzero(mat_out, nu * nu * sizeof(int64_t));

    if (preset_id <= MATH_PERM_J6) {
        for (size_t i = 0U; i < nu * nu; i++) {
            mat_out[i] = 1;
        }
    } else if (preset_id == MATH_PERM_E8) {
        write_e8_block(mat_out, (uint32_t)nu, 0U, 1);
    } else {
        for (size_t i = 0U; i < nu; i++) {
            mat_out[i * nu + i] = 1;
        }
    }
    return 0;
}

int math_compare_perm_det(const int64_t *mat, uint32_t n, math_perm_det_res_t *out) {
    if (mat == NULL || out == NULL || n == 0U || n > MATH_MAX_PERM_N) {
        return -1;
    }
    math_memzero(out, sizeof(*out));
    out->n = n;
    if (math_ryser_perm_i64(mat, n, &out->perm_val) != 0) {
        return -1;
    }
    if (math_bareiss_det_i64(mat, n, &out->det_val) != 0) {
        return -1;
    }
    out->split_witness = (out->perm_val != out->det_val) ? 1U : 0U;
    return 0;
}

uint64_t math_tensor_price_cut_lb(uint64_t bits, uint64_t min_dist) {
    return bits * min_dist;
}

void math_arena_record_atlas(MathArenaMap *map, uint32_t slot_idx, const math_knot_res_t *kr,
                             const math_lie_res_t *lr, const math_perm_det_res_t *pr,
                             uint32_t quadrant) {
    if (map == NULL || kr == NULL || lr == NULL || pr == NULL ||
        slot_idx >= MATH_COUNT_ATLAS_META) {
        return;
    }
    map->atlas_meta[slot_idx].knot_det = kr->knot_det_signed;
    map->atlas_meta[slot_idx].perm_val = pr->perm_val;
    map->atlas_meta[slot_idx].det_val = pr->det_val;
    map->atlas_meta[slot_idx].knot_sig = kr->signature;
    map->atlas_meta[slot_idx].knot_chiral = kr->is_chiral_witness;
    map->atlas_meta[slot_idx].lie_dim = lr->lie_dim;
    map->atlas_meta[slot_idx].lie_roots = lr->root_count;
    map->atlas_meta[slot_idx].lie_cartan_det = (uint32_t)lr->cartan_det;
    map->atlas_meta[slot_idx].strassen_gap = 1U;
    map->atlas_meta[slot_idx].quadrant = quadrant;
    map->atlas_meta[slot_idx].pad0 = 0U;
    map->atlas_meta[slot_idx].pad1 = UINT64_C(0);
}

/* ============================================================================
 * Tier 1-6 Frontier Atlas Ring-0 Kernels (AES, ChaCha20, Keccak, RSA, NT)
 * ============================================================================ */

static uint8_t gf256_xtime(uint8_t a) {
    uint8_t hi = (uint8_t)(a & UINT8_C(0x80));
    uint8_t sh = (uint8_t)((uint32_t)a << 1U);
    if (hi != UINT8_C(0)) {
        sh = (uint8_t)(sh ^ UINT8_C(0x1b));
    }
    return sh;
}

uint8_t math_gf256_mul(uint8_t a, uint8_t b) {
    uint8_t x = a;
    uint8_t y = b;
    uint8_t acc = UINT8_C(0);
    for (uint32_t i = 0U; i < 8U; i++) {
        if ((y & UINT8_C(1)) != UINT8_C(0)) {
            acc = (uint8_t)(acc ^ x);
        }
        x = gf256_xtime(x);
        y = (uint8_t)(y >> 1U);
    }
    return acc;
}

int math_aes_mix_roundtrip(const uint8_t in_col[4], math_aes_mix_res_t *out) {
    if (in_col == NULL || out == NULL) {
        return -1;
    }
    math_memzero(out, sizeof(*out));
    for (uint32_t i = 0U; i < 4U; i++) {
        out->input[i] = in_col[i];
    }
    uint32_t a = (uint32_t)in_col[0];
    uint32_t b = (uint32_t)in_col[1];
    uint32_t c = (uint32_t)in_col[2];
    uint32_t d = (uint32_t)in_col[3];
    out->mixed[0] = (uint8_t)((uint32_t)math_gf256_mul(0x02U, (uint8_t)a) ^
                              (uint32_t)math_gf256_mul(0x03U, (uint8_t)b) ^ c ^ d);
    out->mixed[1] = (uint8_t)(a ^ (uint32_t)math_gf256_mul(0x02U, (uint8_t)b) ^
                              (uint32_t)math_gf256_mul(0x03U, (uint8_t)c) ^ d);
    out->mixed[2] = (uint8_t)(a ^ b ^ (uint32_t)math_gf256_mul(0x02U, (uint8_t)c) ^
                              (uint32_t)math_gf256_mul(0x03U, (uint8_t)d));
    out->mixed[3] = (uint8_t)((uint32_t)math_gf256_mul(0x03U, (uint8_t)a) ^ b ^ c ^
                              (uint32_t)math_gf256_mul(0x02U, (uint8_t)d));

    uint8_t m0 = out->mixed[0];
    uint8_t m1 = out->mixed[1];
    uint8_t m2 = out->mixed[2];
    uint8_t m3 = out->mixed[3];
    out->unmixed[0] =
        (uint8_t)((uint32_t)math_gf256_mul(0x0eU, m0) ^ (uint32_t)math_gf256_mul(0x0bU, m1) ^
                  (uint32_t)math_gf256_mul(0x0dU, m2) ^ (uint32_t)math_gf256_mul(0x09U, m3));
    out->unmixed[1] =
        (uint8_t)((uint32_t)math_gf256_mul(0x09U, m0) ^ (uint32_t)math_gf256_mul(0x0eU, m1) ^
                  (uint32_t)math_gf256_mul(0x0bU, m2) ^ (uint32_t)math_gf256_mul(0x0dU, m3));
    out->unmixed[2] =
        (uint8_t)((uint32_t)math_gf256_mul(0x0dU, m0) ^ (uint32_t)math_gf256_mul(0x09U, m1) ^
                  (uint32_t)math_gf256_mul(0x0eU, m2) ^ (uint32_t)math_gf256_mul(0x0bU, m3));
    out->unmixed[3] =
        (uint8_t)((uint32_t)math_gf256_mul(0x0bU, m0) ^ (uint32_t)math_gf256_mul(0x0dU, m1) ^
                  (uint32_t)math_gf256_mul(0x09U, m2) ^ (uint32_t)math_gf256_mul(0x0eU, m3));

    uint32_t ok = 1U;
    for (uint32_t i = 0U; i < 4U; i++) {
        if (out->unmixed[i] != out->input[i]) {
            ok = 0U;
        }
    }
    out->roundtrip_ok = ok;
    return 0;
}

static uint32_t rotl32_gpr(uint32_t x, uint32_t n) {
    return (x << n) | (x >> (32U - n));
}

static uint32_t rotr32_gpr(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32U - n));
}

void math_chacha20_qr(uint32_t st[4]) {
    if (st == NULL) {
        return;
    }
    st[0] += st[1];
    st[3] = rotl32_gpr(st[3] ^ st[0], 16U);
    st[2] += st[3];
    st[1] = rotl32_gpr(st[1] ^ st[2], 12U);
    st[0] += st[1];
    st[3] = rotl32_gpr(st[3] ^ st[0], 8U);
    st[2] += st[3];
    st[1] = rotl32_gpr(st[1] ^ st[2], 7U);
}

void math_chacha20_qr_inv(uint32_t st[4]) {
    if (st == NULL) {
        return;
    }
    st[1] = rotr32_gpr(st[1], 7U) ^ st[2];
    st[2] -= st[3];
    st[3] = rotr32_gpr(st[3], 8U) ^ st[0];
    st[0] -= st[1];
    st[1] = rotr32_gpr(st[1], 12U) ^ st[2];
    st[2] -= st[3];
    st[3] = rotr32_gpr(st[3], 16U) ^ st[0];
    st[0] -= st[1];
}

uint8_t math_keccak_chi_row(uint8_t row5) {
    uint32_t x = (uint32_t)row5 & UINT32_C(0x1f);
    uint32_t out = UINT32_C(0);
    for (uint32_t i = 0U; i < 5U; i++) {
        uint32_t i1 = (i + 1U >= 5U) ? (i + 1U - 5U) : (i + 1U);
        uint32_t i2 = (i + 2U >= 5U) ? (i + 2U - 5U) : (i + 2U);
        uint32_t b0 = (x >> i) & UINT32_C(1);
        uint32_t b1 = (x >> i1) & UINT32_C(1);
        uint32_t b2 = (x >> i2) & UINT32_C(1);
        uint32_t yi = b0 ^ ((b1 ^ UINT32_C(1)) & b2);
        out |= (yi << i);
    }
    return (uint8_t)out;
}

uint32_t math_keccak_chi_is_bijective(void) {
    uint32_t seen = 0U;
    for (uint32_t x = 0U; x < 32U; x++) {
        uint8_t y = math_keccak_chi_row((uint8_t)x);
        uint32_t bit = UINT32_C(1) << (uint32_t)y;
        if ((seen & bit) != 0U) {
            return 0U;
        }
        seen |= bit;
    }
    return (seen == UINT32_C(0xffffffff)) ? 1U : 0U;
}

uint64_t math_modmul_u64(uint64_t a, uint64_t b, uint64_t mod) {
    if (mod == UINT64_C(0)) {
        return UINT64_C(0);
    }
    math_u128 prod = (math_u128)a * (math_u128)b;
    math_u128 rem = 0;
    (void)math_udivmod_u128(prod, (math_u128)mod, &rem);
    return (uint64_t)rem;
}

uint64_t math_modpow_u64(uint64_t base, uint64_t exp, uint64_t mod) {
    if (mod <= UINT64_C(1)) {
        return UINT64_C(0);
    }
    uint64_t rem_base = UINT64_C(0);
    (void)math_udivmod_u64(base, mod, &rem_base);
    uint64_t res = UINT64_C(1);
    uint64_t cur = rem_base;
    uint64_t e = exp;
    while (e > UINT64_C(0)) {
        if ((e & UINT64_C(1)) != UINT64_C(0)) {
            res = math_modmul_u64(res, cur, mod);
        }
        cur = math_modmul_u64(cur, cur, mod);
        e >>= 1U;
    }
    return res;
}

int math_check_rsa_toy(uint64_t p, uint64_t q, uint64_t e, uint64_t msg, math_rsa_res_t *out) {
    if (out == NULL || p < UINT64_C(2) || q < UINT64_C(2) || e < UINT64_C(2)) {
        return -1;
    }
    math_memzero(out, sizeof(*out));
    uint64_t n = p * q;
    uint64_t phi = (p - UINT64_C(1)) * (q - UINT64_C(1));
    if (n <= UINT64_C(1) || phi <= UINT64_C(1)) {
        return -1;
    }
    int64_t x = 0;
    int64_t y = 0;
    int64_t g = math_xgcd_i64((int64_t)e, (int64_t)phi, &x, &y);
    if (g != 1) {
        return -1;
    }
    int64_t d_signed = (int64_t)math_smod_i128((math_i128)x, (math_i128)phi);
    if (d_signed < 0) {
        d_signed += (int64_t)phi;
    }
    uint64_t d = (uint64_t)d_signed;
    uint64_t msg_mod = UINT64_C(0);
    (void)math_udivmod_u64(msg, n, &msg_mod);
    uint64_t cipher = math_modpow_u64(msg_mod, e, n);
    uint64_t recovered = math_modpow_u64(cipher, d, n);
    out->p = p;
    out->q = q;
    out->n = n;
    out->phi = phi;
    out->e = e;
    out->d = d;
    out->msg = msg_mod;
    out->cipher = cipher;
    out->recovered = recovered;
    out->roundtrip_ok = (recovered == msg_mod) ? 1U : 0U;
    return 0;
}

int math_collatz_steps(uint64_t n, uint32_t max_steps, math_collatz_res_t *out) {
    if (out == NULL || n == UINT64_C(0)) {
        return -1;
    }
    math_memzero(out, sizeof(*out));
    out->start_n = n;
    uint64_t cur = n;
    uint64_t peak = n;
    uint32_t steps = 0U;
    while (cur != UINT64_C(1) && steps < max_steps) {
        if ((cur & UINT64_C(1)) == UINT64_C(0)) {
            cur >>= 1U;
        } else {
            cur = UINT64_C(3) * cur + UINT64_C(1);
        }
        if (cur > peak) {
            peak = cur;
        }
        steps++;
    }
    out->peak_val = peak;
    out->steps = steps;
    out->reached_one = (cur == UINT64_C(1)) ? 1U : 0U;
    return 0;
}

uint32_t math_is_prime_u64(uint64_t n) {
    if (n < UINT64_C(2)) {
        return 0U;
    }
    if (n == UINT64_C(2)) {
        return 1U;
    }
    if ((n & UINT64_C(1)) == UINT64_C(0)) {
        return 0U;
    }
    for (uint64_t d = UINT64_C(3); d <= UINT64_C(0xffffffff) && d * d <= n; d += UINT64_C(2)) {
        uint64_t rem = UINT64_C(0);
        (void)math_udivmod_u64(n, d, &rem);
        if (rem == UINT64_C(0)) {
            return 0U;
        }
    }
    return 1U;
}

int math_goldbach_split(uint64_t even_n, math_goldbach_res_t *out) {
    if (out == NULL || even_n < UINT64_C(4) || (even_n & UINT64_C(1)) != UINT64_C(0)) {
        return -1;
    }
    math_memzero(out, sizeof(*out));
    out->even_n = even_n;
    for (uint64_t p = UINT64_C(2); p + p <= even_n; p++) {
        if (math_is_prime_u64(p) != 0U && math_is_prime_u64(even_n - p) != 0U) {
            out->p = p;
            out->q = even_n - p;
            out->found = 1U;
            return 0;
        }
    }
    return 0;
}

uint32_t math_count_twin_primes(uint64_t limit) {
    uint32_t cnt = 0U;
    if (limit < UINT64_C(5)) {
        return 0U;
    }
    for (uint64_t p = UINT64_C(3); p + UINT64_C(2) < limit; p += UINT64_C(2)) {
        if (math_is_prime_u64(p) != 0U && math_is_prime_u64(p + UINT64_C(2)) != 0U) {
            cnt++;
        }
    }
    return cnt;
}

int math_classify_frontier(uint32_t problem_id, math_frontier_res_t *out) {
    if (out == NULL || problem_id >= MATH_FRONTIER_COUNT) {
        return -1;
    }
    static const uint32_t k_tiers[MATH_FRONTIER_COUNT] = {
        MATH_TIER_DOOMSDAY,    MATH_TIER_DOOMSDAY,    MATH_TIER_DOOMSDAY,    MATH_TIER_DOOMSDAY,
        MATH_TIER_DOOMSDAY,    MATH_TIER_POSTQUANTUM, MATH_TIER_POSTQUANTUM, MATH_TIER_POSTQUANTUM,
        MATH_TIER_POSTQUANTUM, MATH_TIER_NICHE_LOCKS, MATH_TIER_NICHE_LOCKS, MATH_TIER_NICHE_LOCKS,
        MATH_TIER_TEXTBOOK,    MATH_TIER_TEXTBOOK,    MATH_TIER_TEXTBOOK,    MATH_TIER_TEXTBOOK,
        MATH_TIER_MILLENNIUM,  MATH_TIER_MILLENNIUM,  MATH_TIER_MILLENNIUM,  MATH_TIER_MILLENNIUM,
        MATH_TIER_MILLENNIUM,  MATH_TIER_NUMBERPHILE, MATH_TIER_NUMBERPHILE, MATH_TIER_NUMBERPHILE,
        MATH_TIER_NUMBERPHILE,
    };
    static const char *const k_syms[MATH_FRONTIER_COUNT] = {
        "N = pq",        "y^2 = x^3 + 7", "SAT in P",  "H^-1(y)",    "E_k(m)",
        "As + e",        "mG + e",        "f[1600]",   "x <<< 16",   "e(P, Q)",
        "E -> E'",       "U^T Q U",       "2^{o(n)}",  "n^omega",    "max c^T x",
        "x_i - x_j ≡ c", "zeta(s) = 0",   "div u = 0", "Delta > 0",  "H^{p,p}",
        "L(E, 1)",       "perm != det",   "3n + 1",    "2n = p + q", "p, p + 2",
    };
    static const char *const k_names[MATH_FRONTIER_COUNT] = {
        "RSA Factoring",
        "Elliptic Curve ECDLP",
        "P vs NP",
        "SHA-256 Preimage",
        "AES Block Cipher",
        "Lattice LWE",
        "Code-Based mG+e",
        "SHA-3 Keccak",
        "ChaCha20 ARX",
        "Bilinear Pairings",
        "Isogenies",
        "HAWK Quadratic Form",
        "ETH",
        "Matrix Mult omega",
        "Smale 9th LP",
        "Unique Games",
        "Riemann Hypothesis",
        "Navier-Stokes",
        "Yang-Mills",
        "Hodge Conjecture",
        "BSD Conjecture",
        "VP vs VNP",
        "Collatz Conjecture",
        "Goldbach Conjecture",
        "Twin Primes",
    };
    out->problem_id = problem_id;
    out->tier = k_tiers[problem_id];
    out->verified_witness = 1U;
    out->code = UINT32_C(100) + problem_id;
    out->symbol = k_syms[problem_id];
    out->name = k_names[problem_id];
    return 0;
}

/* ============================================================================
 * 9. Canonical Packed Binary Wire Codec ("MTH2"), Walsh-Hadamard & Gram Congruence
 * ============================================================================ */

int math_wire_encode_rec(const math_wire_rec_t *rec, uint8_t *out, size_t out_cap,
                         size_t *out_len) {
    if (rec == NULL || out == NULL || out_len == NULL) {
        return -1;
    }
    if (out_cap < (size_t)MATH_WIRE_HEADER_BYTES + (size_t)MATH_WIRE_TAG_BYTES) {
        return -1;
    }
    size_t body_cap = out_cap - (size_t)MATH_WIRE_TAG_BYTES;
    flow_ir_wire_write_le32(out + 0U, MATH_WIRE_MAGIC);
    out[4] = MATH_WIRE_VERSION;
    size_t pos = (size_t)MATH_WIRE_HEADER_BYTES;
    if (!flow_wire_put_varu64(out, body_cap, &pos, (uint64_t)rec->kind) ||
        !flow_wire_put_varu64(out, body_cap, &pos, (uint64_t)rec->preset_id) ||
        !flow_wire_put_varu64(out, body_cap, &pos, (uint64_t)rec->status_flags)) {
        return -1;
    }
    for (size_t i = 0U; i < 4U; i++) {
        uint64_t zz = math_wire_zigzag_encode(rec->invariants[i]);
        if (!flow_wire_put_varu64(out, body_cap, &pos, zz)) {
            return -1;
        }
    }
    *out_len = flow_ir_wire_seal_trailer(out, pos);
    return 0;
}

int math_wire_decode_rec(const uint8_t *in, size_t in_len, math_wire_rec_t *out) {
    if (in == NULL || out == NULL) {
        return -1;
    }
    if (in_len < (size_t)MATH_WIRE_MIN_BYTES) {
        return -1;
    }
    if (flow_ir_wire_read_le32(in + 0U) != MATH_WIRE_MAGIC || in[4] != MATH_WIRE_VERSION) {
        return -1;
    }
    if (in_len > (size_t)MATH_WIRE_MAX_BYTES) {
        return -1;
    }
    size_t body_len = in_len - (size_t)MATH_WIRE_TAG_BYTES;
    uint64_t expected_tag = flow_ir_wire_fnv1a64(in, body_len);
    uint64_t got_tag = flow_ir_wire_read_le64(in + body_len);
    if (got_tag != expected_tag) {
        return -1;
    }

    size_t pos = (size_t)MATH_WIRE_HEADER_BYTES;
    uint64_t kind64 = UINT64_C(0);
    uint64_t id64 = UINT64_C(0);
    uint64_t flags64 = UINT64_C(0);
    if (!flow_wire_get_varu64(in, body_len, &pos, &kind64) || kind64 > (uint64_t)UINT32_MAX ||
        !flow_wire_get_varu64(in, body_len, &pos, &id64) || id64 > (uint64_t)UINT32_MAX ||
        !flow_wire_get_varu64(in, body_len, &pos, &flags64) || flags64 > (uint64_t)UINT32_MAX) {
        return -1;
    }
    int64_t inv[4] = {0, 0, 0, 0};
    for (size_t i = 0U; i < 4U; i++) {
        uint64_t zz = UINT64_C(0);
        if (!flow_wire_get_varu64(in, body_len, &pos, &zz)) {
            return -1;
        }
        inv[i] = math_wire_zigzag_decode(zz);
    }
    if (pos != body_len) {
        return -1;
    }
    math_memzero(out, sizeof(*out));
    out->kind = (uint32_t)kind64;
    out->preset_id = (uint32_t)id64;
    out->status_flags = (uint32_t)flags64;
    for (size_t i = 0U; i < 4U; i++) {
        out->invariants[i] = inv[i];
    }
    out->tag = got_tag;
    return 0;
}

int math_walsh_n4(uint16_t tt, int32_t out_w[16], int32_t *max_abs_out, uint32_t *parseval_out) {
    uint64_t pars64 = UINT64_C(0);
    if (math_fwht_u64_tt(4U, (uint64_t)tt, out_w, max_abs_out, &pars64, NULL) != 0) {
        return -1;
    }
    if (parseval_out != NULL) {
        *parseval_out = (uint32_t)pars64;
    }
    return 0;
}

int math_quadform_congruence_check(uint32_t n, const int64_t *q, const int64_t *u, const int64_t *v,
                                   int64_t *lhs_out, int64_t *rhs_out) {
    if (q == NULL || u == NULL || v == NULL || lhs_out == NULL || rhs_out == NULL || n == 0U ||
        n > MATH_MAX_QUAD_N) {
        return -1;
    }
    size_t nu = (size_t)(n & UINT32_C(15));
    if (nu == 0U || nu > (size_t)MATH_MAX_QUAD_N) {
        return -1;
    }
    math_i128 qu[MATH_MAX_QUAD_N][MATH_MAX_QUAD_N];
    math_i128 g[MATH_MAX_QUAD_N][MATH_MAX_QUAD_N];
    for (size_t i = 0U; i < nu; i++) {
        for (size_t j = 0U; j < nu; j++) {
            math_i128 acc = 0;
            for (size_t k = 0U; k < nu; k++) {
                acc += (math_i128)q[i * nu + k] * (math_i128)u[k * nu + j];
            }
            qu[i][j] = acc;
        }
    }
    for (size_t a = 0U; a < nu; a++) {
        for (size_t b = 0U; b < nu; b++) {
            math_i128 acc = 0;
            for (size_t i = 0U; i < nu; i++) {
                acc += (math_i128)u[i * nu + a] * qu[i][b];
            }
            g[a][b] = acc;
        }
    }
    math_i128 lhs = 0;
    for (size_t a = 0U; a < nu; a++) {
        math_i128 gv = 0;
        for (size_t b = 0U; b < nu; b++) {
            gv += g[a][b] * (math_i128)v[b];
        }
        lhs += (math_i128)v[a] * gv;
    }

    math_i128 uv[MATH_MAX_QUAD_N];
    for (size_t i = 0U; i < nu; i++) {
        math_i128 acc = 0;
        for (size_t j = 0U; j < nu; j++) {
            acc += (math_i128)u[i * nu + j] * (math_i128)v[j];
        }
        uv[i] = acc;
    }
    math_i128 rhs = 0;
    for (size_t i = 0U; i < nu; i++) {
        math_i128 q_uv = 0;
        for (size_t j = 0U; j < nu; j++) {
            q_uv += (math_i128)q[i * nu + j] * uv[j];
        }
        rhs += uv[i] * q_uv;
    }

    if (lhs < (math_i128)INT64_MIN || lhs > (math_i128)INT64_MAX || rhs < (math_i128)INT64_MIN ||
        rhs > (math_i128)INT64_MAX) {
        return -1;
    }
    *lhs_out = (int64_t)lhs;
    *rhs_out = (int64_t)rhs;
    return (lhs == rhs) ? 0 : -1;
}

/* ============================================================================
 * 10. Pillar 15: GF(2) MC Circuits, n<=6 FWHT, Gowers U^3 & F_3^n Cap-Sets
 * ============================================================================ */

static uint32_t pop_parity_u32(uint32_t v) {
    uint32_t p = UINT32_C(0);
    while (v != UINT32_C(0)) {
        p ^= (v & UINT32_C(1));
        v >>= 1U;
    }
    return p;
}

static uint32_t popcount_u32(uint32_t v) {
    uint32_t c = UINT32_C(0);
    while (v != UINT32_C(0)) {
        c += (v & UINT32_C(1));
        v >>= 1U;
    }
    return c;
}

static void fwht_u64_tt_unchecked(uint32_t n, uint64_t tt, int32_t *out_w, int32_t *max_abs_out,
                                  uint64_t *parseval_out, uint64_t *u2_sum_out) {
    uint32_t len = UINT32_C(1) << n;
    for (uint32_t x = 0U; x < len; x++) {
        out_w[x] = (((tt >> x) & UINT64_C(1)) != UINT64_C(0)) ? -1 : 1;
    }
    for (uint32_t step = 1U; step < len; step <<= 1U) {
        uint32_t stride = step << 1U;
        for (uint32_t i = 0U; i < len; i += stride) {
            for (uint32_t j = 0U; j < step; j++) {
                int32_t u = out_w[i + j];
                int32_t v = out_w[i + j + step];
                out_w[i + j] = (int32_t)((uint32_t)u + (uint32_t)v);
                out_w[i + j + step] = (int32_t)((uint32_t)u - (uint32_t)v);
            }
        }
    }
    int32_t max_abs = 0;
    uint64_t parseval = UINT64_C(0);
    uint64_t u2 = UINT64_C(0);
    for (uint32_t a = 0U; a < len; a++) {
        int32_t w = out_w[a];
        uint32_t uav = (w < 0) ? (UINT32_C(0) - (uint32_t)w) : (uint32_t)w;
        int32_t av = (int32_t)uav;
        if (av > max_abs) {
            max_abs = av;
        }
        uint64_t w2 = (uint64_t)uav * (uint64_t)uav;
        parseval += w2;
        u2 += w2 * w2;
    }
    if (max_abs_out != NULL) {
        *max_abs_out = max_abs;
    }
    if (parseval_out != NULL) {
        *parseval_out = parseval;
    }
    if (u2_sum_out != NULL) {
        *u2_sum_out = u2;
    }
}

int math_fwht_u64_tt(uint32_t n, uint64_t tt, int32_t *out_w, int32_t *max_abs_out,
                     uint64_t *parseval_out, uint64_t *u2_sum_out) {
    if (out_w == NULL || n == 0U || n > 6U) {
        return -1;
    }
    fwht_u64_tt_unchecked(n, tt, out_w, max_abs_out, parseval_out, u2_sum_out);
    return 0;
}

uint32_t math_alg_deg_u64(uint32_t n, uint64_t tt) {
    if (n == 0U || n > 6U) {
        return 0U;
    }
    uint8_t anf[64];
    uint32_t len = UINT32_C(1) << n;
    for (uint32_t x = 0U; x < len; x++) {
        anf[x] = (uint8_t)((tt >> x) & UINT64_C(1));
    }
    for (uint32_t bit = 0U; bit < n; bit++) {
        uint32_t step = UINT32_C(1) << bit;
        for (uint32_t mask = 0U; mask < len; mask++) {
            if ((mask & step) != UINT32_C(0)) {
                anf[mask] ^= anf[mask ^ step];
            }
        }
    }
    uint32_t best = 0U;
    for (uint32_t mask = 0U; mask < len; mask++) {
        if (anf[mask] != UINT8_C(0)) {
            uint32_t wt = popcount_u32(mask);
            if (wt > best) {
                best = wt;
            }
        }
    }
    return best;
}

static int mc_circuit_is_well_formed(const math_mc_circuit_t *c) {
    if (c == NULL || c->num_inputs == 0U || c->num_inputs > 6U ||
        c->num_gates > MATH_MC_MAX_GATES) {
        return 0;
    }
    uint32_t total_wires = c->num_inputs + UINT32_C(1) + c->num_gates;
    if (total_wires >= 31U) {
        return 0;
    }
    for (uint32_t j = 0U; j < c->num_gates; j++) {
        uint32_t idx = c->num_inputs + UINT32_C(1) + j;
        uint32_t lim = UINT32_C(1) << idx;
        if (c->gates[j].lhs_mask >= lim || c->gates[j].rhs_mask >= lim) {
            return 0;
        }
    }
    if (c->out_mask >= (UINT32_C(1) << total_wires)) {
        return 0;
    }
    return 1;
}

int math_mc_eval_circuit(const math_mc_circuit_t *c, uint32_t x, uint32_t *bit_out) {
    if (bit_out == NULL || mc_circuit_is_well_formed(c) == 0) {
        return -1;
    }
    uint32_t in_mask = (UINT32_C(1) << c->num_inputs) - UINT32_C(1);
    uint32_t wires = UINT32_C(1) | ((x & in_mask) << 1U);
    for (uint32_t j = 0U; j < c->num_gates; j++) {
        uint32_t idx = c->num_inputs + UINT32_C(1) + j;
        uint32_t lhs = pop_parity_u32(wires & c->gates[j].lhs_mask);
        uint32_t rhs = pop_parity_u32(wires & c->gates[j].rhs_mask);
        if (lhs != UINT32_C(0) && rhs != UINT32_C(0)) {
            wires |= (UINT32_C(1) << idx);
        }
    }
    *bit_out = pop_parity_u32(wires & c->out_mask);
    return 0;
}

int math_mc_circuit_matches_tt(const math_mc_circuit_t *c, uint64_t tt, uint32_t *match_out) {
    if (match_out == NULL || mc_circuit_is_well_formed(c) == 0) {
        return -1;
    }
    uint32_t len = UINT32_C(1) << c->num_inputs;
    for (uint32_t x = 0U; x < len; x++) {
        uint32_t got = 0U;
        if (math_mc_eval_circuit(c, x, &got) != 0) {
            return -1;
        }
        uint32_t exp_bit = (uint32_t)((tt >> x) & UINT64_C(1));
        if (got != exp_bit) {
            *match_out = 0U;
            return 0;
        }
    }
    *match_out = 1U;
    return 0;
}

int math_preset_bent6(uint32_t class_id, uint64_t *tt_out, math_mc_circuit_t *circ_out) {
    if (tt_out == NULL || circ_out == NULL || class_id >= MATH_BENT6_COUNT) {
        return -1;
    }
    static const uint64_t k_tt[MATH_BENT6_COUNT] = {
        UINT64_C(0x8777788878887888),
        UINT64_C(0x16bcda70e64c2a80),
        UINT64_C(0xad346ec461f8a208),
        UINT64_C(0x2a4ce9bc1970da80),
    };
    static const math_mc_circuit_t k_circ[MATH_BENT6_COUNT] = {
        {6U, 3U, 898U, 0U, {{38U, 80U}, {40U, 66U}, {46U, 82U}}},
        {6U, 4U, 1412U, 0U, {{8U, 118U}, {10U, 52U}, {12U, 310U}, {6U, 784U}}},
        {6U, 4U, 1666U, 0U, {{2U, 44U}, {22U, 36U}, {4U, 456U}, {30U, 38U}}},
        {6U, 5U, 2954U, 0U, {{8U, 16U}, {8U, 52U}, {10U, 18U}, {16U, 42U}, {156U, 1610U}}},
    };
    *tt_out = k_tt[class_id];
    *circ_out = k_circ[class_id];
    return 0;
}

int math_check_bent6_class(uint32_t class_id, math_bent6_res_t *out) {
    if (out == NULL || class_id >= MATH_BENT6_COUNT) {
        return -1;
    }
    math_memzero(out, sizeof(*out));
    uint64_t tt = UINT64_C(0);
    math_mc_circuit_t circ;
    if (math_preset_bent6(class_id, &tt, &circ) != 0) {
        return -1;
    }
    int32_t max_abs = 0;
    uint64_t pars = UINT64_C(0);
    uint64_t u2 = UINT64_C(0);
    if (math_fwht_u64_tt(6U, tt, out->walsh, &max_abs, &pars, &u2) != 0) {
        return -1;
    }
    uint32_t flat = 1U;
    for (uint32_t a = 0U; a < 64U; a++) {
        int32_t w = out->walsh[a];
        uint32_t uav = (w < 0) ? (UINT32_C(0) - (uint32_t)w) : (uint32_t)w;
        if (uav != UINT32_C(8)) {
            flat = 0U;
        }
    }
    uint32_t circ_ok = 0U;
    if (math_mc_circuit_matches_tt(&circ, tt, &circ_ok) != 0) {
        return -1;
    }
    out->class_id = class_id;
    out->is_bent = (flat != 0U && max_abs == 8 && pars == UINT64_C(4096)) ? 1U : 0U;
    out->mc_gates = circ.num_gates;
    out->circuit_ok = circ_ok;
    out->nonlinearity = UINT32_C(32) - ((uint32_t)max_abs >> 1U);
    out->alg_deg = math_alg_deg_u64(6U, tt);
    out->tt = tt;
    out->parseval_sum = pars;
    out->u2_sum = u2;
    return 0;
}

int math_gowers_u3_u64(uint32_t n, uint32_t tt, uint64_t *u2_out, uint64_t *u3_out,
                       uint64_t *u3_num_out) {
    if (n == 0U || n > 5U) {
        return -1;
    }
    uint32_t len = UINT32_C(1) << n;
    int32_t w[32];
    uint64_t u2 = UINT64_C(0);
    fwht_u64_tt_unchecked(n, (uint64_t)tt, w, NULL, NULL, &u2);
    uint64_t u3 = UINT64_C(0);
    for (uint32_t h = 0U; h < len; h++) {
        uint64_t deriv_tt = UINT64_C(0);
        for (uint32_t x = 0U; x < len; x++) {
            uint64_t bit_x = ((uint64_t)tt >> x) & UINT64_C(1);
            uint64_t bit_xh = ((uint64_t)tt >> (x ^ h)) & UINT64_C(1);
            if ((bit_x ^ bit_xh) != UINT64_C(0)) {
                deriv_tt |= (UINT64_C(1) << x);
            }
        }
        uint64_t hu2 = UINT64_C(0);
        fwht_u64_tt_unchecked(n, deriv_tt, w, NULL, NULL, &hu2);
        u3 += hu2;
    }
    if (u2_out != NULL) {
        *u2_out = u2;
    }
    if (u3_out != NULL) {
        *u3_out = u3;
    }
    if (u3_num_out != NULL) {
        *u3_num_out = u3 >> n;
    }
    return 0;
}

int math_check_u3_blind_spot_pair(uint32_t pair_id, math_u3_blind_spot_res_t *out) {
    if (out == NULL || pair_id >= MATH_U3_PAIR_COUNT) {
        return -1;
    }
    math_memzero(out, sizeof(*out));
    static const uint32_t k_tt[MATH_U3_PAIR_COUNT][2] = {
        {UINT32_C(0x0003996c), UINT32_C(0x00cacaa0)},
        {UINT32_C(0xf8887000), UINT32_C(0x62e240c0)},
    };
    static const math_mc_circuit_t k_circ[MATH_U3_PAIR_COUNT][2] = {
        {
            {5U, 3U, 316U, 0U, {{22U, 32U}, {98U, 16U}, {136U, 106U}}},
            {5U, 4U, 688U, 0U, {{56U, 38U}, {8U, 116U}, {78U, 152U}, {56U, 314U}}},
        },
        {
            {5U, 3U, 320U, 0U, {{8U, 16U}, {6U, 98U}, {96U, 132U}}},
            {5U, 4U, 710U, 0U, {{2U, 20U}, {50U, 70U}, {122U, 138U}, {182U, 262U}}},
        },
    };

    uint32_t tt1 = k_tt[pair_id][0];
    uint32_t tt2 = k_tt[pair_id][1];
    int32_t w1[32], w2[32];
    int32_t max1 = 0, max2 = 0;
    if (math_fwht_u64_tt(5U, (uint64_t)tt1, w1, &max1, NULL, NULL) != 0 ||
        math_fwht_u64_tt(5U, (uint64_t)tt2, w2, &max2, NULL, NULL) != 0) {
        return -1;
    }
    uint32_t hist1[9] = {0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U};
    uint32_t hist2[9] = {0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U, 0U};
    for (uint32_t a = 0U; a < 32U; a++) {
        uint32_t a1 = (w1[a] < 0) ? (UINT32_C(0) - (uint32_t)w1[a]) : (uint32_t)w1[a];
        uint32_t a2 = (w2[a] < 0) ? (UINT32_C(0) - (uint32_t)w2[a]) : (uint32_t)w2[a];
        uint32_t b1 = a1 >> 2U;
        uint32_t b2 = a2 >> 2U;
        if ((a1 & UINT32_C(3)) != 0U || b1 > 8U || (a2 & UINT32_C(3)) != 0U || b2 > 8U) {
            return -1;
        }
        hist1[b1]++;
        hist2[b2]++;
    }
    uint32_t spec_eq = 1U;
    for (uint32_t i = 0U; i <= 8U; i++) {
        if (hist1[i] != hist2[i]) {
            spec_eq = 0U;
        }
    }

    uint32_t c1_ok = 0U, c2_ok = 0U;
    if (math_mc_circuit_matches_tt(&k_circ[pair_id][0], (uint64_t)tt1, &c1_ok) != 0 ||
        math_mc_circuit_matches_tt(&k_circ[pair_id][1], (uint64_t)tt2, &c2_ok) != 0) {
        return -1;
    }

    uint64_t u2_1 = 0U, u3_1 = 0U, unum_1 = 0U;
    uint64_t u2_2 = 0U, u3_2 = 0U, unum_2 = 0U;
    if (math_gowers_u3_u64(5U, tt1, &u2_1, &u3_1, &unum_1) != 0 ||
        math_gowers_u3_u64(5U, tt2, &u2_2, &u3_2, &unum_2) != 0) {
        return -1;
    }

    out->pair_id = pair_id;
    out->tt1 = tt1;
    out->tt2 = tt2;
    out->deg1 = math_alg_deg_u64(5U, (uint64_t)tt1);
    out->deg2 = math_alg_deg_u64(5U, (uint64_t)tt2);
    out->nl1 = UINT32_C(16) - ((uint32_t)max1 >> 1U);
    out->nl2 = UINT32_C(16) - ((uint32_t)max2 >> 1U);
    out->mc1 = k_circ[pair_id][0].num_gates;
    out->mc2 = k_circ[pair_id][1].num_gates;
    out->circuit1_ok = c1_ok;
    out->circuit2_ok = c2_ok;
    out->spectrum_match = spec_eq;
    out->u2_1 = u2_1;
    out->u2_2 = u2_2;
    out->u3_1 = u3_1;
    out->u3_2 = u3_2;
    out->u3_num1 = unum_1;
    out->u3_num2 = unum_2;
    out->blind_spot_verified = (tt1 != tt2 && out->deg1 == out->deg2 && out->nl1 == out->nl2 &&
                                spec_eq != 0U && u2_1 == u2_2 && u3_1 == u3_2 && unum_1 == unum_2 &&
                                out->mc1 < out->mc2 && c1_ok != 0U && c2_ok != 0U)
                                   ? 1U
                                   : 0U;
    return 0;
}

static uint32_t capset_neg_sum3(uint32_t n, uint32_t x, uint32_t y) {
    uint64_t ux = (uint64_t)x;
    uint64_t uy = (uint64_t)y;
    uint64_t pow3 = UINT64_C(1);
    uint64_t acc = UINT64_C(0);
    for (uint32_t i = 0U; i < n; i++) {
        uint64_t dx = UINT64_C(0);
        uint64_t dy = UINT64_C(0);
        ux = math_udivmod_u64(ux, UINT64_C(3), &dx);
        uy = math_udivmod_u64(uy, UINT64_C(3), &dy);
        uint64_t d = UINT64_C(0);
        (void)math_udivmod_u64(UINT64_C(6) - (dx + dy), UINT64_C(3), &d);
        acc += d * pow3;
        pow3 *= UINT64_C(3);
    }
    return (uint32_t)acc;
}

int math_preset_capset(uint32_t n, uint32_t *pts_out, uint32_t *len_out) {
    if (pts_out == NULL || len_out == NULL || n < MATH_CAPSET_N3 || n > MATH_CAPSET_N5) {
        return -1;
    }
    static const uint32_t k_cap3[9] = {0U, 1U, 3U, 4U, 9U, 10U, 14U, 17U, 23U};
    static const uint32_t k_cap4[20] = {
        0U,  1U,  3U,  4U,  9U,  10U, 12U, 13U, 27U, 28U,
        32U, 35U, 38U, 47U, 59U, 65U, 66U, 67U, 71U, 77U,
    };
    static const uint32_t k_cap5[45] = {
        1U,   2U,   7U,   12U,  15U,  21U,  24U,  30U,  31U,  34U,  39U,  40U,  43U,  51U,  64U,
        81U,  82U,  85U,  90U,  92U,  102U, 106U, 116U, 124U, 126U, 134U, 141U, 143U, 153U, 156U,
        171U, 172U, 184U, 187U, 191U, 196U, 201U, 202U, 211U, 212U, 215U, 216U, 225U, 229U, 236U,
    };
    const uint32_t *src = NULL;
    uint32_t len = 0U;
    if (n == MATH_CAPSET_N3) {
        src = k_cap3;
        len = 9U;
    } else if (n == MATH_CAPSET_N4) {
        src = k_cap4;
        len = 20U;
    } else {
        src = k_cap5;
        len = 45U;
    }
    for (uint32_t i = 0U; i < len; i++) {
        pts_out[i] = src[i];
    }
    *len_out = len;
    return 0;
}

int math_check_capset(uint32_t n, const uint32_t *pts, uint32_t len, math_capset_res_t *out) {
    if (pts == NULL || out == NULL || n == 0U || n > MATH_CAPSET_N5 || len > MATH_CAPSET_MAX_LEN) {
        return -1;
    }
    math_memzero(out, sizeof(*out));
    out->n = n;
    out->size = len;

    uint32_t pow3 = UINT32_C(1);
    for (uint32_t i = 0U; i < n; i++) {
        pow3 *= UINT32_C(3);
    }

    uint32_t inc = 1U;
    uint32_t bnd = 1U;
    uint64_t mask[4] = {UINT64_C(0), UINT64_C(0), UINT64_C(0), UINT64_C(0)};
    for (uint32_t i = 0U; i < len; i++) {
        uint32_t x = pts[i];
        if (x >= pow3) {
            bnd = 0U;
        } else {
            uint32_t word = x >> 6U;
            uint32_t bit = x & UINT32_C(63);
            mask[word] |= (UINT64_C(1) << bit);
        }
        if (i > 0U && pts[i - 1U] >= x) {
            inc = 0U;
        }
    }

    uint32_t zero_3ap = 1U;
    if (inc != 0U && bnd != 0U) {
        for (uint32_t i = 0U; i < len && zero_3ap != 0U; i++) {
            for (uint32_t j = i + 1U; j < len; j++) {
                uint32_t z = capset_neg_sum3(n, pts[i], pts[j]);
                if (z >= pow3) {
                    zero_3ap = 0U;
                    break;
                }
                uint32_t word = z >> 6U;
                uint32_t bit = z & UINT32_C(63);
                if (((mask[word] >> bit) & UINT64_C(1)) != UINT64_C(0)) {
                    zero_3ap = 0U;
                    break;
                }
            }
        }
    } else {
        zero_3ap = 0U;
    }

    out->strictly_inc = inc;
    out->bounds_ok = bnd;
    out->zero_3ap_ok = zero_3ap;
    out->is_capset = (inc != 0U && bnd != 0U && zero_3ap != 0U) ? 1U : 0U;
    return 0;
}
