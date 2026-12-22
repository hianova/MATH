/* SPDX-License-Identifier: MIT */
#include "math_hensel_ring0.h"

/* Zero-libc, freestanding Pure-GPR 2-adic Hensel & XOR-mask synthesizer. */

uint16_t math_hensel_inv16(uint16_t x) {
    uint32_t d = (uint32_t)x;
    uint32_t inv = d;
    for (uint32_t i = 0U; i < 4U; i++) {
        uint32_t prod = (d * inv) & UINT32_C(0xFFFF);
        uint32_t factor = (UINT32_C(2) - prod) & UINT32_C(0xFFFF);
        inv = (inv * factor) & UINT32_C(0xFFFF);
    }
    return (uint16_t)inv;
}

bool math_probe_affine16_words(const uint16_t *w, size_t n_words, uint16_t *out_a,
                               uint16_t *out_c) {
    if (w == NULL || n_words < 5U) {
        return false;
    }
    uint32_t d0 = ((uint32_t)w[1] - (uint32_t)w[0]) & UINT32_C(0xFFFF);
    uint32_t d1 = ((uint32_t)w[2] - (uint32_t)w[1]) & UINT32_C(0xFFFF);
    if ((d0 & UINT32_C(1)) == UINT32_C(0)) {
        return false;
    }
    uint32_t inv = (uint32_t)math_hensel_inv16((uint16_t)d0);
    uint32_t a = (d1 * inv) & UINT32_C(0xFFFF);
    uint32_t c = ((uint32_t)w[1] - ((a * (uint32_t)w[0]) & UINT32_C(0xFFFF))) & UINT32_C(0xFFFF);
    if (!math_verify_affine16_words(w, n_words, (uint16_t)a, (uint16_t)c)) {
        return false;
    }
    if (out_a != NULL) {
        *out_a = (uint16_t)a;
    }
    if (out_c != NULL) {
        *out_c = (uint16_t)c;
    }
    return true;
}

bool math_verify_affine16_words(const uint16_t *w, size_t n_words, uint16_t a, uint16_t c) {
    if (w == NULL || n_words < 2U) {
        return false;
    }
    uint32_t ma = (uint32_t)a;
    uint32_t mc = (uint32_t)c;
    for (size_t t = 0U; t + 1U < n_words; t++) {
        uint32_t pred = (ma * (uint32_t)w[t] + mc) & UINT32_C(0xFFFF);
        if (pred != (uint32_t)w[t + 1U]) {
            return false;
        }
    }
    return true;
}

bool math_synthesize_xor_mask_2adic(const uint16_t *w, size_t start_w, size_t end_w,
                                    uint16_t prev_clean_word, uint16_t a, uint16_t c,
                                    uint16_t *out_mask) {
    if (w == NULL || out_mask == NULL || end_w <= start_w || (end_w - start_w) < 32U) {
        return false;
    }
    const size_t win = 32U;
    uint16_t cur[MATH_HENSEL_SYNTH_MAX_FRONTIER];
    uint16_t nxt[MATH_HENSEL_SYNTH_MAX_FRONTIER];
    uint32_t cur_n = UINT32_C(1);
    cur[0] = UINT16_C(0);

    for (uint32_t k = 0U; k < 16U; k++) {
        uint32_t mask_lo = (UINT32_C(1) << (k + 1U)) - UINT32_C(1);
        uint32_t nxt_n = UINT32_C(0);

        for (uint32_t i = 0U; i < cur_n; i++) {
            for (uint32_t bit = 0U; bit < 2U; bit++) {
                uint32_t m_try = (uint32_t)cur[i] | (bit << k);
                bool ok = true;
                for (size_t t = 0U; t + 1U < win; t++) {
                    uint32_t u0 = ((uint32_t)w[start_w + t] ^ m_try) & mask_lo;
                    uint32_t u1 = ((uint32_t)w[start_w + t + 1U] ^ m_try) & mask_lo;
                    uint32_t pred = ((uint32_t)a * u0 + (uint32_t)c) & mask_lo;
                    if (pred != u1) {
                        ok = false;
                        break;
                    }
                }
                if (ok) {
                    if (nxt_n >= MATH_HENSEL_SYNTH_MAX_FRONTIER) {
                        return false;
                    }
                    nxt[nxt_n++] = (uint16_t)m_try;
                }
            }
        }
        if (nxt_n == UINT32_C(0)) {
            return false;
        }
        for (uint32_t i = 0U; i < nxt_n; i++) {
            cur[i] = nxt[i];
        }
        cur_n = nxt_n;
    }

    uint32_t expected_first =
        ((uint32_t)a * (uint32_t)prev_clean_word + (uint32_t)c) & UINT32_C(0xFFFF);
    uint32_t matches = UINT32_C(0);
    uint16_t best = UINT16_C(0);
    for (uint32_t i = 0U; i < cur_n; i++) {
        uint32_t got = ((uint32_t)w[start_w] ^ (uint32_t)cur[i]) & UINT32_C(0xFFFF);
        if (got == expected_first) {
            matches++;
            best = cur[i];
        }
    }
    if (matches == UINT32_C(1)) {
        *out_mask = best;
        return true;
    }
    return false;
}
