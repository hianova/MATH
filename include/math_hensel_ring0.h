/* SPDX-License-Identifier: MIT */
#ifndef MATH_HENSEL_RING0_H
#define MATH_HENSEL_RING0_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * MATH HENSEL RING-0 — 2-Adic Hensel Inverse & Affine-16 XOR-Mask Synthesizer
 * ============================================================================
 * Freestanding Pure-GPR C17 kernel (0 libc, 0 heap, 0 FPU/SIMD, 0 div, 0 blr).
 * ============================================================================ */

#define MATH_HENSEL_SYNTH_MAX_FRONTIER 32U

uint16_t math_hensel_inv16(uint16_t x);

bool math_probe_affine16_words(const uint16_t *w, size_t n_words, uint16_t *out_a, uint16_t *out_c);

bool math_verify_affine16_words(const uint16_t *w, size_t n_words, uint16_t a, uint16_t c);

bool math_synthesize_xor_mask_2adic(const uint16_t *w, size_t start_w, size_t end_w,
                                    uint16_t prev_clean_word, uint16_t a, uint16_t c,
                                    uint16_t *out_mask);

#ifdef __cplusplus
}
#endif

#endif /* MATH_HENSEL_RING0_H */
