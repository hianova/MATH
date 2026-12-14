/* SPDX-License-Identifier: MIT */
#ifndef MATH_CEGAR_RING0_H
#define MATH_CEGAR_RING0_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct {
    uint32_t viol_blocked;
    uint32_t train_kept;
    uint32_t adv_kept;
    uint32_t feature_idx;
    uint32_t threshold_idx;
} math_cegar_candidate_t;

uint32_t math_cegar_popcount_u64(uint64_t x);

void math_cegar_score_mask(const uint64_t *pred_words,
                           const uint64_t *viol_words,
                           const uint64_t *train_words,
                           const uint64_t *adv_words,
                           uint32_t num_words,
                           uint32_t *out_viol_blocked,
                           uint32_t *out_train_kept,
                           uint32_t *out_adv_kept);

bool math_cegar_better_ratio(uint32_t num_a,
                             uint32_t den_a,
                             uint32_t num_b,
                             uint32_t den_b);

bool math_cegar_select_best_stump(const uint64_t *cand_masks,
                                  uint32_t num_cands,
                                  uint32_t num_words,
                                  const uint64_t *viol_words,
                                  const uint64_t *train_words,
                                  const uint64_t *adv_words,
                                  uint32_t min_train_kept,
                                  math_cegar_candidate_t *out_best);

bool math_searu_accept_i64(int64_t cur_num,
                           uint64_t cur_den,
                           int64_t cand_num,
                           uint64_t cand_den);

#ifdef __cplusplus
}
#endif

#endif /* MATH_CEGAR_RING0_H */
