/* SPDX-License-Identifier: MIT */
#include "math_cegar_ring0.h"

#ifdef __GNUC__
__extension__ typedef unsigned __int128 math_cegar_u128_t;
#else
#error "Compiler support for unsigned __int128 is required for math_cegar_ring0"
#endif

uint32_t math_cegar_popcount_u64(uint64_t x) {
    x = x - ((x >> 1U) & UINT64_C(0x5555555555555555));
    x = (x & UINT64_C(0x3333333333333333)) +
        ((x >> 2U) & UINT64_C(0x3333333333333333));
    x = (x + (x >> 4U)) & UINT64_C(0x0F0F0F0F0F0F0F0F);
    return (uint32_t)((x * UINT64_C(0x0101010101010101)) >> 56U);
}

void math_cegar_score_mask(const uint64_t *pred_words,
                           const uint64_t *viol_words,
                           const uint64_t *train_words,
                           const uint64_t *adv_words,
                           uint32_t num_words,
                           uint32_t *out_viol_blocked,
                           uint32_t *out_train_kept,
                           uint32_t *out_adv_kept) {
    uint32_t vb = 0U;
    uint32_t tk = 0U;
    uint32_t ak = 0U;

    if (out_viol_blocked != NULL) {
        *out_viol_blocked = 0U;
    }
    if (out_train_kept != NULL) {
        *out_train_kept = 0U;
    }
    if (out_adv_kept != NULL) {
        *out_adv_kept = 0U;
    }
    if (pred_words == NULL || num_words == 0U) {
        return;
    }

    for (uint32_t i = 0U; i < num_words; ++i) {
        uint64_t p = pred_words[i];
        if (viol_words != NULL) {
            vb += math_cegar_popcount_u64((~p) & viol_words[i]);
        }
        if (train_words != NULL) {
            tk += math_cegar_popcount_u64(p & train_words[i]);
        }
        if (adv_words != NULL) {
            ak += math_cegar_popcount_u64(p & adv_words[i]);
        }
    }

    if (out_viol_blocked != NULL) {
        *out_viol_blocked = vb;
    }
    if (out_train_kept != NULL) {
        *out_train_kept = tk;
    }
    if (out_adv_kept != NULL) {
        *out_adv_kept = ak;
    }
}

bool math_cegar_better_ratio(uint32_t num_a,
                             uint32_t den_a,
                             uint32_t num_b,
                             uint32_t den_b) {
    if (den_a == 0U) {
        return false;
    }
    if (den_b == 0U) {
        return num_a > 0U;
    }
    return ((uint64_t)num_a * (uint64_t)den_b) >
           ((uint64_t)num_b * (uint64_t)den_a);
}

static bool cegar_cand_better(uint32_t vb,
                              uint32_t tk,
                              uint32_t ak,
                              const math_cegar_candidate_t *best) {
    if (vb != best->viol_blocked) {
        return vb > best->viol_blocked;
    }
    if (tk != best->train_kept) {
        return tk > best->train_kept;
    }
    return ak < best->adv_kept;
}

bool math_cegar_select_best_stump(const uint64_t *cand_masks,
                                  uint32_t num_cands,
                                  uint32_t num_words,
                                  const uint64_t *viol_words,
                                  const uint64_t *train_words,
                                  const uint64_t *adv_words,
                                  uint32_t min_train_kept,
                                  math_cegar_candidate_t *out_best) {
    if (cand_masks == NULL || out_best == NULL || num_cands == 0U ||
        num_words == 0U) {
        return false;
    }

    bool found = false;
    math_cegar_candidate_t best = {0U, 0U, 0U, 0U, 0U};

    for (uint32_t c = 0U; c < num_cands; ++c) {
        size_t offset = (size_t)c * (size_t)num_words;
        uint32_t vb = 0U;
        uint32_t tk = 0U;
        uint32_t ak = 0U;

        math_cegar_score_mask(&cand_masks[offset], viol_words, train_words,
                              adv_words, num_words, &vb, &tk, &ak);
        if (tk < min_train_kept) {
            continue;
        }
        if (!found || cegar_cand_better(vb, tk, ak, &best)) {
            best.viol_blocked = vb;
            best.train_kept = tk;
            best.adv_kept = ak;
            best.feature_idx = c;
            best.threshold_idx = c;
            found = true;
        }
    }

    if (found) {
        *out_best = best;
    }
    return found;
}

static uint64_t abs_i64_to_u64(int64_t v) {
    if (v >= 0) {
        return (uint64_t)v;
    }
    return UINT64_C(0) - (uint64_t)v;
}

bool math_searu_accept_i64(int64_t cur_num,
                           uint64_t cur_den,
                           int64_t cand_num,
                           uint64_t cand_den) {
    if (cur_den == UINT64_C(0) || cand_den == UINT64_C(0)) {
        return false;
    }
    if (cand_num >= 0 && cur_num < 0) {
        return true;
    }
    if (cand_num < 0 && cur_num >= 0) {
        return false;
    }

    math_cegar_u128_t lhs =
        (math_cegar_u128_t)abs_i64_to_u64(cand_num) * (math_cegar_u128_t)cur_den;
    math_cegar_u128_t rhs =
        (math_cegar_u128_t)abs_i64_to_u64(cur_num) * (math_cegar_u128_t)cand_den;

    if (cand_num >= 0) {
        return lhs > rhs;
    }
    return rhs > lhs;
}
