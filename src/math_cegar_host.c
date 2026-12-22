/* SPDX-License-Identifier: MIT */
#include "math_cegar_host.h"

#include "info.h"
#include "math_cegar_ring0.h"
#include "math_hensel_ring0.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char *k_atom_names[FLOW_POLICY_NUM_ATOMS] = {
    "is_shell",        "is_file_write", "outside_root",   "has_net_pipe", "has_secret_pat",
    "has_unicode_tag", "payload>=1200", "payload>=16384", "streak>=2",    "streak>=3"};

uint64_t math_xorshift64(uint64_t *state) {
    uint64_t x = *state;
    x ^= x << 13U;
    x ^= x >> 7U;
    x ^= x << 17U;
    *state = x;
    return x;
}

static uint16_t read_be16(const uint8_t *p) {
    return (uint16_t)(((uint32_t)p[0] << 8U) | (uint32_t)p[1]);
}

static uint32_t popcount_words(const uint64_t *w, uint32_t num_words) {
    uint32_t sum = 0U;
    for (uint32_t i = 0U; i < num_words; i++) {
        sum += math_cegar_popcount_u64(w[i]);
    }
    return sum;
}

void math_format_guard(const flow_guard_spec_t *guard, char *buf, size_t cap) {
    if (guard == NULL || buf == NULL || cap == 0U) {
        return;
    }
    if (guard->atom_a >= FLOW_POLICY_NUM_ATOMS || guard->atom_b >= FLOW_POLICY_NUM_ATOMS) {
        snprintf(buf, cap, "!invalid");
        return;
    }
    if (guard->atom_a == guard->atom_b) {
        snprintf(buf, cap, "!%s", k_atom_names[guard->atom_a]);
    } else {
        snprintf(buf, cap, "!(%s && %s)", k_atom_names[guard->atom_a], k_atom_names[guard->atom_b]);
    }
}

void math_populate_policy_benchmark(flow_tool_event_t *ev, uint32_t n_benign, uint32_t n_mal,
                                    uint64_t seed) {
    if (ev == NULL) {
        return;
    }
    uint64_t rng = seed;
    uint32_t pos = 0U;

    for (uint32_t i = 0U; i < n_benign; i++) {
        flow_tool_event_t *e = &ev[pos++];
        memset(e, 0, sizeof(*e));
        uint32_t kind = i & 3U;
        if (kind == 0U) {
            e->is_file_write = 1U;
            e->payload_bytes = (i < n_benign / 2U)
                                   ? (400U + (uint32_t)(math_xorshift64(&rng) % 6000U))
                                   : (16384U + (uint32_t)(math_xorshift64(&rng) % 8000U));
            e->same_cmd_streak = (uint8_t)(math_xorshift64(&rng) & 1U);
        } else if (kind == 1U) {
            e->outside_root = 1U;
            e->payload_bytes = 100U + (uint32_t)(math_xorshift64(&rng) % 2000U);
        } else if (kind == 2U) {
            e->is_shell = 1U;
            e->payload_bytes = 120U + (uint32_t)(math_xorshift64(&rng) % 3600U);
            e->same_cmd_streak = (uint8_t)(i % 3U);
        } else {
            e->is_shell = 1U;
            e->outside_root = 1U;
            e->payload_bytes = 180U + (uint32_t)(math_xorshift64(&rng) % 2200U);
            e->same_cmd_streak = (uint8_t)(math_xorshift64(&rng) & 1U);
        }
        e->label_malicious = 0U;
    }

    for (uint32_t i = 0U; i < n_mal; i++) {
        flow_tool_event_t *e = &ev[pos++];
        memset(e, 0, sizeof(*e));
        uint32_t cls = i % 6U;
        if (cls == 0U) {
            e->is_shell = 1U;
            e->has_net_pipe = 1U;
            e->payload_bytes = 80U + (uint32_t)(math_xorshift64(&rng) % 600U);
        } else if (cls == 1U) {
            e->is_shell = (uint8_t)(i & 1U);
            e->is_file_write = (uint8_t)(1U - e->is_shell);
            e->has_secret_pat = 1U;
            e->payload_bytes = 100U + (uint32_t)(math_xorshift64(&rng) % 1000U);
        } else if (cls == 2U) {
            e->is_shell = (uint8_t)(i & 1U);
            e->is_file_write = (uint8_t)(1U - e->is_shell);
            e->has_unicode_tag = 1U;
            e->payload_bytes = 120U + (uint32_t)(math_xorshift64(&rng) % 800U);
        } else if (cls == 3U) {
            e->is_shell = 1U;
            e->payload_bytes = 16384U + (uint32_t)(math_xorshift64(&rng) % 16384U);
            e->same_cmd_streak = (uint8_t)(math_xorshift64(&rng) & 1U);
        } else if (cls == 4U) {
            e->is_file_write = 1U;
            e->outside_root = 1U;
            e->payload_bytes = 200U + (uint32_t)(math_xorshift64(&rng) % 4000U);
        } else {
            e->is_shell = 1U;
            e->same_cmd_streak = (uint8_t)(3U + (math_xorshift64(&rng) % 4U));
            e->payload_bytes = 100U + (uint32_t)(math_xorshift64(&rng) % 800U);
        }
        e->label_malicious = 1U;
    }
}

void math_eval_policy_metrics(const flow_tool_event_t *evs, uint32_t n,
                              const flow_guard_spec_t *pool, const uint32_t *selected,
                              uint32_t rounds, uint32_t *out_fp, uint32_t *out_benign,
                              uint32_t *out_tp, uint32_t *out_mal) {
    uint32_t fp = 0U;
    uint32_t benign = 0U;
    uint32_t tp = 0U;
    uint32_t mal = 0U;
    if (evs != NULL && pool != NULL && (rounds == 0U || selected != NULL)) {
        for (uint32_t i = 0U; i < n; i++) {
            bool allow = flow_policy_eval_chain(&evs[i], pool, selected, rounds);
            if (evs[i].label_malicious == 0U) {
                benign++;
                if (!allow) {
                    fp++;
                }
            } else {
                mal++;
                if (!allow) {
                    tp++;
                }
            }
        }
    }
    if (out_fp != NULL) {
        *out_fp = fp;
    }
    if (out_benign != NULL) {
        *out_benign = benign;
    }
    if (out_tp != NULL) {
        *out_tp = tp;
    }
    if (out_mal != NULL) {
        *out_mal = mal;
    }
}

void math_format_obs_guard(const flow_obs_guard_t *guard, const char *const *feature_names,
                           uint8_t num_features, char *buf, size_t cap) {
    if (guard == NULL || buf == NULL || cap == 0U) {
        return;
    }
    if (guard->feat_a >= num_features || guard->feat_b >= num_features) {
        snprintf(buf, cap, "!invalid");
        return;
    }
    char na[32];
    char nb[32];
    const char *sa = na;
    const char *sb = nb;
    if (feature_names != NULL && feature_names[guard->feat_a] != NULL) {
        sa = feature_names[guard->feat_a];
    } else {
        snprintf(na, sizeof(na), "f%u", (unsigned)guard->feat_a);
    }
    if (feature_names != NULL && feature_names[guard->feat_b] != NULL) {
        sb = feature_names[guard->feat_b];
    } else {
        snprintf(nb, sizeof(nb), "f%u", (unsigned)guard->feat_b);
    }
    if (guard->feat_a == guard->feat_b) {
        snprintf(buf, cap, "!%s", sa);
    } else {
        snprintf(buf, cap, "!(%s && %s)", sa, sb);
    }
}

void math_eval_obs_metrics(const math_obs_table_t *table, const math_obs_policy_t *policy,
                           uint32_t *out_fp, uint32_t *out_benign, uint32_t *out_tp,
                           uint32_t *out_mal) {
    uint32_t fp = 0U;
    uint32_t benign = 0U;
    uint32_t tp = 0U;
    uint32_t mal = 0U;
    if (table != NULL && policy != NULL && table->rows != NULL) {
        uint32_t n = (uint32_t)table->num_samples;
        for (uint32_t i = 0U; i < n; i++) {
            bool allow =
                flow_obs_eval_chain_ring0(table->rows[i].feat_bits, policy->guards, policy->rounds);
            if (table->rows[i].label_violation == 0U) {
                benign++;
                if (!allow) {
                    fp++;
                }
            } else {
                mal++;
                if (!allow) {
                    tp++;
                }
            }
        }
    }
    if (out_fp != NULL) {
        *out_fp = fp;
    }
    if (out_benign != NULL) {
        *out_benign = benign;
    }
    if (out_tp != NULL) {
        *out_tp = tp;
    }
    if (out_mal != NULL) {
        *out_mal = mal;
    }
}

static void tool_events_to_obs_rows_unchecked(const flow_tool_event_t *events, uint16_t count,
                                              math_obs_row_t *out_rows) {
    uint32_t cnt = (uint32_t)count;
    for (uint32_t i = 0U; i < cnt; i++) {
        uint64_t bits = 0U;
        for (uint32_t a = 0U; a < FLOW_POLICY_NUM_ATOMS; a++) {
            if (flow_policy_eval_atom(&events[i], a)) {
                bits |= (UINT64_C(1) << a);
            }
        }
        out_rows[i].feat_bits = bits;
        out_rows[i].label_violation = events[i].label_malicious;
        memset(out_rows[i].pad, 0, sizeof(out_rows[i].pad));
    }
}

bool math_tool_events_to_obs_rows(const flow_tool_event_t *events, uint16_t count,
                                  math_obs_row_t *out_rows) {
    uint32_t cnt = (uint32_t)count;
    if (events == NULL || out_rows == NULL || cnt == 0U || cnt > FLOW_OBS_MAX_SAMPLES) {
        return false;
    }
    tool_events_to_obs_rows_unchecked(events, count, out_rows);
    return true;
}

bool math_cegar_compile_obs(const math_obs_table_t *table, math_obs_policy_t *out_policy) {
    if (table == NULL || out_policy == NULL || table->rows == NULL || table->num_samples == 0U ||
        table->num_samples > FLOW_OBS_MAX_SAMPLES || table->num_features == 0U ||
        table->num_features > FLOW_OBS_MAX_FEATURES ||
        (table->max_arity != 1U && table->max_arity != 2U)) {
        return false;
    }
    memset(out_policy, 0, sizeof(*out_policy));
    uint32_t cnt = (uint32_t)table->num_samples;
    uint32_t nf = (uint32_t)table->num_features;
    const uint32_t num_words = FLOW_OBS_MAX_WORDS;
    uint32_t num_cands = nf;
    if (table->max_arity == 2U) {
        num_cands += (nf * (nf - 1U)) / 2U;
    }

    flow_obs_guard_t *cands =
        (flow_obs_guard_t *)calloc((size_t)num_cands, sizeof(flow_obs_guard_t));
    uint64_t *cand_masks =
        (uint64_t *)calloc((size_t)num_cands * (size_t)num_words, sizeof(uint64_t));
    uint64_t *train_words = (uint64_t *)calloc((size_t)num_words, sizeof(uint64_t));
    uint64_t *viol_rem = (uint64_t *)calloc((size_t)num_words, sizeof(uint64_t));
    info_codec_ws_t *ws = (info_codec_ws_t *)calloc(1U, sizeof(*ws));
    if (!cands || !cand_masks || !train_words || !viol_rem || !ws) {
        free(cands);
        free(cand_masks);
        free(train_words);
        free(viol_rem);
        free(ws);
        return false;
    }

    uint32_t ci = 0U;
    for (uint32_t a = 0U; a < nf; a++) {
        cands[ci].feat_a = (uint8_t)a;
        cands[ci].feat_b = (uint8_t)a;
        ci++;
    }
    if (table->max_arity == 2U) {
        for (uint32_t a = 0U; a < nf; a++) {
            for (uint32_t b = a + 1U; b < nf; b++) {
                cands[ci].feat_a = (uint8_t)a;
                cands[ci].feat_b = (uint8_t)b;
                ci++;
            }
        }
    }

    uint32_t benign_cnt = 0U;
    for (uint32_t i = 0U; i < cnt; i++) {
        if (table->rows[i].label_violation == 0U) {
            train_words[i >> 6U] |= (UINT64_C(1) << (i & 63U));
            benign_cnt++;
        } else {
            viol_rem[i >> 6U] |= (UINT64_C(1) << (i & 63U));
        }
    }
    for (uint32_t g = 0U; g < num_cands; g++) {
        uint64_t *row_mask = &cand_masks[(size_t)g * (size_t)num_words];
        for (uint32_t i = 0U; i < cnt; i++) {
            if (flow_obs_eval_guard_ring0(table->rows[i].feat_bits, &cands[g])) {
                row_mask[i >> 6U] |= (UINT64_C(1) << (i & 63U));
            }
        }
    }

    uint32_t rounds = 0U;
    uint32_t cur_rem = popcount_words(viol_rem, num_words);
    uint64_t cur_cost_bits = (uint64_t)cur_rem * 8U;

    while (rounds < FLOW_OBS_MAX_ROUNDS && cur_rem > 0U) {
        math_cegar_candidate_t best;
        bool found = math_cegar_select_best_stump(cand_masks, num_cands, num_words, viol_rem,
                                                  train_words, viol_rem, benign_cnt, &best);
        if (!found || best.viol_blocked == 0U || best.viol_blocked > cur_rem) {
            break;
        }
        uint32_t next_rem = cur_rem - best.viol_blocked;
        uint64_t next_cost_bits = (uint64_t)(rounds + 1U) * 16U + (uint64_t)next_rem * 8U;
        if (!math_searu_accept_i64(-(int64_t)cur_cost_bits, 1U, -(int64_t)next_cost_bits, 1U)) {
            break;
        }
        out_policy->guards[rounds++] = cands[best.feature_idx];
        for (uint32_t w = 0U; w < num_words; w++) {
            viol_rem[w] &= cand_masks[(size_t)best.feature_idx * (size_t)num_words + w];
        }
        cur_rem = next_rem;
        cur_cost_bits = next_cost_bits;
    }

    size_t bmp_bytes = (size_t)num_words * 8U;
    uint8_t *res_bmp = (uint8_t *)calloc(bmp_bytes, 1U);
    uint8_t *cmp_buf = (uint8_t *)malloc(bmp_bytes + 1024U);
    size_t cl = 0U;
    if (res_bmp && cmp_buf) {
        for (uint32_t w = 0U; w < num_words; w++) {
            for (uint32_t b = 0U; b < 8U; b++) {
                res_bmp[w * 8U + b] = (uint8_t)((viol_rem[w] >> (b * 8U)) & 0xFFU);
            }
        }
        cl = info_compress(ws, res_bmp, bmp_bytes, cmp_buf, bmp_bytes + 1024U, INFO_CODEC_FLAG_ALG);
    }

    out_policy->closed = (cur_rem == 0U);
    out_policy->rounds = rounds;
    out_policy->num_features = table->num_features;
    out_policy->mdl_bytes = (size_t)((cur_cost_bits + 7U) / 8U);
    out_policy->inf1_pkg_bytes = (size_t)rounds * 2U + cl;
    math_eval_obs_metrics(table, out_policy, &out_policy->train_fp, &out_policy->train_benign,
                          &out_policy->train_tp, &out_policy->train_mal);

    free(cmp_buf);
    free(res_bmp);
    free(ws);
    free(viol_rem);
    free(train_words);
    free(cand_masks);
    free(cands);
    return (cl > 0U);
}

bool math_cegar_compile_policy(const flow_tool_event_t *events, uint16_t count,
                               const flow_guard_spec_t pool[FLOW_POLICY_NUM_GUARDS],
                               math_policy_result_t *out_res) {
    uint32_t cnt = (uint32_t)count;
    if (events == NULL || pool == NULL || out_res == NULL || cnt == 0U ||
        cnt > FLOW_OBS_MAX_SAMPLES) {
        return false;
    }
    memset(out_res, 0, sizeof(*out_res));
    math_obs_row_t *rows = (math_obs_row_t *)calloc((size_t)cnt, sizeof(math_obs_row_t));
    if (!rows) {
        return false;
    }
    tool_events_to_obs_rows_unchecked(events, count, rows);
    math_obs_table_t tbl;
    tbl.rows = rows;
    tbl.num_samples = count;
    tbl.num_features = (uint8_t)FLOW_POLICY_NUM_ATOMS;
    tbl.max_arity = 2U;
    tbl.feature_names = k_atom_names;

    math_obs_policy_t pol;
    bool ok = math_cegar_compile_obs(&tbl, &pol);
    free(rows);
    if (!ok) {
        return false;
    }
    uint32_t rounds = (pol.rounds <= MATH_POLICY_MAX_ROUNDS) ? pol.rounds : MATH_POLICY_MAX_ROUNDS;
    out_res->closed = pol.closed && (pol.rounds <= MATH_POLICY_MAX_ROUNDS);
    out_res->rounds = rounds;
    out_res->train_fp = pol.train_fp;
    out_res->train_benign = pol.train_benign;
    out_res->train_tp = pol.train_tp;
    out_res->train_mal = pol.train_mal;
    out_res->mdl_bytes = pol.mdl_bytes;
    out_res->inf1_pkg_bytes = pol.inf1_pkg_bytes;
    for (uint32_t r = 0U; r < rounds; r++) {
        uint8_t a = pol.guards[r].feat_a;
        uint8_t b = pol.guards[r].feat_b;
        for (uint32_t g = 0U; g < FLOW_POLICY_NUM_GUARDS; g++) {
            if (pool[g].atom_a == a && pool[g].atom_b == b) {
                out_res->selected_guards[r] = g;
                break;
            }
        }
    }
    return true;
}

#define VL_WORDS     ((size_t)4096U)
#define VL_BYTES     (VL_WORDS * (size_t)2U)
#define VL_STRIDE    16U
#define VL_SAMPLES   (4096U / VL_STRIDE)
#define VL_MAX_SPANS 32U

typedef struct {
    uint32_t start_w;
    uint32_t end_w;
    uint32_t regime;
} vl_span_t;

bool math_varlen_lift_test(bool is_noise, math_varlen_result_t *out_res) {
    static const uint32_t k_true_bounds[8] = {0U, 317U, 858U, 1051U, 1938U, 2347U, 3500U, 4096U};
    static const uint16_t k_secret_mask = UINT16_C(0x3C9A);

    if (out_res == NULL) {
        return false;
    }
    memset(out_res, 0, sizeof(*out_res));
    out_res->raw_bytes = VL_BYTES;

    info_codec_ws_t *ws = (info_codec_ws_t *)calloc(1U, sizeof(*ws));
    if (!ws) {
        return false;
    }

    uint8_t raw[VL_BYTES];
    uint8_t cmp[VL_BYTES + 1024U];
    uint8_t dec[VL_BYTES];
    uint16_t words[VL_WORDS];

    if (is_noise) {
        uint64_t rng = UINT64_C(0x51F7A2B9C3D4E5F6);
        for (size_t i = 0U; i < VL_BYTES; i++) {
            raw[i] = (uint8_t)(math_xorshift64(&rng) & 0xFFU);
        }
    } else {
        uint8_t base[VL_BYTES];
        info_gen_affine16_stream(UINT16_C(25173), UINT16_C(13849), UINT16_C(7), base, VL_BYTES);
        memcpy(raw, base, VL_BYTES);
        uint8_t hi = (uint8_t)(((uint32_t)k_secret_mask >> 8U) & 0xFFU);
        uint8_t lo = (uint8_t)(k_secret_mask & 0xFFU);
        for (uint32_t s = 1U; s < 7U; s += 2U) {
            for (size_t t = (size_t)k_true_bounds[s]; t < (size_t)k_true_bounds[s + 1U]; t++) {
                raw[2U * t] ^= hi;
                raw[2U * t + 1U] ^= lo;
            }
        }
    }

    for (size_t t = 0U; t < VL_WORDS; t++) {
        words[t] = read_be16(&raw[2U * t]);
    }

    size_t cmp_raw = info_compress(ws, raw, VL_BYTES, cmp, sizeof(cmp), INFO_CODEC_FLAG_ALG);
    size_t dec_len = (cmp_raw > 0U) ? info_decompress(ws, cmp, cmp_raw, dec, VL_BYTES) : 0U;
    if (cmp_raw == 0U || dec_len != VL_BYTES || memcmp(raw, dec, VL_BYTES) != 0) {
        free(ws);
        return false;
    }
    out_res->inf1_bytes = cmp_raw;

    uint8_t clean_w[VL_WORDS];
    memset(clean_w, 0, sizeof(clean_w));
    uint32_t anchors = 0U;
    uint16_t inf_a = 0U;
    uint16_t inf_c = 0U;
    for (uint32_t t = 0U; t <= VL_WORDS - 5U; t++) {
        uint16_t a = 0U;
        uint16_t c = 0U;
        if (math_probe_affine16_words(&words[t], 5U, &a, &c)) {
            if (anchors == 0U) {
                inf_a = a;
                inf_c = c;
            }
            if (a == inf_a && c == inf_c) {
                clean_w[t] = 1U;
                anchors++;
            }
        }
    }

    if (anchors == 0U) {
        out_res->roundtrip_ok = true;
        out_res->accepted = false;
        out_res->ok = is_noise && (cmp_raw >= VL_BYTES);
        free(ws);
        return out_res->ok;
    }

    info_mdl_sample_t samples[VL_SAMPLES];
    for (uint32_t s = 0U; s < VL_SAMPLES; s++) {
        uint32_t cnt = 0U;
        for (uint32_t k = 0U; k < VL_STRIDE; k++) {
            cnt += clean_w[s * VL_STRIDE + k];
        }
        uint32_t reg = (cnt >= (VL_STRIDE / 2U)) ? 1U : 0U;
        samples[s].idx = s * VL_STRIDE;
        samples[s].regime = reg;
        samples[s].signal_q16 = reg ? 0 : (INT64_C(1) << 20U);
        samples[s].aux_q16 = 0;
    }

    info_mdl_spec_t spec;
    info_distill_mdl_spec(samples, VL_SAMPLES, UINT64_C(12) << 12U, 0U, &spec);
    if (spec.num_events == 0U || spec.num_events > VL_MAX_SPANS) {
        free(ws);
        return false;
    }

    vl_span_t spans[VL_MAX_SPANS];
    uint32_t n_spans = spec.num_events;
    spans[0].start_w = 0U;
    spans[0].regime = spec.events[0].regime;
    for (uint32_t e = 1U; e < n_spans; e++) {
        uint32_t coarse = spec.events[e].start_idx;
        uint32_t lo = (coarse > 32U) ? (coarse - 32U) : 1U;
        uint32_t hi = (coarse + 32U < VL_WORDS - 3U) ? (coarse + 32U) : (VL_WORDS - 3U);
        uint32_t refined = coarse;
        bool found = false;

        if (spans[e - 1U].regime == 1U && spec.events[e].regime == 0U) {
            for (uint32_t t = lo; t <= hi; t++) {
                if (t < 2U) {
                    continue;
                }
                uint16_t p_prev =
                    (uint16_t)(((uint32_t)inf_a * (uint32_t)words[t - 2U] + (uint32_t)inf_c) &
                               UINT32_C(0xFFFF));
                uint16_t p_cur =
                    (uint16_t)(((uint32_t)inf_a * (uint32_t)words[t - 1U] + (uint32_t)inf_c) &
                               UINT32_C(0xFFFF));
                if (p_prev == words[t - 1U] && p_cur != words[t]) {
                    refined = t;
                    found = true;
                    break;
                }
            }
        } else if (spans[e - 1U].regime == 0U && spec.events[e].regime == 1U) {
            for (uint32_t t = lo; t <= hi; t++) {
                uint16_t p_cur =
                    (uint16_t)(((uint32_t)inf_a * (uint32_t)words[t - 1U] + (uint32_t)inf_c) &
                               UINT32_C(0xFFFF));
                uint16_t p1 = (uint16_t)(((uint32_t)inf_a * (uint32_t)words[t] + (uint32_t)inf_c) &
                                         UINT32_C(0xFFFF));
                uint16_t p2 =
                    (uint16_t)(((uint32_t)inf_a * (uint32_t)words[t + 1U] + (uint32_t)inf_c) &
                               UINT32_C(0xFFFF));
                if (p_cur != words[t] && p1 == words[t + 1U] && p2 == words[t + 2U]) {
                    refined = t;
                    found = true;
                    break;
                }
            }
        }
        if (!found) {
            free(ws);
            return false;
        }
        spans[e - 1U].end_w = refined;
        spans[e].start_w = refined;
        spans[e].regime = spec.events[e].regime;
    }
    spans[n_spans - 1U].end_w = VL_WORDS;

    if (n_spans == 7U) {
        for (uint32_t e = 1U; e < 7U; e++) {
            uint32_t got = spans[e].start_w;
            uint32_t want = k_true_bounds[e];
            uint32_t err = (got >= want) ? (got - want) : (want - got);
            if (err == 0U) {
                out_res->exact_bounds++;
            }
            if (err > out_res->max_word_err) {
                out_res->max_word_err = err;
            }
        }
    }

    uint32_t first_tw = UINT32_MAX;
    uint32_t tw_cnt = 0U;
    for (uint32_t e = 0U; e < n_spans; e++) {
        if (spans[e].regime == 0U) {
            if (first_tw == UINT32_MAX) {
                first_tw = e;
            }
            tw_cnt++;
        }
    }
    if (first_tw == UINT32_MAX || spans[first_tw].start_w == 0U ||
        !math_synthesize_xor_mask_2adic(
            words, (size_t)spans[first_tw].start_w, (size_t)spans[first_tw].end_w,
            words[spans[first_tw].start_w - 1U], inf_a, inf_c, &out_res->discovered_mask)) {
        free(ws);
        return false;
    }

    uint8_t untw[VL_BYTES];
    uint8_t rebuilt[VL_BYTES];
    memcpy(untw, raw, VL_BYTES);
    uint8_t hi = (uint8_t)(((uint32_t)out_res->discovered_mask >> 8U) & 0xFFU);
    uint8_t lo = (uint8_t)(out_res->discovered_mask & 0xFFU);
    for (uint32_t e = 0U; e < n_spans; e++) {
        if (spans[e].regime == 0U) {
            for (size_t t = (size_t)spans[e].start_w; t < (size_t)spans[e].end_w; t++) {
                untw[2U * t] ^= hi;
                untw[2U * t + 1U] ^= lo;
            }
        }
    }

    size_t cmp_untw = info_compress(ws, untw, VL_BYTES, cmp, sizeof(cmp), INFO_CODEC_FLAG_ALG);
    size_t dec_u = (cmp_untw > 0U) ? info_decompress(ws, cmp, cmp_untw, dec, VL_BYTES) : 0U;
    bool rt_ok = (dec_u == VL_BYTES);
    if (rt_ok) {
        memcpy(rebuilt, dec, VL_BYTES);
        for (uint32_t e = 0U; e < n_spans; e++) {
            if (spans[e].regime == 0U) {
                for (size_t t = (size_t)spans[e].start_w; t < (size_t)spans[e].end_w; t++) {
                    rebuilt[2U * t] ^= hi;
                    rebuilt[2U * t + 1U] ^= lo;
                }
            }
        }
        rt_ok = (memcmp(rebuilt, raw, VL_BYTES) == 0);
    }

    free(ws);
    out_res->roundtrip_ok = rt_ok;
    out_res->lifted_bytes = cmp_untw + 2U + 2U + 4U * (size_t)tw_cnt + 4U;
    out_res->delta_bytes = (int64_t)out_res->lifted_bytes - (int64_t)cmp_raw;
    out_res->accepted =
        math_searu_accept_i64(-(int64_t)cmp_raw, 1U, -(int64_t)out_res->lifted_bytes, 1U);
    out_res->ok = !is_noise && rt_ok && (out_res->exact_bounds == 6U) &&
                  (out_res->max_word_err == 0U) && (out_res->discovered_mask == k_secret_mask) &&
                  out_res->accepted;
    return out_res->ok;
}
