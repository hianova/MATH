/* SPDX-License-Identifier: MIT */
#ifndef MATH_CEGAR_HOST_H
#define MATH_CEGAR_HOST_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "flow_obs_guard_ring0.h"

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * MATH CEGAR HOST — Observation Table Compiler, Policy Benchmark & Lift Probe
 * ============================================================================ */

#define MATH_POLICY_MAX_ROUNDS 8U
#define MATH_VARLEN_MAX_BOUNDS 6U

typedef struct {
    uint64_t feat_bits;
    uint8_t label_violation;
    uint8_t pad[7];
} math_obs_row_t;

typedef struct {
    const math_obs_row_t *rows;
    uint16_t num_samples;
    uint8_t num_features;
    uint8_t max_arity; /* 1 or 2 */
    const char *const *feature_names;
} math_obs_table_t;

typedef struct {
    bool closed;
    uint32_t rounds;
    uint8_t num_features;
    flow_obs_guard_t guards[FLOW_OBS_MAX_ROUNDS];
    uint32_t train_fp;
    uint32_t train_benign;
    uint32_t train_tp;
    uint32_t train_mal;
    size_t mdl_bytes;
    size_t inf1_pkg_bytes;
} math_obs_policy_t;

typedef struct {
    bool closed;
    uint32_t rounds;
    uint32_t selected_guards[MATH_POLICY_MAX_ROUNDS];
    uint32_t train_fp;
    uint32_t train_benign;
    uint32_t train_tp;
    uint32_t train_mal;
    size_t mdl_bytes;
    size_t inf1_pkg_bytes;
} math_policy_result_t;

typedef struct {
    bool ok;
    uint32_t exact_bounds;
    uint32_t max_word_err;
    uint16_t discovered_mask;
    size_t raw_bytes;
    size_t inf1_bytes;
    size_t lifted_bytes;
    int64_t delta_bytes;
    bool roundtrip_ok;
    bool accepted;
} math_varlen_result_t;

bool math_cegar_compile_obs(const math_obs_table_t *table, math_obs_policy_t *out_policy);

void math_eval_obs_metrics(const math_obs_table_t *table, const math_obs_policy_t *policy,
                           uint32_t *out_fp, uint32_t *out_benign, uint32_t *out_tp,
                           uint32_t *out_mal);

void math_format_obs_guard(const flow_obs_guard_t *guard, const char *const *feature_names,
                           uint8_t num_features, char *buf, size_t cap);

bool math_tool_events_to_obs_rows(const flow_tool_event_t *events, uint16_t count,
                                  math_obs_row_t *out_rows);

bool math_cegar_compile_policy(const flow_tool_event_t *events, uint16_t count,
                               const flow_guard_spec_t pool[FLOW_POLICY_NUM_GUARDS],
                               math_policy_result_t *out_res);

void math_format_guard(const flow_guard_spec_t *guard, char *buf, size_t cap);

void math_populate_policy_benchmark(flow_tool_event_t *ev, uint32_t n_benign, uint32_t n_mal,
                                    uint64_t seed);

void math_eval_policy_metrics(const flow_tool_event_t *evs, uint32_t n,
                              const flow_guard_spec_t *pool, const uint32_t *selected,
                              uint32_t rounds, uint32_t *out_fp, uint32_t *out_benign,
                              uint32_t *out_tp, uint32_t *out_mal);

bool math_varlen_lift_test(bool is_noise, math_varlen_result_t *out_res);

uint64_t math_xorshift64(uint64_t *state);

#ifdef __cplusplus
}
#endif

#endif /* MATH_CEGAR_HOST_H */
