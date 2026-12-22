/* SPDX-License-Identifier: MIT */
#ifndef MATH_CEGAR_IO_H
#define MATH_CEGAR_IO_H

#include "math_cegar_host.h"

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * MATH CEGAR I/O — Log Loaders, Noisy/Quarantine CEGAR & Filter Codegen
 * ============================================================================ */

#define MATH_OBS_MAX_NAME_LEN   64U
#define MATH_OBS_MAX_QUARANTINE 64U
#define MATH_OBS_IO_MAX_LINE    8192U
#define MATH_OBS_IO_MAX_FILE    ((size_t)16U * (size_t)1024U * (size_t)1024U)

enum {
    MATH_OBS_CMP_GE = 0U,
    MATH_OBS_CMP_GT = 1U,
    MATH_OBS_CMP_LE = 2U,
    MATH_OBS_CMP_LT = 3U,
    MATH_OBS_CMP_EQ = 4U,
    MATH_OBS_CMP_NE = 5U
};

typedef struct {
    const char *col_name;
    int64_t threshold;
    uint8_t op;
} math_obs_thresh_t;

typedef struct {
    const char
        *label_col; /* NULL -> auto-match label_violation / label_malicious / violation / label */
    uint8_t max_arity; /* 0 -> default 2; else 1 or 2 */
    const math_obs_thresh_t *thresholds;
    uint8_t num_thresholds;
} math_obs_load_opts_t;

typedef struct {
    math_obs_row_t rows[FLOW_OBS_MAX_SAMPLES];
    char names[FLOW_OBS_MAX_FEATURES][MATH_OBS_MAX_NAME_LEN];
    const char *name_ptrs[FLOW_OBS_MAX_FEATURES];
    uint16_t num_samples;
    uint8_t num_features;
    uint8_t max_arity;
    char label_name[MATH_OBS_MAX_NAME_LEN];
} math_obs_storage_t;

typedef struct {
    bool closed;
    math_obs_policy_t policy; /* policy.mdl_bytes & inf1_pkg_bytes include quarantine cost */
    uint32_t quarantined_count;
    uint16_t quarantined_indices[MATH_OBS_MAX_QUARANTINE];
    size_t base_mdl_bytes;
    size_t quarantine_mdl_bytes;
    size_t total_mdl_bytes;
    uint32_t raw_train_fp;
    uint32_t raw_train_benign;
    uint32_t raw_train_tp;
    uint32_t raw_train_mal;
    uint64_t policy_fnv64;
} math_noisy_policy_t;

bool math_obs_load_csv(const char *path, const math_obs_load_opts_t *opts,
                       math_obs_storage_t *storage, math_obs_table_t *out_table);

bool math_obs_load_jsonl(const char *path, const math_obs_load_opts_t *opts,
                         math_obs_storage_t *storage, math_obs_table_t *out_table);

bool math_cegar_compile_obs_noisy(const math_obs_table_t *table, uint16_t max_quarantine,
                                  math_noisy_policy_t *out_res);

bool math_emit_ring0_filter_c(const math_obs_policy_t *policy, const char *const *feature_names,
                              const char *fn_prefix, uint64_t merkle, const char *out_path);

bool math_emit_ebpf_filter_c(const math_obs_policy_t *policy, const char *const *feature_names,
                             const char *fn_prefix, uint64_t merkle, const char *out_path);

#ifdef __cplusplus
}
#endif

#endif /* MATH_CEGAR_IO_H */
