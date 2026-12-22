/* SPDX-License-Identifier: MIT */
#include "math_cegar_host.h"
#include "math_cegar_io.h"
#include "math_hensel_ring0.h"

#include <errno.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

static int check(bool cond, const char *msg) {
    if (!cond) {
        fprintf(stderr, "MATH_HOST_TEST_FAIL: %s\n", msg);
        return 1;
    }
    return 0;
}

static bool write_text_file(const char *path, const char *content) {
    FILE *fp = fopen(path, "wb");
    if (fp == NULL) {
        return false;
    }
    size_t len = strlen(content);
    bool ok = (len == 0U) || (fwrite(content, 1U, len, fp) == len);
    if (fclose(fp) != 0) {
        ok = false;
    }
    return ok;
}

static bool read_text_file(const char *path, char *buf, size_t cap, size_t *out_len) {
    FILE *fp = fopen(path, "rb");
    if (fp == NULL) {
        return false;
    }
    size_t nr = fread(buf, 1U, cap - 1U, fp);
    (void)fclose(fp);
    buf[nr] = '\0';
    if (out_len != NULL) {
        *out_len = nr;
    }
    return nr > 0U;
}

static int run_argv(char *const argv[]) {
    pid_t pid = fork();
    if (pid < 0) {
        return -1;
    }
    if (pid == 0) {
        execvp(argv[0], argv);
        _exit(127);
    }
    int status = 0;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) {
            return -1;
        }
    }
    return WIFEXITED(status) ? WEXITSTATUS(status) : -1;
}

static void rm_rf_path(const char *path) {
    char *argv[4];
    char prog[] = "rm";
    char flag[] = "-rf";
    char arg[256];
    snprintf(arg, sizeof(arg), "%s", path);
    argv[0] = prog;
    argv[1] = flag;
    argv[2] = arg;
    argv[3] = NULL;
    (void)run_argv(argv);
}

static int test_hensel_ring0(void) {
    /* 1. Exhaustive 16-bit odd inverse + even non-invertible property (0 -> 0) */
    if (check(math_hensel_inv16(0U) == 0U, "hensel inv16(0) == 0")) {
        return 1;
    }
    for (uint32_t x = 0U; x <= 65535U; x++) {
        uint16_t inv = math_hensel_inv16((uint16_t)x);
        uint32_t prod = (x * (uint32_t)inv) & UINT32_C(0xFFFF);
        if ((x & 1U) != 0U) {
            if (check(prod == 1U, "hensel inv16 odd inverse == 1 mod 65536")) {
                return 1;
            }
        } else {
            if (check(prod != 1U, "hensel inv16 even has no inverse mod 65536")) {
                return 1;
            }
        }
    }

    /* 2. Probe & verify 2-adic affine sequence w[t+1] = a*w[t] + c (mod 2^16) */
    const uint16_t a_true = UINT16_C(0x3A5D);
    const uint16_t c_true = UINT16_C(0x1357);
    uint16_t w[64];
    w[0] = UINT16_C(0x0421);
    for (size_t i = 0U; i + 1U < 64U; i++) {
        w[i + 1U] =
            (uint16_t)(((uint32_t)a_true * (uint32_t)w[i] + (uint32_t)c_true) & UINT32_C(0xFFFF));
    }

    uint16_t a_got = 0U, c_got = 0U;
    if (check(math_probe_affine16_words(w, 64U, &a_got, &c_got), "probe affine16") ||
        check(a_got == a_true && c_got == c_true, "recovered exact (a, c)") ||
        check(math_verify_affine16_words(w, 64U, a_got, c_got), "verify clean affine16")) {
        return 1;
    }

    /* Corrupt a single word -> verify fails */
    w[12] ^= UINT16_C(0x00A5);
    if (check(!math_verify_affine16_words(w, 64U, a_true, c_true),
              "verify rejects corrupted affine16")) {
        return 1;
    }
    w[12] ^= UINT16_C(0x00A5);

    /* 3. Synthesize XOR corruption mask over [8..48) */
    const uint16_t xor_true = UINT16_C(0xA55A);
    for (size_t i = 8U; i < 48U; i++) {
        w[i] ^= xor_true;
    }
    uint16_t mask_got = 0U;
    if (check(math_synthesize_xor_mask_2adic(w, 8U, 48U, w[7], a_true, c_true, &mask_got),
              "synthesize 2-adic xor mask") ||
        check(mask_got == xor_true, "recovered exact xor mask 0xA55A")) {
        return 1;
    }

    printf("  [PASS] T1 hensel_ring0\n");
    return 0;
}

static int test_cegar_host(void) {
    /* 1. Separable observation table -> 0 FP, 100% TP */
    const char *fnames[3] = {"f_a", "f_b", "f_c"};
    const math_obs_row_t rows_clean[10] = {
        {0ULL, 0U, {0}}, {1ULL, 0U, {0}}, {2ULL, 0U, {0}}, {4ULL, 0U, {0}}, {5ULL, 0U, {0}},
        {3ULL, 1U, {0}}, {3ULL, 1U, {0}}, {7ULL, 1U, {0}}, {7ULL, 1U, {0}}, {3ULL, 1U, {0}},
    };
    math_obs_table_t tbl_clean = {rows_clean, 10U, 3U, 2U, fnames};
    math_obs_policy_t pol;
    memset(&pol, 0, sizeof(pol));
    if (check(math_cegar_compile_obs(&tbl_clean, &pol), "compile separable obs table") ||
        check(pol.closed && pol.train_fp == 0U && pol.train_tp == pol.train_mal &&
                  pol.train_mal == 5U && pol.rounds > 0U,
              "separable obs table 0 FP / 100% TP")) {
        return 1;
    }
    uint32_t fp = 99U, ben = 0U, tp = 0U, mal = 0U;
    math_eval_obs_metrics(&tbl_clean, &pol, &fp, &ben, &tp, &mal);
    char fmt_buf[128];
    math_format_obs_guard(&pol.guards[0], fnames, 3U, fmt_buf, sizeof(fmt_buf));
    if (check(fp == 0U && ben == 5U && tp == 5U && mal == 5U && fmt_buf[0] != '\0',
              "eval_obs_metrics & format_obs_guard")) {
        return 1;
    }

    /* 2. Contradictory labels -> fail-closed (policy does not close) */
    const math_obs_row_t rows_bad[6] = {
        {1ULL, 0U, {0}}, {1ULL, 1U, {0}}, {2ULL, 0U, {0}},
        {3ULL, 1U, {0}}, {3ULL, 1U, {0}}, {3ULL, 1U, {0}},
    };
    math_obs_table_t tbl_bad = {rows_bad, 6U, 3U, 2U, fnames};
    math_obs_policy_t pol_bad;
    memset(&pol_bad, 0, sizeof(pol_bad));
    if (check(!math_cegar_compile_obs(&tbl_bad, &pol_bad) || !pol_bad.closed,
              "reject contradictory obs labels")) {
        return 1;
    }

    /* 3. Policy benchmark + compile_policy */
    flow_guard_spec_t pool[FLOW_POLICY_NUM_GUARDS];
    flow_policy_build_pool(pool);
    flow_tool_event_t evs[64];
    math_populate_policy_benchmark(evs, 32U, 32U, UINT64_C(42));
    math_policy_result_t pres;
    memset(&pres, 0, sizeof(pres));
    if (check(math_cegar_compile_policy(evs, 64U, pool, &pres), "compile policy benchmark") ||
        check(pres.closed && pres.train_fp == 0U && pres.train_tp == pres.train_mal &&
                  pres.train_mal == 32U && pres.rounds > 0U,
              "policy benchmark 0 FP / 100% TP")) {
        return 1;
    }
    uint32_t p_fp = 99U, p_ben = 0U, p_tp = 0U, p_mal = 0U;
    math_eval_policy_metrics(evs, 64U, pool, pres.selected_guards, pres.rounds, &p_fp, &p_ben,
                             &p_tp, &p_mal);
    if (check(p_fp == 0U && p_tp == 32U, "eval_policy_metrics")) {
        return 1;
    }

    /* 4. Varlen lift test: clean vs noise */
    math_varlen_result_t vr_clean, vr_noise;
    memset(&vr_clean, 0, sizeof(vr_clean));
    memset(&vr_noise, 0, sizeof(vr_noise));
    if (check(math_varlen_lift_test(false, &vr_clean) && vr_clean.ok && vr_clean.roundtrip_ok &&
                  vr_clean.accepted && vr_clean.max_word_err == 0U,
              "varlen lift clean accepted") ||
        check(math_varlen_lift_test(true, &vr_noise) && !vr_noise.accepted,
              "varlen lift noise rejected")) {
        return 1;
    }

    printf("  [PASS] T2 cegar_host\n");
    return 0;
}

static int test_cegar_io(void) {
    char tmp_dir[128], csv_path[256], jsonl_path[256], r0_path[256], ebpf_path[256];
    char ebpf_wrap[256], r0_obj[256], ebpf_obj[256];
    snprintf(tmp_dir, sizeof(tmp_dir), "build/test_math_cegar_io_%ld", (long)getpid());
    snprintf(csv_path, sizeof(csv_path), "%s/sample.csv", tmp_dir);
    snprintf(jsonl_path, sizeof(jsonl_path), "%s/sample.jsonl", tmp_dir);
    snprintf(r0_path, sizeof(r0_path), "%s/ring0_filter.c", tmp_dir);
    snprintf(ebpf_path, sizeof(ebpf_path), "%s/ebpf_filter.c", tmp_dir);
    snprintf(ebpf_wrap, sizeof(ebpf_wrap), "%s/ebpf_wrap.c", tmp_dir);
    snprintf(r0_obj, sizeof(r0_obj), "%s/ring0_filter.o", tmp_dir);
    snprintf(ebpf_obj, sizeof(ebpf_obj), "%s/ebpf_wrap.o", tmp_dir);
    rm_rf_path(tmp_dir);
    if (check(mkdir(tmp_dir, 0755) == 0, "mkdir cegar io tmp dir")) {
        return 1;
    }

    /* Plant 1 noisy benign outlier (flag_a=1, flag_b=1, label=0) at index 16 alongside 16 clean
     * benign rows + 6 violations (odds-ratio >= 12). */
    const char *csv_data = "flag_a,flag_b,label_violation\n"
                           "0,0,0\n0,0,0\n0,0,0\n0,0,0\n"
                           "0,0,0\n0,0,0\n0,0,0\n0,0,0\n"
                           "1,0,0\n0,1,0\n1,0,0\n0,1,0\n"
                           "1,0,0\n0,1,0\n1,0,0\n0,1,0\n"
                           "1,1,0\n"
                           "1,1,1\n1,1,1\n1,1,1\n1,1,1\n1,1,1\n1,1,1\n";
    const char *jsonl_data = "{\"flag_a\":0,\"flag_b\":0,\"label_violation\":0}\n"
                             "{\"flag_a\":1,\"flag_b\":0,\"label_violation\":0}\n"
                             "{\"flag_a\":0,\"flag_b\":1,\"label_violation\":0}\n"
                             "{\"flag_a\":1,\"flag_b\":1,\"label_violation\":1}\n";
    if (check(write_text_file(csv_path, csv_data) && write_text_file(jsonl_path, jsonl_data),
              "write csv/jsonl fixtures")) {
        rm_rf_path(tmp_dir);
        return 1;
    }

    math_obs_storage_t st_csv, st_jsonl;
    math_obs_table_t tbl_csv, tbl_jsonl;
    memset(&st_csv, 0, sizeof(st_csv));
    memset(&st_jsonl, 0, sizeof(st_jsonl));
    memset(&tbl_csv, 0, sizeof(tbl_csv));
    memset(&tbl_jsonl, 0, sizeof(tbl_jsonl));

    if (check(math_obs_load_csv(csv_path, NULL, &st_csv, &tbl_csv) &&
                  (tbl_csv.num_samples == 23U) && (tbl_csv.num_features == 2U),
              "load CSV") ||
        check(math_obs_load_jsonl(jsonl_path, NULL, &st_jsonl, &tbl_jsonl) &&
                  (tbl_jsonl.num_samples == 4U) && (tbl_jsonl.num_features == 2U),
              "load JSONL")) {
        rm_rf_path(tmp_dir);
        return 1;
    }

    /* Noisy CEGAR quarantines the single planted contradictory row (index 16) */
    math_noisy_policy_t npol;
    memset(&npol, 0, sizeof(npol));
    if (check(math_cegar_compile_obs_noisy(&tbl_csv, 2U, &npol), "compile noisy CSV") ||
        check(npol.closed && npol.quarantined_count == 1U && npol.quarantined_indices[0] == 16U &&
                  npol.policy.train_fp == 0U && npol.policy.train_tp == npol.policy.train_mal &&
                  npol.policy.train_mal == 6U,
              "quarantined planted noise")) {
        rm_rf_path(tmp_dir);
        return 1;
    }

    /* Reject shuffled/high-noise labels even when max_quarantine > 0 */
    math_obs_row_t shuf_rows[16];
    for (uint32_t i = 0U; i < 16U; i++) {
        shuf_rows[i].feat_bits = (uint64_t)(i & 1U);
        shuf_rows[i].label_violation = (uint8_t)((i >> 1U) & 1U);
    }
    const char *shuf_names[2] = {"flag_a", "flag_b"};
    math_obs_table_t tbl_shuf = {shuf_rows, 16U, 2U, 2U, shuf_names};
    math_noisy_policy_t npol_fail;
    memset(&npol_fail, 0, sizeof(npol_fail));
    if (check(!math_cegar_compile_obs_noisy(&tbl_shuf, 4U, &npol_fail) || !npol_fail.closed,
              "reject shuffled labels beyond quarantine budget")) {
        rm_rf_path(tmp_dir);
        return 1;
    }

    /* Emit Ring-0 filter C & eBPF filter C and verify markers + clean compilation */
    const uint64_t merkle = UINT64_C(0x1122334455667788);
    if (check(math_emit_ring0_filter_c(&npol.policy, tbl_csv.feature_names, "test_r0", merkle,
                                       r0_path),
              "emit ring0 filter C") ||
        check(math_emit_ebpf_filter_c(&npol.policy, tbl_csv.feature_names, "test_eb", merkle,
                                      ebpf_path),
              "emit ebpf filter C")) {
        rm_rf_path(tmp_dir);
        return 1;
    }

    char code_buf[16384];
    size_t code_len = 0U;
    bool r0_markers = read_text_file(r0_path, code_buf, sizeof(code_buf), &code_len) &&
                      (strstr(code_buf, "test_r0_allow") != NULL) &&
                      (strstr(code_buf, "Merkle: 0x1122334455667788") != NULL);
    bool ebpf_markers = read_text_file(ebpf_path, code_buf, sizeof(code_buf), &code_len) &&
                        (strstr(code_buf, "__always_inline") != NULL) &&
                        (strstr(code_buf, "test_eb_ebpf_allow") != NULL) &&
                        (strstr(code_buf, "Merkle: 0x1122334455667788") != NULL);
    if (check(r0_markers && ebpf_markers, "generated filter C contains expected markers")) {
        rm_rf_path(tmp_dir);
        return 1;
    }

    const char *wrap_src =
        "#include <stdint.h>\n"
        "typedef uint64_t __u64;\n"
        "#include \"ebpf_filter.c\"\n"
        "int ebpf_smoke_call(void) { return test_eb_ebpf_allow(0ULL) ? 1 : 0; }\n";
    if (check(write_text_file(ebpf_wrap, wrap_src), "write ebpf wrapper")) {
        rm_rf_path(tmp_dir);
        return 1;
    }

    char inc_flag[280];
    snprintf(inc_flag, sizeof(inc_flag), "-I%s", tmp_dir);
    char *cc_r0[] = {
        "cc",      "-std=c17",   "-O2", "-ffreestanding", "-fno-builtin", "-Wall", "-Wextra",
        "-Werror", "-Wpedantic", "-c",  r0_path,          "-o",           r0_obj,  NULL};
    char *cc_ebpf[] = {"cc",     "-std=c17", "-O2",     "-Wall", "-Wextra", "-Werror", "-Wpedantic",
                       inc_flag, "-c",       ebpf_wrap, "-o",    ebpf_obj,  NULL};
    if (check(run_argv(cc_r0) == 0 && run_argv(cc_ebpf) == 0,
              "generated Ring-0 and eBPF C compile cleanly")) {
        rm_rf_path(tmp_dir);
        return 1;
    }

    rm_rf_path(tmp_dir);
    printf("  [PASS] T3 cegar_io\n");
    return 0;
}

int main(void) {
    printf("Running MATH libmath_host.a black-box acceptance tests...\n");
    if (test_hensel_ring0() != 0 || test_cegar_host() != 0 || test_cegar_io() != 0) {
        return 1;
    }
    printf("MATH_HOST_TEST_PASS (3/3)\n");
    return 0;
}
