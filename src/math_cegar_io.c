/* SPDX-License-Identifier: MIT */
#include "math_cegar_io.h"

#include "flow_prim.h"
#include "math_cegar_ring0.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ============================================================================
 * Pure-C17 Zero-Float Helpers
 * ============================================================================ */

typedef struct {
    bool has_thresh;
    uint8_t op;
    int64_t thr;
} col_rule_t;

typedef struct {
    const char *buf;
    size_t len;
    size_t pos;
} text_cur_t;

static bool is_space_ch(char ch) {
    return ch == ' ' || ch == '\t';
}

static bool is_ident_start(char ch) {
    return (ch >= 'a' && ch <= 'z') || (ch >= 'A' && ch <= 'Z') || ch == '_';
}

static bool is_ident_char(char ch) {
    return is_ident_start(ch) || (ch >= '0' && ch <= '9');
}

static bool is_safe_comment_char(char ch) {
    return is_ident_char(ch) || ch == '>' || ch == '<' || ch == '=' || ch == '!' || ch == '-' ||
           ch == '.' || ch == ':';
}

static bool read_line_strict(FILE *fp, char *buf, size_t cap, size_t *io_total_bytes,
                             size_t *out_len, bool *out_eof) {
    size_t n = 0U;
    bool got_any = false;
    *out_eof = false;
    *out_len = 0U;
    for (;;) {
        int ch = fgetc(fp);
        if (ch == EOF) {
            if (ferror(fp)) {
                return false;
            }
            if (!got_any) {
                *out_eof = true;
                return true;
            }
            break;
        }
        got_any = true;
        if (*io_total_bytes >= MATH_OBS_IO_MAX_FILE) {
            return false;
        }
        (*io_total_bytes)++;
        if (ch == '\0') {
            return false;
        }
        if (ch == '\n') {
            break;
        }
        if (n + 1U >= cap) {
            return false;
        }
        buf[n++] = (char)ch;
    }
    if (n > 0U && buf[n - 1U] == '\r') {
        n--;
    }
    buf[n] = '\0';
    *out_len = n;
    return true;
}

static bool is_blank_line(const char *buf, size_t len) {
    for (size_t i = 0U; i < len; i++) {
        if (!is_space_ch(buf[i])) {
            return false;
        }
    }
    return true;
}

static bool parse_i64_strict(const char *s, size_t len, int64_t *out_val) {
    if (s == NULL || len == 0U || out_val == NULL) {
        return false;
    }
    size_t i = 0U;
    bool neg = false;
    if (s[0] == '-') {
        neg = true;
        i = 1U;
    } else if (s[0] == '+') {
        i = 1U;
    }
    if (i >= len) {
        return false;
    }
    uint64_t mag = 0U;
    uint64_t limit = neg ? UINT64_C(9223372036854775808) : UINT64_C(9223372036854775807);
    for (; i < len; i++) {
        char ch = s[i];
        if (ch < '0' || ch > '9') {
            return false;
        }
        uint64_t d = (uint64_t)(unsigned char)(ch - '0');
        if (mag > (limit - d) / UINT64_C(10)) {
            return false;
        }
        mag = mag * UINT64_C(10) + d;
    }
    if (neg) {
        if (mag == UINT64_C(9223372036854775808)) {
            *out_val = INT64_MIN;
        } else {
            *out_val = -(int64_t)mag;
        }
    } else {
        *out_val = (int64_t)mag;
    }
    return true;
}

static bool parse_binary_str(const char *s, size_t len, bool allow_words, uint8_t *out_bit) {
    if (len == 1U && s[0] == '0') {
        *out_bit = 0U;
        return true;
    }
    if (len == 1U && s[0] == '1') {
        *out_bit = 1U;
        return true;
    }
    if (allow_words && len == 5U && memcmp(s, "false", 5U) == 0) {
        *out_bit = 0U;
        return true;
    }
    if (allow_words && len == 4U && memcmp(s, "true", 4U) == 0) {
        *out_bit = 1U;
        return true;
    }
    return false;
}

static uint8_t eval_cmp_i64(int64_t val, uint8_t op, int64_t thr) {
    switch (op) {
    case MATH_OBS_CMP_GE:
        return (val >= thr) ? 1U : 0U;
    case MATH_OBS_CMP_GT:
        return (val > thr) ? 1U : 0U;
    case MATH_OBS_CMP_LE:
        return (val <= thr) ? 1U : 0U;
    case MATH_OBS_CMP_LT:
        return (val < thr) ? 1U : 0U;
    case MATH_OBS_CMP_EQ:
        return (val == thr) ? 1U : 0U;
    case MATH_OBS_CMP_NE:
        return (val != thr) ? 1U : 0U;
    default:
        return 0U;
    }
}

static bool parse_embedded_thresh(const char *name, size_t len, col_rule_t *out_rule) {
    memset(out_rule, 0, sizeof(*out_rule));
    for (size_t i = 1U; i < len; i++) {
        uint8_t op = 0U;
        size_t op_len = 0U;
        if (i + 1U < len) {
            if (name[i] == '>' && name[i + 1U] == '=') {
                op = (uint8_t)MATH_OBS_CMP_GE;
                op_len = 2U;
            } else if (name[i] == '<' && name[i + 1U] == '=') {
                op = (uint8_t)MATH_OBS_CMP_LE;
                op_len = 2U;
            } else if (name[i] == '=' && name[i + 1U] == '=') {
                op = (uint8_t)MATH_OBS_CMP_EQ;
                op_len = 2U;
            } else if (name[i] == '!' && name[i + 1U] == '=') {
                op = (uint8_t)MATH_OBS_CMP_NE;
                op_len = 2U;
            }
        }
        if (op_len == 0U) {
            if (name[i] == '>') {
                op = (uint8_t)MATH_OBS_CMP_GT;
                op_len = 1U;
            } else if (name[i] == '<') {
                op = (uint8_t)MATH_OBS_CMP_LT;
                op_len = 1U;
            }
        }
        if (op_len > 0U) {
            size_t rhs_pos = i + op_len;
            int64_t thr = 0;
            if (rhs_pos < len && parse_i64_strict(&name[rhs_pos], len - rhs_pos, &thr)) {
                out_rule->has_thresh = true;
                out_rule->op = op;
                out_rule->thr = thr;
                return true;
            }
            return false;
        }
    }
    return false;
}

static bool is_auto_label_name(const char *name) {
    return strcmp(name, "label_violation") == 0 || strcmp(name, "label_malicious") == 0 ||
           strcmp(name, "violation") == 0 || strcmp(name, "label") == 0;
}

static bool is_label_col(const math_obs_load_opts_t *opts, const char *name) {
    if (opts != NULL && opts->label_col != NULL && opts->label_col[0] != '\0') {
        return strcmp(name, opts->label_col) == 0;
    }
    return is_auto_label_name(name);
}

static bool validate_opts(const math_obs_load_opts_t *opts, uint8_t *out_arity) {
    *out_arity = 2U;
    if (opts == NULL) {
        return true;
    }
    if (opts->max_arity != 0U && opts->max_arity != 1U && opts->max_arity != 2U) {
        return false;
    }
    *out_arity = (opts->max_arity == 0U) ? 2U : opts->max_arity;
    if (opts->num_thresholds > FLOW_OBS_MAX_FEATURES) {
        return false;
    }
    if (opts->num_thresholds > 0U && opts->thresholds == NULL) {
        return false;
    }
    uint32_t nt = (uint32_t)opts->num_thresholds;
    for (uint32_t i = 0U; i < nt; i++) {
        const math_obs_thresh_t *ti = &opts->thresholds[i];
        if (ti->col_name == NULL || ti->col_name[0] == '\0' || ti->op > MATH_OBS_CMP_NE) {
            return false;
        }
        for (uint32_t j = i + 1U; j < nt; j++) {
            if (strcmp(ti->col_name, opts->thresholds[j].col_name) == 0) {
                return false;
            }
        }
    }
    return true;
}

static bool resolve_col_rules(const math_obs_load_opts_t *opts, const math_obs_storage_t *st,
                              col_rule_t rules[FLOW_OBS_MAX_FEATURES]) {
    uint32_t nf = (uint32_t)st->num_features;
    uint32_t nt = (opts != NULL) ? (uint32_t)opts->num_thresholds : 0U;
    uint64_t matched = 0U;
    for (uint32_t f = 0U; f < nf; f++) {
        memset(&rules[f], 0, sizeof(rules[f]));
        bool hit_opt = false;
        for (uint32_t t = 0U; t < nt; t++) {
            if (strcmp(st->names[f], opts->thresholds[t].col_name) == 0) {
                rules[f].has_thresh = true;
                rules[f].op = opts->thresholds[t].op;
                rules[f].thr = opts->thresholds[t].threshold;
                matched |= (UINT64_C(1) << t);
                hit_opt = true;
                break;
            }
        }
        if (!hit_opt) {
            (void)parse_embedded_thresh(st->names[f], strlen(st->names[f]), &rules[f]);
        }
    }
    if (nt > 0U) {
        uint64_t expected = (nt >= 64U) ? UINT64_MAX : ((UINT64_C(1) << nt) - UINT64_C(1));
        if (matched != expected) {
            return false;
        }
    }
    return true;
}

static bool eval_text_cell(const char *s, size_t len, const col_rule_t *rule, bool allow_words,
                           uint8_t *out_bit) {
    if (rule != NULL && rule->has_thresh) {
        int64_t v = 0;
        if (!parse_i64_strict(s, len, &v)) {
            return false;
        }
        *out_bit = eval_cmp_i64(v, rule->op, rule->thr);
        return true;
    }
    return parse_binary_str(s, len, allow_words, out_bit);
}

static bool copy_name_checked(const char *src, size_t len, char dst[MATH_OBS_MAX_NAME_LEN]) {
    if (len == 0U || len >= MATH_OBS_MAX_NAME_LEN) {
        return false;
    }
    for (size_t i = 0U; i < len; i++) {
        if ((unsigned char)src[i] < 0x20U) {
            return false;
        }
    }
    memcpy(dst, src, len);
    dst[len] = '\0';
    return true;
}

static int32_t find_feature_idx(const math_obs_storage_t *st, const char *name) {
    uint32_t nf = (uint32_t)st->num_features;
    for (uint32_t f = 0U; f < nf; f++) {
        if (strcmp(st->names[f], name) == 0) {
            return (int32_t)f;
        }
    }
    return -1;
}

static void bind_storage_table(math_obs_storage_t *st, math_obs_table_t *out_table) {
    uint32_t nf = (uint32_t)st->num_features;
    for (uint32_t f = 0U; f < nf; f++) {
        st->name_ptrs[f] = st->names[f];
    }
    out_table->rows = st->rows;
    out_table->num_samples = st->num_samples;
    out_table->num_features = st->num_features;
    out_table->max_arity = st->max_arity;
    out_table->feature_names = st->name_ptrs;
}

static void clear_outputs(math_obs_storage_t *st, math_obs_table_t *out_table) {
    if (st != NULL) {
        memset(st, 0, sizeof(*st));
    }
    if (out_table != NULL) {
        memset(out_table, 0, sizeof(*out_table));
    }
}

/* ============================================================================
 * 1a. Strict Pure-C17 CSV Loader
 * ============================================================================ */

static bool csv_next_field(text_cur_t *cur, char *out, size_t out_cap, size_t *out_len,
                           bool *out_last) {
    size_t len = 0U;
    *out_len = 0U;
    *out_last = false;
    if (cur->pos > cur->len) {
        return false;
    }
    if (cur->pos < cur->len && cur->buf[cur->pos] == '"') {
        cur->pos++;
        bool closed = false;
        while (cur->pos < cur->len) {
            char ch = cur->buf[cur->pos++];
            if (ch == '"') {
                if (cur->pos < cur->len && cur->buf[cur->pos] == '"') {
                    if (len + 1U >= out_cap) {
                        return false;
                    }
                    out[len++] = '"';
                    cur->pos++;
                } else {
                    closed = true;
                    break;
                }
            } else {
                if (len + 1U >= out_cap) {
                    return false;
                }
                out[len++] = ch;
            }
        }
        if (!closed) {
            return false;
        }
        if (cur->pos == cur->len) {
            *out_last = true;
        } else if (cur->buf[cur->pos] == ',') {
            cur->pos++;
        } else {
            return false;
        }
    } else {
        size_t start = cur->pos;
        while (cur->pos < cur->len && cur->buf[cur->pos] != ',') {
            if (cur->buf[cur->pos] == '"') {
                return false;
            }
            cur->pos++;
        }
        size_t end = cur->pos;
        if (end - start + 1U > out_cap) {
            return false;
        }
        len = end - start;
        if (len > 0U) {
            memcpy(out, &cur->buf[start], len);
        }
        if (cur->pos == cur->len) {
            *out_last = true;
        } else {
            cur->pos++;
        }
    }
    out[len] = '\0';
    *out_len = len;
    return true;
}

static void trim_ws_span(const char *s, size_t len, const char **out_s, size_t *out_len) {
    size_t a = 0U;
    size_t b = len;
    while (a < b && is_space_ch(s[a])) {
        a++;
    }
    while (b > a && is_space_ch(s[b - 1U])) {
        b--;
    }
    *out_s = &s[a];
    *out_len = b - a;
}

bool math_obs_load_csv(const char *path, const math_obs_load_opts_t *opts,
                       math_obs_storage_t *storage, math_obs_table_t *out_table) {
    clear_outputs(storage, out_table);
    uint8_t arity = 2U;
    if (path == NULL || path[0] == '\0' || storage == NULL || out_table == NULL ||
        !validate_opts(opts, &arity)) {
        return false;
    }
    FILE *fp = fopen(path, "rb");
    if (fp == NULL) {
        return false;
    }

    char line[MATH_OBS_IO_MAX_LINE];
    char cell[MATH_OBS_MAX_NAME_LEN];
    size_t total_bytes = 0U;
    size_t line_len = 0U;
    bool eof = false;
    bool ok = read_line_strict(fp, line, sizeof(line), &total_bytes, &line_len, &eof) && !eof &&
              line_len > 0U;

    uint32_t header_cols = 0U;
    uint32_t col_to_feat[FLOW_OBS_MAX_FEATURES + 1U];
    uint32_t label_col_idx = UINT32_MAX;
    col_rule_t rules[FLOW_OBS_MAX_FEATURES];
    memset(rules, 0, sizeof(rules));

    if (ok) {
        text_cur_t cur = {line, line_len, 0U};
        for (;;) {
            size_t clen = 0U;
            bool last = false;
            if (header_cols >= FLOW_OBS_MAX_FEATURES + 1U ||
                !csv_next_field(&cur, cell, sizeof(cell), &clen, &last)) {
                ok = false;
                break;
            }
            const char *ts = cell;
            size_t tlen = clen;
            trim_ws_span(cell, clen, &ts, &tlen);
            char name[MATH_OBS_MAX_NAME_LEN];
            if (!copy_name_checked(ts, tlen, name)) {
                ok = false;
                break;
            }
            if (is_label_col(opts, name)) {
                if (label_col_idx != UINT32_MAX) {
                    ok = false;
                    break;
                }
                label_col_idx = header_cols;
                col_to_feat[header_cols] = UINT32_MAX;
                memcpy(storage->label_name, name, tlen + 1U);
            } else {
                if (storage->num_features >= FLOW_OBS_MAX_FEATURES ||
                    find_feature_idx(storage, name) >= 0) {
                    ok = false;
                    break;
                }
                uint32_t fi = (uint32_t)storage->num_features;
                memcpy(storage->names[fi], name, tlen + 1U);
                col_to_feat[header_cols] = fi;
                storage->num_features = (uint8_t)(fi + 1U);
            }
            header_cols++;
            if (last) {
                break;
            }
        }
    }

    if (ok) {
        ok = (label_col_idx != UINT32_MAX) && (storage->num_features > 0U) &&
             resolve_col_rules(opts, storage, rules);
    }

    uint32_t nrows = 0U;
    bool saw_blank = false;
    while (ok) {
        if (!read_line_strict(fp, line, sizeof(line), &total_bytes, &line_len, &eof)) {
            ok = false;
            break;
        }
        if (eof) {
            break;
        }
        if (is_blank_line(line, line_len)) {
            saw_blank = true;
            continue;
        }
        if (saw_blank || nrows >= FLOW_OBS_MAX_SAMPLES) {
            ok = false;
            break;
        }
        text_cur_t cur = {line, line_len, 0U};
        uint64_t feat_bits = 0U;
        uint8_t label_bit = 0U;
        uint32_t col = 0U;
        for (;;) {
            size_t clen = 0U;
            bool last = false;
            if (col >= header_cols || !csv_next_field(&cur, cell, sizeof(cell), &clen, &last)) {
                ok = false;
                break;
            }
            const char *ts = cell;
            size_t tlen = clen;
            trim_ws_span(cell, clen, &ts, &tlen);
            uint8_t bit = 0U;
            if (col == label_col_idx) {
                if (!parse_binary_str(ts, tlen, true, &bit)) {
                    ok = false;
                    break;
                }
                label_bit = bit;
            } else {
                uint32_t fi = col_to_feat[col];
                if (fi >= FLOW_OBS_MAX_FEATURES ||
                    !eval_text_cell(ts, tlen, &rules[fi], true, &bit)) {
                    ok = false;
                    break;
                }
                if (bit != 0U) {
                    feat_bits |= (UINT64_C(1) << fi);
                }
            }
            col++;
            if (last) {
                break;
            }
        }
        if (!ok || col != header_cols) {
            ok = false;
            break;
        }
        storage->rows[nrows].feat_bits = feat_bits;
        storage->rows[nrows].label_violation = label_bit;
        memset(storage->rows[nrows].pad, 0, sizeof(storage->rows[nrows].pad));
        nrows++;
    }

    if (fclose(fp) != 0) {
        ok = false;
    }
    if (!ok || nrows == 0U) {
        clear_outputs(storage, out_table);
        return false;
    }
    storage->num_samples = (uint16_t)nrows;
    storage->max_arity = arity;
    bind_storage_table(storage, out_table);
    return true;
}

/* ============================================================================
 * 1b. Strict Pure-C17 JSONL Loader
 * ============================================================================ */

static void json_skip_ws(text_cur_t *cur) {
    while (cur->pos < cur->len && is_space_ch(cur->buf[cur->pos])) {
        cur->pos++;
    }
}

static bool json_parse_string(text_cur_t *cur, char *out, size_t out_cap, size_t *out_len) {
    if (cur->pos >= cur->len || cur->buf[cur->pos] != '"') {
        return false;
    }
    cur->pos++;
    size_t len = 0U;
    while (cur->pos < cur->len) {
        unsigned char uch = (unsigned char)cur->buf[cur->pos++];
        if (uch == '"') {
            out[len] = '\0';
            *out_len = len;
            return true;
        }
        if (uch < 0x20U) {
            return false;
        }
        char emit = (char)uch;
        if (uch == '\\') {
            if (cur->pos >= cur->len) {
                return false;
            }
            char esc = cur->buf[cur->pos++];
            switch (esc) {
            case '"':
                emit = '"';
                break;
            case '\\':
                emit = '\\';
                break;
            case '/':
                emit = '/';
                break;
            case 'b':
                emit = '\b';
                break;
            case 'f':
                emit = '\f';
                break;
            case 'n':
                emit = '\n';
                break;
            case 'r':
                emit = '\r';
                break;
            case 't':
                emit = '\t';
                break;
            default:
                return false;
            }
        }
        if (len + 1U >= out_cap) {
            return false;
        }
        out[len++] = emit;
    }
    return false;
}

static bool json_parse_scalar(text_cur_t *cur, bool *out_is_bool, uint8_t *out_bool,
                              int64_t *out_int) {
    *out_is_bool = false;
    *out_bool = 0U;
    *out_int = 0;
    json_skip_ws(cur);
    if (cur->pos >= cur->len) {
        return false;
    }
    if (cur->len - cur->pos >= 4U && memcmp(&cur->buf[cur->pos], "true", 4U) == 0) {
        cur->pos += 4U;
        *out_is_bool = true;
        *out_bool = 1U;
        return true;
    }
    if (cur->len - cur->pos >= 5U && memcmp(&cur->buf[cur->pos], "false", 5U) == 0) {
        cur->pos += 5U;
        *out_is_bool = true;
        *out_bool = 0U;
        return true;
    }
    size_t start = cur->pos;
    if (cur->buf[cur->pos] == '-') {
        cur->pos++;
        if (cur->pos >= cur->len) {
            return false;
        }
    }
    if (cur->buf[cur->pos] == '0') {
        cur->pos++;
        if (cur->pos < cur->len && cur->buf[cur->pos] >= '0' && cur->buf[cur->pos] <= '9') {
            return false;
        }
    } else if (cur->buf[cur->pos] >= '1' && cur->buf[cur->pos] <= '9') {
        while (cur->pos < cur->len && cur->buf[cur->pos] >= '0' && cur->buf[cur->pos] <= '9') {
            cur->pos++;
        }
    } else {
        return false;
    }
    if (cur->pos < cur->len &&
        (cur->buf[cur->pos] == '.' || cur->buf[cur->pos] == 'e' || cur->buf[cur->pos] == 'E')) {
        return false;
    }
    return parse_i64_strict(&cur->buf[start], cur->pos - start, out_int);
}

static bool eval_json_scalar(bool is_bool, uint8_t bval, int64_t ival, const col_rule_t *rule,
                             uint8_t *out_bit) {
    if (rule != NULL && rule->has_thresh) {
        if (is_bool) {
            return false;
        }
        *out_bit = eval_cmp_i64(ival, rule->op, rule->thr);
        return true;
    }
    if (is_bool) {
        *out_bit = bval;
        return true;
    }
    if (ival == 0 || ival == 1) {
        *out_bit = (uint8_t)ival;
        return true;
    }
    return false;
}

bool math_obs_load_jsonl(const char *path, const math_obs_load_opts_t *opts,
                         math_obs_storage_t *storage, math_obs_table_t *out_table) {
    clear_outputs(storage, out_table);
    uint8_t arity = 2U;
    if (path == NULL || path[0] == '\0' || storage == NULL || out_table == NULL ||
        !validate_opts(opts, &arity)) {
        return false;
    }
    FILE *fp = fopen(path, "rb");
    if (fp == NULL) {
        return false;
    }

    char line[MATH_OBS_IO_MAX_LINE];
    char key[MATH_OBS_MAX_NAME_LEN];
    col_rule_t rules[FLOW_OBS_MAX_FEATURES];
    memset(rules, 0, sizeof(rules));
    bool schema_ready = false;
    bool saw_blank = false;
    size_t total_bytes = 0U;
    uint32_t nrows = 0U;
    uint64_t all_feat_mask = 0U;
    bool ok = true;

    while (ok) {
        size_t line_len = 0U;
        bool eof = false;
        if (!read_line_strict(fp, line, sizeof(line), &total_bytes, &line_len, &eof)) {
            ok = false;
            break;
        }
        if (eof) {
            break;
        }
        if (is_blank_line(line, line_len)) {
            saw_blank = true;
            continue;
        }
        if (saw_blank || nrows >= FLOW_OBS_MAX_SAMPLES) {
            ok = false;
            break;
        }

        text_cur_t cur = {line, line_len, 0U};
        json_skip_ws(&cur);
        if (cur.pos >= cur.len || cur.buf[cur.pos] != '{') {
            ok = false;
            break;
        }
        cur.pos++;
        json_skip_ws(&cur);
        if (cur.pos >= cur.len || cur.buf[cur.pos] == '}') {
            ok = false;
            break;
        }

        uint64_t feat_bits = 0U;
        uint64_t seen_feats = 0U;
        uint8_t label_bit = 0U;
        bool seen_label = false;

        /* On row 0, defer rule resolution until all keys are discovered so key order is free. */
        uint32_t row0_n = 0U;
        bool row0_is_bool[FLOW_OBS_MAX_FEATURES];
        uint8_t row0_bool[FLOW_OBS_MAX_FEATURES];
        int64_t row0_int[FLOW_OBS_MAX_FEATURES];
        memset(row0_is_bool, 0, sizeof(row0_is_bool));
        memset(row0_bool, 0, sizeof(row0_bool));
        memset(row0_int, 0, sizeof(row0_int));

        for (;;) {
            json_skip_ws(&cur);
            size_t klen = 0U;
            if (!json_parse_string(&cur, key, sizeof(key), &klen) || klen == 0U) {
                ok = false;
                break;
            }
            json_skip_ws(&cur);
            if (cur.pos >= cur.len || cur.buf[cur.pos] != ':') {
                ok = false;
                break;
            }
            cur.pos++;
            bool is_bool = false;
            uint8_t bval = 0U;
            int64_t ival = 0;
            if (!json_parse_scalar(&cur, &is_bool, &bval, &ival)) {
                ok = false;
                break;
            }
            if (is_label_col(opts, key)) {
                if (seen_label || !eval_json_scalar(is_bool, bval, ival, NULL, &label_bit)) {
                    ok = false;
                    break;
                }
                if (!schema_ready) {
                    memcpy(storage->label_name, key, klen + 1U);
                } else if (strcmp(storage->label_name, key) != 0) {
                    ok = false;
                    break;
                }
                seen_label = true;
            } else if (!schema_ready) {
                if (row0_n >= FLOW_OBS_MAX_FEATURES || find_feature_idx(storage, key) >= 0) {
                    ok = false;
                    break;
                }
                if (!copy_name_checked(key, klen, storage->names[row0_n])) {
                    ok = false;
                    break;
                }
                storage->num_features = (uint8_t)(row0_n + 1U);
                row0_is_bool[row0_n] = is_bool;
                row0_bool[row0_n] = bval;
                row0_int[row0_n] = ival;
                row0_n++;
            } else {
                int32_t fi = find_feature_idx(storage, key);
                if (fi < 0) {
                    ok = false;
                    break;
                }
                uint32_t ufi = (uint32_t)fi;
                uint64_t fbit = UINT64_C(1) << ufi;
                uint8_t bit = 0U;
                if ((seen_feats & fbit) != 0U ||
                    !eval_json_scalar(is_bool, bval, ival, &rules[ufi], &bit)) {
                    ok = false;
                    break;
                }
                seen_feats |= fbit;
                if (bit != 0U) {
                    feat_bits |= fbit;
                }
            }
            json_skip_ws(&cur);
            if (cur.pos >= cur.len) {
                ok = false;
                break;
            }
            if (cur.buf[cur.pos] == ',') {
                cur.pos++;
                continue;
            }
            if (cur.buf[cur.pos] == '}') {
                cur.pos++;
                break;
            }
            ok = false;
            break;
        }
        if (ok) {
            json_skip_ws(&cur);
            if (cur.pos != cur.len || !seen_label) {
                ok = false;
            }
        }
        if (!ok) {
            break;
        }
        if (!schema_ready) {
            if (storage->num_features == 0U || !resolve_col_rules(opts, storage, rules)) {
                ok = false;
                break;
            }
            uint32_t nf = (uint32_t)storage->num_features;
            all_feat_mask = (nf >= 64U) ? UINT64_MAX : ((UINT64_C(1) << nf) - UINT64_C(1));
            for (uint32_t f = 0U; f < nf; f++) {
                uint8_t bit = 0U;
                if (!eval_json_scalar(row0_is_bool[f], row0_bool[f], row0_int[f], &rules[f],
                                      &bit)) {
                    ok = false;
                    break;
                }
                if (bit != 0U) {
                    feat_bits |= (UINT64_C(1) << f);
                }
            }
            if (!ok) {
                break;
            }
            schema_ready = true;
        } else if (seen_feats != all_feat_mask) {
            ok = false;
            break;
        }
        storage->rows[nrows].feat_bits = feat_bits;
        storage->rows[nrows].label_violation = label_bit;
        memset(storage->rows[nrows].pad, 0, sizeof(storage->rows[nrows].pad));
        nrows++;
    }

    if (fclose(fp) != 0) {
        ok = false;
    }
    if (!ok || nrows == 0U || !schema_ready) {
        clear_outputs(storage, out_table);
        return false;
    }
    storage->num_samples = (uint16_t)nrows;
    storage->max_arity = arity;
    bind_storage_table(storage, out_table);
    return true;
}

/* ============================================================================
 * 2. Noise-Tolerant / Outlier-Quarantine CEGAR Compiler
 * ============================================================================ */

static void
compute_guard_hits(const uint64_t feat_benign[FLOW_OBS_MAX_FEATURES][FLOW_OBS_MAX_WORDS],
                   const uint64_t feat_viol[FLOW_OBS_MAX_FEATURES][FLOW_OBS_MAX_WORDS],
                   uint32_t nwords, uint32_t a, uint32_t b, uint32_t fp_limit, uint32_t *out_fp,
                   uint32_t *out_vb) {
    uint32_t fp = 0U;
    uint32_t vb = 0U;
    for (uint32_t w = 0U; w < nwords; w++) {
        uint64_t bm = feat_benign[a][w];
        uint64_t vm = feat_viol[a][w];
        if (a != b) {
            bm &= feat_benign[b][w];
            vm &= feat_viol[b][w];
        }
        fp += math_cegar_popcount_u64(bm);
        if (fp > fp_limit) {
            *out_fp = fp;
            *out_vb = 0U;
            return;
        }
        vb += math_cegar_popcount_u64(vm);
    }
    *out_fp = fp;
    *out_vb = vb;
}

static uint64_t hash_noisy_policy(const math_noisy_policy_t *res) {
    uint8_t buf[sizeof(res->policy.guards) + sizeof(res->quarantined_indices) + 16U];
    size_t pos = 0U;
    buf[pos++] = res->closed ? 1U : 0U;
    buf[pos++] = res->policy.num_features;
    for (uint32_t i = 0U; i < 4U; i++) {
        buf[pos++] = (uint8_t)((res->policy.rounds >> (i * 8U)) & 0xFFU);
    }
    for (uint32_t i = 0U; i < 4U; i++) {
        buf[pos++] = (uint8_t)((res->quarantined_count >> (i * 8U)) & 0xFFU);
    }
    for (uint32_t r = 0U; r < res->policy.rounds && r < FLOW_OBS_MAX_ROUNDS; r++) {
        buf[pos++] = res->policy.guards[r].feat_a;
        buf[pos++] = res->policy.guards[r].feat_b;
    }
    for (uint32_t q = 0U; q < res->quarantined_count && q < MATH_OBS_MAX_QUARANTINE; q++) {
        buf[pos++] = (uint8_t)(res->quarantined_indices[q] & 0xFFU);
        buf[pos++] = (uint8_t)(((uint32_t)res->quarantined_indices[q] >> 8U) & 0xFFU);
    }
    return flow_fnv1a64_bytes(buf, pos);
}

static void sort_u16_asc(uint16_t *arr, uint32_t count) {
    for (uint32_t i = 1U; i < count; i++) {
        uint16_t key = arr[i];
        uint32_t j = i;
        while (j > 0U && arr[j - 1U] > key) {
            arr[j] = arr[j - 1U];
            j--;
        }
        arr[j] = key;
    }
}

static bool compile_clean_subset(const math_obs_table_t *table, const uint8_t *is_quarantined,
                                 math_obs_row_t *scratch_rows, math_obs_policy_t *out_pol) {
    uint32_t cnt = (uint32_t)table->num_samples;
    uint32_t kept = 0U;
    for (uint32_t i = 0U; i < cnt; i++) {
        if (is_quarantined[i] == 0U) {
            scratch_rows[kept++] = table->rows[i];
        }
    }
    if (kept == 0U) {
        return false;
    }
    math_obs_table_t clean_tbl;
    clean_tbl.rows = scratch_rows;
    clean_tbl.num_samples = (uint16_t)kept;
    clean_tbl.num_features = table->num_features;
    clean_tbl.max_arity = table->max_arity;
    clean_tbl.feature_names = table->feature_names;
    return math_cegar_compile_obs(&clean_tbl, out_pol);
}

static void clear_masked_rows(uint64_t mat[FLOW_OBS_MAX_FEATURES][FLOW_OBS_MAX_WORDS], uint32_t nf,
                              uint32_t nwords, const uint64_t drop[FLOW_OBS_MAX_WORDS]) {
    for (uint32_t f = 0U; f < nf; f++) {
        for (uint32_t w = 0U; w < nwords; w++) {
            mat[f][w] &= ~drop[w];
        }
    }
}

bool math_cegar_compile_obs_noisy(const math_obs_table_t *table, uint16_t max_quarantine,
                                  math_noisy_policy_t *out_res) {
    if (out_res == NULL) {
        return false;
    }
    memset(out_res, 0, sizeof(*out_res));
    if (table == NULL || table->rows == NULL || table->num_samples == 0U ||
        table->num_samples > FLOW_OBS_MAX_SAMPLES || table->num_features == 0U ||
        table->num_features > FLOW_OBS_MAX_FEATURES ||
        (table->max_arity != 1U && table->max_arity != 2U) ||
        max_quarantine > MATH_OBS_MAX_QUARANTINE) {
        return false;
    }

    math_obs_policy_t strict_pol;
    if (!math_cegar_compile_obs(table, &strict_pol)) {
        return false;
    }
    if (strict_pol.closed || max_quarantine == 0U) {
        out_res->closed = strict_pol.closed;
        out_res->policy = strict_pol;
        out_res->base_mdl_bytes = strict_pol.mdl_bytes;
        out_res->total_mdl_bytes = strict_pol.mdl_bytes;
        out_res->raw_train_fp = strict_pol.train_fp;
        out_res->raw_train_benign = strict_pol.train_benign;
        out_res->raw_train_tp = strict_pol.train_tp;
        out_res->raw_train_mal = strict_pol.train_mal;
        out_res->policy_fnv64 = hash_noisy_policy(out_res);
        return true;
    }

    uint32_t cnt = (uint32_t)table->num_samples;
    uint32_t nf = (uint32_t)table->num_features;
    uint32_t nwords = (cnt + 63U) >> 6U;
    uint32_t q_budget = (uint32_t)max_quarantine;

    uint64_t (*feat_benign)[FLOW_OBS_MAX_WORDS] =
        (uint64_t (*)[FLOW_OBS_MAX_WORDS])calloc(FLOW_OBS_MAX_FEATURES, sizeof(*feat_benign));
    uint64_t (*feat_viol)[FLOW_OBS_MAX_WORDS] =
        (uint64_t (*)[FLOW_OBS_MAX_WORDS])calloc(FLOW_OBS_MAX_FEATURES, sizeof(*feat_viol));
    uint8_t *is_q = (uint8_t *)calloc((size_t)cnt, 1U);
    math_obs_row_t *scratch_rows = (math_obs_row_t *)calloc((size_t)cnt, sizeof(*scratch_rows));
    if (!feat_benign || !feat_viol || !is_q || !scratch_rows) {
        free(feat_benign);
        free(feat_viol);
        free(is_q);
        free(scratch_rows);
        return false;
    }

    uint32_t active_benign = 0U;
    uint32_t cur_rem = 0U;
    for (uint32_t i = 0U; i < cnt; i++) {
        uint64_t bits = table->rows[i].feat_bits;
        uint32_t w = i >> 6U;
        uint64_t mask = UINT64_C(1) << (i & 63U);
        if (table->rows[i].label_violation == 0U) {
            active_benign++;
            for (uint32_t f = 0U; f < nf; f++) {
                if (((bits >> f) & UINT64_C(1)) != 0U) {
                    feat_benign[f][w] |= mask;
                }
            }
        } else {
            /* Exclude violations already blocked by strict_pol. */
            if (!flow_obs_eval_chain_ring0(bits, strict_pol.guards, strict_pol.rounds)) {
                continue;
            }
            cur_rem++;
            for (uint32_t f = 0U; f < nf; f++) {
                if (((bits >> f) & UINT64_C(1)) != 0U) {
                    feat_viol[f][w] |= mask;
                }
            }
        }
    }

    uint32_t rounds = strict_pol.rounds;
    uint32_t q_count = 0U;
    uint64_t cur_cost_bits = (uint64_t)rounds * UINT64_C(16) + (uint64_t)cur_rem * UINT64_C(8);
    const uint64_t guard_cost_bits = UINT64_C(16);
    const uint64_t q_row_cost_bits = UINT64_C(16); /* 2 bytes per uint16_t index */

    while (rounds < FLOW_OBS_MAX_ROUNDS && cur_rem > 0U) {
        uint32_t rem_budget = (q_budget > q_count) ? (q_budget - q_count) : 0U;
        uint32_t best_a = 0U;
        uint32_t best_b = 0U;
        uint32_t best_fp = UINT32_MAX;
        uint32_t best_vb = 0U;
        uint64_t best_gain = 0U;
        bool found = false;

        /* First look for a pure 0-FP guard unlocked by earlier quarantines. */
        uint32_t pass_limit = (q_count > 0U) ? 2U : 1U;
        for (uint32_t pass = 0U; pass < pass_limit && !found; pass++) {
            bool pure_only = (q_count > 0U && pass == 0U);
            uint32_t fp_cap = pure_only ? 0U : rem_budget;
            if (!pure_only && rem_budget == 0U) {
                break;
            }
            for (uint32_t a = 0U; a < nf; a++) {
                uint32_t b_end = (table->max_arity == 2U) ? nf : (a + 1U);
                for (uint32_t b = a; b < b_end; b++) {
                    uint32_t fp = 0U;
                    uint32_t vb = 0U;
                    compute_guard_hits(feat_benign, feat_viol, nwords, a, b, fp_cap, &fp, &vb);
                    if (vb == 0U || fp > fp_cap) {
                        continue;
                    }
                    if (!pure_only) {
                        if (fp == 0U) {
                            continue;
                        }
                        /* Precision >= 80% and strong odds-ratio lift reject shuffled labels. */
                        if (vb < 4U * fp) {
                            continue;
                        }
                        if ((uint64_t)vb * (uint64_t)active_benign <
                            UINT64_C(12) * (uint64_t)fp * (uint64_t)cur_rem) {
                            continue;
                        }
                    }
                    uint64_t save_bits = (uint64_t)vb * UINT64_C(8);
                    uint64_t ovh_bits = guard_cost_bits + (uint64_t)fp * q_row_cost_bits;
                    if (save_bits <= ovh_bits) {
                        continue;
                    }
                    uint64_t gain = save_bits - ovh_bits;
                    if (!found || gain > best_gain ||
                        (gain == best_gain && (fp < best_fp || (fp == best_fp && vb > best_vb)))) {
                        found = true;
                        best_a = a;
                        best_b = b;
                        best_fp = fp;
                        best_vb = vb;
                        best_gain = gain;
                    }
                }
            }
        }

        if (!found || best_gain > cur_cost_bits) {
            break;
        }
        uint64_t next_cost_bits = cur_cost_bits - best_gain;
        if (!math_searu_accept_i64(-(int64_t)cur_cost_bits, 1U, -(int64_t)next_cost_bits, 1U)) {
            break;
        }

        uint64_t drop_b[FLOW_OBS_MAX_WORDS];
        uint64_t drop_v[FLOW_OBS_MAX_WORDS];
        for (uint32_t w = 0U; w < nwords; w++) {
            drop_b[w] = (best_a == best_b) ? feat_benign[best_a][w]
                                           : (feat_benign[best_a][w] & feat_benign[best_b][w]);
            drop_v[w] = (best_a == best_b) ? feat_viol[best_a][w]
                                           : (feat_viol[best_a][w] & feat_viol[best_b][w]);
            uint64_t bm = drop_b[w];
            for (uint32_t bit = 0U; bit < 64U && bm != 0U; bit++) {
                if ((bm & (UINT64_C(1) << bit)) != 0U) {
                    uint32_t row_idx = (w << 6U) + bit;
                    if (row_idx < cnt && is_q[row_idx] == 0U && q_count < MATH_OBS_MAX_QUARANTINE) {
                        is_q[row_idx] = 1U;
                        out_res->quarantined_indices[q_count++] = (uint16_t)row_idx;
                        if (active_benign > 0U) {
                            active_benign--;
                        }
                    }
                    bm &= ~(UINT64_C(1) << bit);
                }
            }
        }
        clear_masked_rows(feat_benign, nf, nwords, drop_b);
        clear_masked_rows(feat_viol, nf, nwords, drop_v);
        cur_rem = (cur_rem >= best_vb) ? (cur_rem - best_vb) : 0U;
        cur_cost_bits = next_cost_bits;
        rounds++;
    }

    free(feat_benign);
    free(feat_viol);

    math_obs_policy_t clean_pol;
    bool ok = true;
    if (q_count == 0U) {
        clean_pol = strict_pol;
    } else {
        ok = compile_clean_subset(table, is_q, scratch_rows, &clean_pol);
        if (ok) {
            /* Prune any quarantined row that the compiled clean core already allows. */
            uint32_t pruned = 0U;
            uint32_t kept_q = 0U;
            for (uint32_t q = 0U; q < q_count; q++) {
                uint16_t idx = out_res->quarantined_indices[q];
                if (flow_obs_eval_chain_ring0(table->rows[idx].feat_bits, clean_pol.guards,
                                              clean_pol.rounds)) {
                    is_q[idx] = 0U;
                    pruned++;
                } else {
                    out_res->quarantined_indices[kept_q++] = idx;
                }
            }
            q_count = kept_q;
            if (pruned > 0U) {
                ok = compile_clean_subset(table, is_q, scratch_rows, &clean_pol);
            }
        }
    }

    free(is_q);
    free(scratch_rows);
    if (!ok) {
        memset(out_res, 0, sizeof(*out_res));
        return false;
    }

    sort_u16_asc(out_res->quarantined_indices, q_count);
    size_t q_mdl_bytes = (size_t)q_count * 2U;
    out_res->quarantined_count = q_count;
    out_res->base_mdl_bytes = clean_pol.mdl_bytes;
    out_res->quarantine_mdl_bytes = q_mdl_bytes;
    out_res->total_mdl_bytes = clean_pol.mdl_bytes + q_mdl_bytes;
    out_res->policy = clean_pol;
    out_res->policy.mdl_bytes = out_res->total_mdl_bytes;
    out_res->policy.inf1_pkg_bytes = clean_pol.inf1_pkg_bytes + q_mdl_bytes;
    out_res->closed = clean_pol.closed && (q_count <= q_budget);
    out_res->policy.closed = out_res->closed;

    math_eval_obs_metrics(table, &out_res->policy, &out_res->raw_train_fp,
                          &out_res->raw_train_benign, &out_res->raw_train_tp,
                          &out_res->raw_train_mal);
    out_res->policy_fnv64 = hash_noisy_policy(out_res);
    return true;
}

/* ============================================================================
 * 3. Standalone Freestanding Pure-GPR C Filter Code Generator
 * ============================================================================ */

static void format_safe_feat(const char *const *feature_names, uint8_t num_features, uint8_t idx,
                             char out[MATH_OBS_MAX_NAME_LEN]) {
    if (feature_names != NULL && idx < num_features && feature_names[idx] != NULL &&
        feature_names[idx][0] != '\0') {
        size_t len = strlen(feature_names[idx]);
        if (len >= MATH_OBS_MAX_NAME_LEN) {
            len = MATH_OBS_MAX_NAME_LEN - 1U;
        }
        for (size_t i = 0U; i < len; i++) {
            char ch = feature_names[idx][i];
            out[i] = is_safe_comment_char(ch) ? ch : '_';
        }
        out[len] = '\0';
        return;
    }
    snprintf(out, MATH_OBS_MAX_NAME_LEN, "f%u", (unsigned)idx);
}

static bool validate_fn_prefix(const char *fn_prefix) {
    if (fn_prefix == NULL || !is_ident_start(fn_prefix[0])) {
        return false;
    }
    size_t len = strlen(fn_prefix);
    if (len == 0U || len > 48U) {
        return false;
    }
    for (size_t i = 1U; i < len; i++) {
        if (!is_ident_char(fn_prefix[i])) {
            return false;
        }
    }
    return true;
}

static bool emit_filter_c_ex(const math_obs_policy_t *policy, const char *const *feature_names,
                             const char *fn_prefix, uint64_t merkle, const char *out_path,
                             bool ebpf_target) {
    if (policy == NULL || out_path == NULL || out_path[0] == '\0' ||
        !validate_fn_prefix(fn_prefix) || policy->num_features == 0U ||
        policy->num_features > FLOW_OBS_MAX_FEATURES || policy->rounds > FLOW_OBS_MAX_ROUNDS) {
        return false;
    }
    for (uint32_t r = 0U; r < policy->rounds; r++) {
        if (policy->guards[r].feat_a >= policy->num_features ||
            policy->guards[r].feat_b >= policy->num_features) {
            return false;
        }
    }

    FILE *fp = fopen(out_path, "wb");
    if (fp == NULL) {
        return false;
    }

    if (ebpf_target) {
        fprintf(fp,
                "/* SPDX-License-Identifier: MIT */\n"
                "/* Auto-generated standalone eBPF-verifier-friendly filter (MATH CEGAR). */\n"
                "/* Merkle: 0x%016" PRIX64 " | features: %u | guards: %" PRIu32 " | closed: %u */\n"
                "/* Contract: loop-free, division-free, returns 1 = allow, 0 = drop. */\n"
                "\n"
                "#ifndef __always_inline\n"
                "#define __always_inline inline __attribute__((always_inline))\n"
                "#endif\n"
                "\n"
                "static __always_inline __u64 %s_ebpf_merkle(void) {\n"
                "    return (__u64)0x%016" PRIX64 "ULL;\n"
                "}\n"
                "\n"
                "static __always_inline int %s_ebpf_allow(__u64 feat_bits) {\n",
                merkle, (unsigned)policy->num_features, policy->rounds, policy->closed ? 1U : 0U,
                fn_prefix, merkle, fn_prefix);
    } else {
        fprintf(fp,
                "/* SPDX-License-Identifier: MIT */\n"
                "/* Auto-generated standalone Pure-GPR Ring-0 filter (MATH CEGAR). */\n"
                "/* Merkle: 0x%016" PRIX64 " | features: %u | guards: %" PRIu32 " | closed: %u */\n"
                "\n"
                "#include <stdbool.h>\n"
                "#include <stdint.h>\n"
                "\n"
                "uint64_t %s_merkle(void);\n"
                "bool %s_allow(uint64_t feat_bits);\n"
                "\n"
                "uint64_t %s_merkle(void) {\n"
                "    return UINT64_C(0x%016" PRIX64 ");\n"
                "}\n"
                "\n"
                "bool %s_allow(uint64_t feat_bits) {\n",
                merkle, (unsigned)policy->num_features, policy->rounds, policy->closed ? 1U : 0U,
                fn_prefix, fn_prefix, fn_prefix, merkle, fn_prefix);
    }

    const char *one_lit = ebpf_target ? "1ULL" : "UINT64_C(1)";
    const char *zero_lit = ebpf_target ? "0ULL" : "UINT64_C(0)";
    const char *ret_deny = ebpf_target ? "0" : "false";
    const char *ret_allow = ebpf_target ? "1" : "true";

    if (policy->rounds == 0U) {
        fprintf(fp, "    (void)feat_bits;\n    return %s;\n",
                policy->closed ? ret_allow : ret_deny);
    } else {
        for (uint32_t r = 0U; r < policy->rounds; r++) {
            uint8_t a = policy->guards[r].feat_a;
            uint8_t b = policy->guards[r].feat_b;
            char na[MATH_OBS_MAX_NAME_LEN];
            char nb[MATH_OBS_MAX_NAME_LEN];
            format_safe_feat(feature_names, policy->num_features, a, na);
            format_safe_feat(feature_names, policy->num_features, b, nb);
            if (a == b) {
                fprintf(fp,
                        "    /* Guard %" PRIu32 ": !%s (bit %u) */\n"
                        "    if (((feat_bits >> %uU) & %s) != %s) {\n"
                        "        return %s;\n"
                        "    }\n",
                        r, na, (unsigned)a, (unsigned)a, one_lit, zero_lit, ret_deny);
            } else {
                fprintf(fp,
                        "    /* Guard %" PRIu32 ": !(%s && %s) (bits %u, %u) */\n"
                        "    if ((((feat_bits >> %uU) & (feat_bits >> %uU)) & %s) != %s) {\n"
                        "        return %s;\n"
                        "    }\n",
                        r, na, nb, (unsigned)a, (unsigned)b, (unsigned)a, (unsigned)b, one_lit,
                        zero_lit, ret_deny);
            }
        }
        fprintf(fp, "    return %s;\n", ret_allow);
    }
    fprintf(fp, "}\n");

    bool ok = (ferror(fp) == 0);
    if (fclose(fp) != 0) {
        ok = false;
    }
    return ok;
}

bool math_emit_ring0_filter_c(const math_obs_policy_t *policy, const char *const *feature_names,
                              const char *fn_prefix, uint64_t merkle, const char *out_path) {
    return emit_filter_c_ex(policy, feature_names, fn_prefix, merkle, out_path, false);
}

bool math_emit_ebpf_filter_c(const math_obs_policy_t *policy, const char *const *feature_names,
                             const char *fn_prefix, uint64_t merkle, const char *out_path) {
    return emit_filter_c_ex(policy, feature_names, fn_prefix, merkle, out_path, true);
}
