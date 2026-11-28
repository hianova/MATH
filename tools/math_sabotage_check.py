#!/usr/bin/env python3
"""
MATH v1.4.0 — Layer-1 46-Mutant Single-Fault Ring-0 Sabotage Suite
====================================================================
Injects 46 surgical single-fault defects across 15 functional categories into
`src/math_ring0.c` via `FLOW/sdk/tools/flow_sabotage_runner.py` and asserts
that every single mutant (46/46) is caught by `./build/math selftest` (`T1..T29`).
"""

from __future__ import annotations

import os
import sys
from pathlib import Path
from typing import List


REPO_ROOT = Path(__file__).resolve().parent.parent
FLOW_DIR = Path(os.environ.get("FLOW_DIR", str(REPO_ROOT.parent / "FLOW"))).resolve()
FLOW_TOOLS = FLOW_DIR / "sdk" / "tools"
if str(FLOW_TOOLS) not in sys.path:
    sys.path.insert(0, str(FLOW_TOOLS))

from flow_sabotage_runner import FlowMutant, run_sabotage_suite  # type: ignore  # noqa: E402


MUTANTS: List[FlowMutant] = [
    # 1. arith_div (3)
    FlowMutant(
        "M01_div_quot_flip",
        "arith_div",
        "return flow_udivmod_u64(num, den, rem_out);",
        "return flow_udivmod_u64(num, den + UINT64_C(1), rem_out);",
    ),
    FlowMutant(
        "M02_sdiv_neg_sign",
        "arith_div",
        "return flow_sdiv_i64(a, b);",
        "{ int64_t q_ = flow_sdiv_i64(a, b); return (q_ < 0) ? -q_ : q_; }",
    ),
    FlowMutant(
        "M03_xgcd_sign_flip",
        "arith_div",
        "if (old_r < 0) {\n        old_r = -old_r;",
        "if (old_r > 0) {\n        old_r = -old_r;",
    ),
    # 2. bareiss_det (3)
    FlowMutant(
        "M04_bareiss_prev_div",
        "bareiss_det",
        "a[i][j] = math_sdiv_i128(num, prev_piv);",
        "a[i][j] = math_sdiv_i128(num, prev_piv + 1);",
    ),
    FlowMutant(
        "M05_bareiss_swap_sign",
        "bareiss_det",
        "sign = -sign;\n        }\n        math_i128 piv = a[k][k];",
        "/* sign = -sign; */\n        }\n        math_i128 piv = a[k][k];",
    ),
    FlowMutant(
        "M06_bareiss_final_sign",
        "bareiss_det",
        "math_i128 det = (sign < 0) ? -a[nu - 1U][nu - 1U] : a[nu - 1U][nu - 1U];",
        "math_i128 det = a[nu - 1U][nu - 1U];",
    ),
    # 3. snf_torsion (3)
    FlowMutant(
        "M07_snf_inv_factor_bias",
        "snf_torsion",
        "if (rc != 0) {\n        return -1;\n    }\n    return 0;",
        "if (rc != 0) {\n        return -1;\n    }\n    out->inv_factors[0] += 1;\n    return 0;",
    ),
    FlowMutant(
        "M08_snf_bad_entry_add",
        "snf_torsion",
        "int rc = flow_snf_i64_raw(mat, rows, cols, MATH_MAX_SNF_N, &out->rank, &out->torsion_count,",
        "int rc = flow_snf_i64_raw(mat, (rows > 1U) ? 1U : rows, cols, MATH_MAX_SNF_N, &out->rank, &out->torsion_count,",
    ),
    FlowMutant(
        "M09_snf_torsion_gt1",
        "snf_torsion",
        "out->inv_factors, out->torsion);\n    if (rc != 0) {",
        "out->inv_factors, out->torsion);\n    out->inv_factors[2] = 0;\n    if (rc != 0) {",
    ),
    # 4. homology_chain (3)
    FlowMutant(
        "M10_hom_chain_sq",
        "homology_chain",
        "const int64_t *const d_ptrs[4] = {cx->d1, cx->d2, cx->d3, cx->d4};",
        "const int64_t *const d_ptrs[4] = {cx->d1, cx->d1, cx->d3, cx->d4};",
    ),
    FlowMutant(
        "M11_hom_betti_rank",
        "homology_chain",
        "int rc = flow_compute_homology_raw(cx->max_dim, MATH_MAX_CX_F, MATH_MAX_SNF_N, cx->f_cnt,",
        "int rc = flow_compute_homology_raw((cx->max_dim > 0U) ? (cx->max_dim - 1U) : 0U, MATH_MAX_CX_F, MATH_MAX_SNF_N, cx->f_cnt,",
    ),
    FlowMutant(
        "M12_hom_euler_sign",
        "homology_chain",
        "out->torsion_dim, out->torsion_order);\n    return rc;",
        "out->torsion_dim, out->torsion_order);\n    out->euler_poincare_ok = 0U;\n    return rc;",
    ),
    # 5. lattice_congruence (3)
    FlowMutant(
        "M13_lat_parity_diag",
        "lattice_congruence",
        "if ((math_abs_i64_u64(diag) & UINT64_C(1)) != 0U) {\n            out->is_even = 0U;",
        "if ((math_abs_i64_u64(diag) & UINT64_C(2)) != 0U) {\n            out->is_even = 0U;",
    ),
    FlowMutant(
        "M14_lat_diag_pivot_sign",
        "lattice_congruence",
        "if (pval.n > 0) {\n                out->b_plus++;\n            } else {\n                out->b_minus++;",
        "if (pval.n < 0) {\n                out->b_plus++;\n            } else {\n                out->b_minus++;",
    ),
    FlowMutant(
        "M15_lat_hyperbolic_split",
        "lattice_congruence",
        "math_frac_t cval = f[k][k + 1U];\n        out->b_plus++;\n        out->b_minus++;",
        "math_frac_t cval = f[k][k + 1U];\n        out->b_plus += 2U;",
    ),
    # 6. obstruction_gates (3)
    FlowMutant(
        "M16_obs_rokhlin_mod16",
        "obstruction_gates",
        "uint64_t sig_mod16 = abs_sig & UINT64_C(15);\n        if (sig_mod16 != UINT64_C(0)) {\n            obs |= MATH_OBS_ROKHLIN_FAIL;",
        "uint64_t sig_mod16 = abs_sig & UINT64_C(7);\n        if (sig_mod16 != UINT64_C(0)) {\n            obs |= MATH_OBS_ROKHLIN_FAIL;",
    ),
    FlowMutant(
        "M17_obs_donaldson_def",
        "obstruction_gates",
        "if (out->is_definite != 0U && n > 0U) {\n            obs |= MATH_OBS_DONALDSON_FAIL;",
        "if (out->is_definite == 0U && n > 0U) {\n            obs |= MATH_OBS_DONALDSON_FAIL;",
    ),
    FlowMutant(
        "M18_obs_eleven_eighths",
        "obstruction_gates",
        "if (((uint64_t)n << 3U) < UINT64_C(11) * abs_sig) {\n            obs |= MATH_OBS_ELEVEN_8_FAIL;",
        "if (((uint64_t)n << 3U) <= UINT64_C(11) * abs_sig) {\n            obs |= MATH_OBS_ELEVEN_8_FAIL;",
    ),
    # 7. surgery_surface (3)
    FlowMutant(
        "M19_surf_orient_chi",
        "surgery_surface",
        "if (chi > 2 || ((math_abs_i64_u64((int64_t)chi) & UINT64_C(1)) != 0U)) {\n            out->valid = 0U;",
        "if (chi > 2) {\n            out->valid = 0U;",
    ),
    FlowMutant(
        "M20_surg_lgroup_mod4",
        "surgery_surface",
        "uint32_t mod4 = dim & UINT32_C(3);\n    if (mod4 == 0U) {",
        "uint32_t mod4 = dim & UINT32_C(1);\n    if (mod4 == 0U) {",
    ),
    FlowMutant(
        "M21_surg_theta7",
        "surgery_surface",
        "{1U, 1U, 1U, 1U, 0U, 1U, 1U, 28U, 2U, 8U, 6U, 992U}",
        "{1U, 1U, 1U, 1U, 0U, 1U, 1U, 1U, 2U, 8U, 6U, 992U}",
    ),
    # 8. simplicial_arena (3)
    FlowMutant(
        "M22_simp_boundary_sign",
        "simplicial_arena",
        "((omit & 1U) == 0U) ? 1 : -1;",
        "1;",
    ),
    FlowMutant(
        "M23_arena_fnv_prime",
        "simplicial_arena",
        "h *= UINT64_C(1099511628211);",
        "h *= UINT64_C(1);",
    ),
    FlowMutant(
        "M24_arena_exotic_slot",
        "simplicial_arena",
        "map->surgery_meta[slot_idx].exotic_spheres = r->exotic_spheres;",
        "map->surgery_meta[slot_idx].exotic_spheres = 0U;",
    ),
    # 9. knot_alexander (3)
    FlowMutant(
        "M25_knot_alex_c1",
        "knot_alexander",
        "math_i128 c1 = b * b + c * c - (math_i128)2 * a * d;",
        "math_i128 c1 = b * b + c * c + (math_i128)2 * a * d;",
    ),
    FlowMutant(
        "M26_knot_sym_det",
        "knot_alexander",
        "math_i128 sym_det = (math_i128)4 * a * d - bc_sum * bc_sum;",
        "math_i128 sym_det = (math_i128)4 * a * d + bc_sum * bc_sum;",
    ),
    FlowMutant(
        "M27_knot_chiral_flag",
        "knot_alexander",
        "out->is_chiral_witness = (out->signature != 0) ? 1U : 0U;",
        "out->is_chiral_witness = 0U;",
    ),
    # 10. lie_cartan (3)
    FlowMutant(
        "M28_lie_g2_triple_bond",
        "lie_cartan",
        "mat_out[0U * rk + 1U] = -3;",
        "mat_out[0U * rk + 1U] = -1;",
    ),
    FlowMutant(
        "M29_lie_root_count",
        "lie_cartan",
        "out->root_count = rk * cox;",
        "out->root_count = rk + cox;",
    ),
    FlowMutant(
        "M30_lie_unimodular_flag",
        "lie_cartan",
        "out->is_unimodular = (det == 1) ? 1U : 0U;",
        "out->is_unimodular = 0U;",
    ),
    # 11. ryser_perm (3)
    FlowMutant(
        "M31_ryser_parity_sign",
        "ryser_perm",
        "if ((diff & 1U) != 0U) {\n            acc -= prod;\n        } else {\n            acc += prod;",
        "if ((diff & 1U) == 0U) {\n            acc -= prod;\n        } else {\n            acc += prod;",
    ),
    FlowMutant(
        "M32_ryser_row_sum",
        "ryser_perm",
        "row_sum += (math_i128)mat[r * nu + c];",
        "row_sum -= (math_i128)mat[r * nu + c];",
    ),
    FlowMutant(
        "M33_perm_det_split_flag",
        "ryser_perm",
        "out->split_witness = (out->perm_val != out->det_val) ? 1U : 0U;",
        "out->split_witness = 0U;",
    ),
    # 12. atlas_arena (3)
    FlowMutant(
        "M34_tensor_price_cut",
        "atlas_arena",
        "return bits * min_dist;",
        "return bits + min_dist;",
    ),
    FlowMutant(
        "M35_atlas_knot_det_slot",
        "atlas_arena",
        "map->atlas_meta[slot_idx].knot_det = kr->knot_det_signed;",
        "map->atlas_meta[slot_idx].knot_det = 0;",
    ),
    FlowMutant(
        "M36_atlas_lie_dim_slot",
        "atlas_arena",
        "map->atlas_meta[slot_idx].lie_dim = lr->lie_dim;",
        "map->atlas_meta[slot_idx].lie_dim = 0U;",
    ),
    # 13. crypto_arx_aes (3)
    FlowMutant(
        "M37_aes_gf256_poly",
        "crypto_arx_aes",
        "sh = (uint8_t)(sh ^ UINT8_C(0x1b));",
        "sh = (uint8_t)(sh ^ UINT8_C(0x1d));",
    ),
    FlowMutant(
        "M38_chacha_rot16",
        "crypto_arx_aes",
        "st[3] = rotl32_gpr(st[3] ^ st[0], 16U);",
        "st[3] = rotl32_gpr(st[3] ^ st[0], 15U);",
    ),
    FlowMutant(
        "M39_keccak_chi_not",
        "crypto_arx_aes",
        "uint32_t yi = b0 ^ ((b1 ^ UINT32_C(1)) & b2);",
        "uint32_t yi = b0 ^ (b1 & b2);",
    ),
    # 14. number_theory_frontier (3)
    FlowMutant(
        "M40_rsa_phi_q",
        "number_theory_frontier",
        "uint64_t phi = (p - UINT64_C(1)) * (q - UINT64_C(1));",
        "uint64_t phi = (p - UINT64_C(1)) * q;",
    ),
    FlowMutant(
        "M41_collatz_step",
        "number_theory_frontier",
        "cur = UINT64_C(3) * cur + UINT64_C(1);",
        "cur = UINT64_C(3) * cur + UINT64_C(3);",
    ),
    FlowMutant(
        "M42_twin_prime_inc",
        "number_theory_frontier",
        "for (uint64_t p = UINT64_C(3); p + UINT64_C(2) < limit; p += UINT64_C(2)) {",
        "for (uint64_t p = UINT64_C(3); p + UINT64_C(2) < limit; p += UINT64_C(4)) {",
    ),
    # 15. walsh_gram_wire (4)
    FlowMutant(
        "M43_walsh_butterfly_sub",
        "walsh_gram_wire",
        "out_w[i + j] = (int32_t)((uint32_t)u + (uint32_t)v);\n"
        "                out_w[i + j + step] = (int32_t)((uint32_t)u - (uint32_t)v);",
        "out_w[i + j] = (int32_t)((uint32_t)u + (uint32_t)v);\n"
        "                out_w[i + j + step] = (int32_t)((uint32_t)u + (uint32_t)v);",
    ),
    FlowMutant(
        "M44_gram_congruence_uv",
        "walsh_gram_wire",
        "acc += (math_i128)u[i * nu + j] * (math_i128)v[j];",
        "acc += (math_i128)u[j * nu + i] * (math_i128)v[j];",
    ),
    FlowMutant(
        "M45_wire_magic_corrupt",
        "walsh_gram_wire",
        "return flow_wire_rec4_encode(MATH_WIRE_MAGIC, MATH_WIRE_VERSION, rec, out, out_cap, out_len)",
        "return flow_wire_rec4_encode(MATH_WIRE_MAGIC ^ UINT32_C(1), MATH_WIRE_VERSION, rec, out, out_cap, out_len)",
    ),
    FlowMutant(
        "M46_wire_trunc_tag_bypass",
        "walsh_gram_wire",
        "return flow_wire_rec4_decode(MATH_WIRE_MAGIC, MATH_WIRE_VERSION, in, in_len, out) ? 0 : -1;",
        "return flow_wire_rec4_decode(MATH_WIRE_MAGIC, MATH_WIRE_VERSION, in, in_len, out) ? -1 : 0;",
    ),
    # 16. boolean_complexity (4)
    FlowMutant(
        "M47_mc_circuit_and_or",
        "boolean_complexity",
        "if (lhs != UINT32_C(0) && rhs != UINT32_C(0)) {",
        "if (lhs != UINT32_C(0) || rhs != UINT32_C(0)) {",
    ),
    FlowMutant(
        "M48_anf_mobius_xor",
        "boolean_complexity",
        "anf[mask] ^= anf[mask ^ step];",
        "anf[mask] |= anf[mask ^ step];",
    ),
    FlowMutant(
        "M49_gowers_u3_deriv_or",
        "boolean_complexity",
        "if ((bit_x ^ bit_xh) != UINT64_C(0)) {",
        "if ((bit_x | bit_xh) != UINT64_C(0)) {",
    ),
    FlowMutant(
        "M50_capset_neg_sum3",
        "boolean_complexity",
        "(void)math_udivmod_u64(UINT64_C(6) - (dx + dy), UINT64_C(3), &d);",
        "(void)math_udivmod_u64(UINT64_C(5) - (dx + dy), UINT64_C(3), &d);",
    ),
]


def main() -> int:
    return run_sabotage_suite(
        ring0_path=REPO_ROOT / "src" / "math_ring0.c",
        cli_path=REPO_ROOT / "src" / "math_cli.c",
        schema_hdr=REPO_ROOT / "build" / "math_schema_abi.h",
        mutants=MUTANTS,
        repo_root=REPO_ROOT,
        prefix="math_mut_",
    )


if __name__ == "__main__":
    raise SystemExit(main())
