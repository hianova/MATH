# MATH v0.1.0

**First-Principles Manifold Classification Theory, Ring-0 Exact Invariant Kernel & INFO Proof-DAG MDL Gate**

Built on [`FLOW`](../FLOW) (`Flow.Schema` 64-byte hardware-aligned arena ABI + `flow_sabotage_runner`) and audited by [`INFO`](../INFO) (`info_lean_distill` + `.infp v2` zero-heap proof-DAG roundtrip & isolated `Challenge` replay).

---

## Architecture

### 1. Zero-Mathlib (`Init`-only) 4-Layer Lean 4 Tower (`50` Theorems, `0 sorry`, `0 axiom`)

| Layer | Module | Focus | Theorems |
| :--- | :--- | :--- | :---: |
| **Layer 0** | `Math/Algebra.lean` | Peano `1 + 1 = 2`, quadratic parity mod 4, $2 \times 2$ determinant multiplicativity, $\mathrm{SL}_2(\mathbb{Z})$ congruence invariance, Bezout witness soundness | `12` |
| **Layer 1** | `Math/Lattice.lean` | $E_8$ Cartan form symmetry/evenness/no-unit-vector, hyperbolic $H$, Rokhlin $\sigma \equiv 0 \pmod{16}$, Donaldson definite obstruction, Furuta $10/8+2$, K3 $11/8$ boundary | `14` |
| **Layer 2** | `Math/Homology.lean` | 5-stage chain Euler–Poincaré equality ($\chi_f = \chi_b$), tetrahedron $\partial_1\partial_2=0$, $S^2, T^2, \mathbb{RP}^2, K^2, S^4$, injectivity of $(\text{orient}, \chi)$ on closed 2-surfaces | `12` |
| **Layer 3** | `Math/Manifold.lean` | Freedman vs Donaldson $E_8$ bifurcation, Wall $L_n(\mathbb{Z})$ 4-periodicity, Milnor $\Theta_7 = 28$ & Kervaire–Milnor $\Theta_{11} = 992$, Markov $\dim \ge 4$ undecidability reduction, MDL classification dominance | `12` |
| **Umbrella & ABI** | `Math/Theory.lean`, `Math.lean` | Re-exports all 4 layers; compiles 256-slot `16,384 B` `MathArenaMap` C17 ABI header (`build/math_schema_abi.h`) | — |

---

### 2. Ring-0 Freestanding Pure-GPR C17 Kernel (`src/math_ring0.c`) & Zero-Heap CLI (`src/math_cli.c`)

- **Zero libc, zero FPU/SIMD, zero indirect jumps (`blr`/`br`), zero hardware `udiv`/`sdiv`/`__divti3`**: software 64/128-bit long division (`math_udivmod_u64`/`u128`).
- **Exact Bareiss Fraction-Free Determinant**: up to $24 \times 24$ over `__int128`.
- **Exact Integer Smith Normal Form (`math_snf_i64`) & 5-Stage Simplicial Homology (`math_compute_homology`)**: checks $\partial_k\partial_{k+1}=0$, Euler–Poincaré, Betti numbers, and finite torsion ($\mathbb{Z}/2$ on $\mathbb{RP}^2$ and Klein bottle $K^2$).
- **Exact Rational Bunch–Kaufman Lattice Classifier (`math_classify_lattice`)**: classifies $(b_+, b_-, \sigma, \det)$ and smooth/topological obstructions on $E_8, -E_8, H, \mathbb{CP}^2, S^2\times S^2, \text{Enriques}, K3, 2E_8$.
- **Lean 4 Certificate Emitter (`math hunt`)**: emits self-contained, `leanchecker`-verified Lean 4 proof certificates (`e8-separation`, `k3-eleven-eighths`, `rp2-torsion`, `dim7-exotic`).

---

## 8-Gate Verification & INFO MDL Distill

| Gate | Command | What It Proves |
| :--- | :--- | :--- |
| **Gate 0** | `make gate0` | 6 Lean modules compile (`Init` only), `0 sorry`/`0 axiom`, `leanchecker` passes, `math_schema_abi.h` bit-exact |
| **Gate 1** | `make gate1` | `clang-format --dry-run --Werror` + `clang-tidy` (`clang-analyzer-*,bugprone-*`) zero warnings |
| **Gate 2** | `make gate2` | `math_ring0.o`: `0` undefined symbols (`nm -u`), `0` hardware div / FP / SIMD / indirect branch instructions |
| **Gate 3** | `make gate3` | `./build/math selftest`: 14 suites `T1..T14` (`fails=0`) |
| **Gate 4** | `make gate4` | `./build/math`: zero `leanshared`, zero `malloc`/`free`/`calloc`/`realloc` |
| **Gate 5** | `make gate5` | `oracles/verify_math_oracle.py`: independent exact `Fraction`/SNF verification of 8 lattices, 6 complexes, 24 surgery queries & 4 `leanchecker`-verified certificates |
| **Gate 6** | `make gate6` | `tools/math_sabotage_check.py`: `24/24` single-fault Ring-0 mutants across 8 categories killed |
| **Gate 7** | `make gate7` | Bit-exact deterministic replay across `selftest`, `classify-lattice`, `classify-homology`, and `classify-dim` |
| **Distill** | `make distill` | `experiments/math_mdl_distill.py`: `0` dead struct fields, `0` unused hypotheses, `.infp v2` SHA-256 decode via `INFO/build/info_decomp`, and isolated `Challenge` replay of `Math.Manifold` |

---

## Quick Start

```bash
make -C ../FLOW all lean CC=clang CXX=clang++
make -C MATH verify-all CC=clang CXX=clang++

# With sibling INFO built (`make -C ../INFO all`):
make -C MATH distill
```
