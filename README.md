# MATH v1.2.0

**Atlas of Mathematical Classification & Complexity Boundaries — Pure-`Init` Lean 4 Tower, Ring-0 Exact Invariant Kernel & INFO Proof-DAG MDL Gate**

Built on [`FLOW`](../FLOW) (`Flow.Schema` 64-byte hardware-aligned arena ABI + `flow_sabotage_runner`) and audited by [`INFO`](../INFO) (`info_lean_distill` + `.infp v2` zero-heap proof-DAG roundtrip & isolated `Challenge` replay).

---

## Architecture

### 1. Zero-Mathlib (`Init`-only) 9-Pillar Lean 4 Tower (`238` Theorems, `0 sorry`, `0 axiom`)

| Pillar | Module | Focus | Theorems |
| :--- | :--- | :--- | :---: |
| **Layer 0** | `Math/Algebra.lean` | Peano `1 + 1 = 2`, quadratic parity mod 4, $2 \times 2$ determinant multiplicativity, $\mathrm{SL}_2(\mathbb{Z})$ congruence invariance, Bézout witness soundness | `12` |
| **Layer 1** | `Math/Lattice.lean` | $E_8$ Cartan symmetry/evenness/no-unit-vector, hyperbolic $H$, Rokhlin $\sigma \equiv 0 \pmod{16}$, Donaldson definite obstruction, Furuta $10/8+2$, K3 $11/8$ tight bound | `14` |
| **Layer 2a** | `Math/Homology.lean` | 5-stage Euler–Poincaré ($\chi_f = \chi_b$), tetrahedron $\partial_1\partial_2=0$, $S^2, T^2, \mathbb{RP}^2, K^2, S^4$, injectivity of $(\text{orient}, \chi)$ on closed 2-surfaces | `12` |
| **Layer 2b** | `Math/Knot3D.lean` | Seifert pairing Alexander polynomial $\Delta_K(t)$ palindromy, $\Delta_K(1)=1$, $\Delta_K(-1)=\det(V+V^T)$, trefoil chirality signature flip, Thurston's 8 geometries | `12` |
| **Layer 2c** | `Math/LieAlgebra.lean` | ADE/BCFG Cartan classification ($1/p+1/q+1/r>1 \iff D_n, E_{6,7,8}$), Kostant–Coxeter identity, $E_8$ unimodularity bridging Lie algebras & 4D manifolds | `12` |
| **Layer 3a** | `Math/Manifold.lean` | Freedman vs Donaldson $E_8$ bifurcation, Wall $L_n(\mathbb{Z})$ 4-periodicity, Milnor $\Theta_7 = 28$ & $\Theta_{11} = 992$, Markov $\dim \ge 4$ undecidability reduction, MDL dominance | `12` |
| **Layer 3b** | `Math/Complexity.lean` | Strassen asymptotic spectral points, Euclidean tensor price cut bounds, `perm` vs `det`, Strassen $7^k < 8^k$, 4-Quadrant Classification Atlas unification | `12` |
| **Layer 3c** | `Math/ProofComplexity.lean` | Shannon counting, Razborov–Rudich natural proofs & Baker–Gill–Solovay barriers; $\mathbb{F}_2$ `perm = det`, $x^k = x$ & Strassen additive collapse; Resolution soundness, $PHP_n^{n+1}$, monotone separation & general-$w$ Erdős–Rado Sunflower Lemma | `106` |
| **Layer 3d** | `Math/Combinatorics.lean` | Rational interval-cover disproof of $n=5$ sLRC (`55/336 < 1/6`), Schur $S(2)=4, S(3)\ge 13, S(4)\ge 44$, Frankl closure repair, Markov 1-NOT vs 2-NOT separation & physical No-Go relaxations (Earnshaw, NHSE, PT-EP2/EP3, Petermann SNR, DNG metamaterial, passive shield) | `46` |
| **Umbrella & ABI** | `Math/Theory.lean`, `Math.lean` | Re-exports all 9 pillars (`238` theorems); compiles 256-slot `16,384 B` `MathArenaMap` C17 ABI header (`build/math_schema_abi.h`) | — |

---

### 2. Ring-0 Freestanding Pure-GPR C17 Kernel (`src/math_ring0.c`) & Zero-Heap CLI (`src/math_cli.c`)

- **Zero libc, zero FPU/SIMD, zero indirect jumps (`blr`/`br`), zero hardware `udiv`/`sdiv`/`__divti3`**: pure software 64/128-bit long division, overflow-free `size_t` indexing.
- **Exact Bareiss Determinant**, **Smith Normal Form & 5-Stage Simplicial Homology** ($\mathbb{Z}/2$ torsion on $\mathbb{RP}^2$ & $K^2$), **Rational Bunch–Kaufman Lattice Classifier** ($E_8, -E_8, H, \mathbb{CP}^2, S^2\times S^2, \text{Enriques}, K3, 2E_8$).
- **3D Knot Seifert Analyzer (`classify-knot`)**, **20-Type ADE/BCFG Cartan Generator (`classify-lie`)**, and **Exact Ryser Permanent vs Bareiss Determinant (`compare-perm-det`)**.
- **7 Lean 4 Certificate Emitters (`math hunt`)**: `e8-separation`, `k3-eleven-eighths`, `rp2-torsion`, `dim7-exotic`, `trefoil-chiral`, `e8-lie-unimodular`, `perm-det-split`.

---

## 8-Gate Verification, Z3 & INFO MDL Distill

| Gate | Command | What It Proves |
| :--- | :--- | :--- |
| **Gate 0** | `make gate0` | 11 Lean modules compile (`Init` only, `238` theorems), `0 sorry`/`0 axiom`, `leanchecker` passes, `math_schema_abi.h` bit-exact |
| **Gate 1** | `make gate1` | `clang-format --dry-run --Werror` + `clang-tidy` zero warnings |
| **Gate 2** | `make gate2` | `math_ring0.o`: `0` undefined symbols, `0` hardware div / FP / SIMD / `blr` instructions |
| **Gate 3** | `make gate3` | `./build/math selftest`: 20 test suites `T1..T20` (`fails=0`) |
| **Gate 4** | `make gate4` | `./build/math`: zero `leanshared`, zero heap allocation (`malloc`/`free`/`calloc`/`realloc`) |
| **Gate 5** | `make gate5` | `oracles/verify_math_oracle.py`: independent exact Python verification of 8 lattices, 6 complexes, 24 dim/$\pi_1$, 4 knots, 20 Lie Cartans, 5 perm/det matrices & 7 `leanchecker`-verified Lean certs |
| **Gate 6** | `make gate6` | `tools/math_sabotage_check.py`: `36/36` single-fault Ring-0 mutants across 12 categories killed |
| **Gate 7** | `make gate7` | Bit-exact deterministic replay across `selftest`, lattice, homology, surgery, knot, Lie & perm-det CLI queries |
| **Distill** | `make distill` | `experiments/math_mdl_distill.py`: `0` dead struct fields, `0` unused hypotheses, `.infp v2` SHA-256 decode + isolated `Challenge` replay across `Math.Manifold`, `Math.Complexity`, `Math.ProofComplexity` & `Math.Combinatorics` |

---

## Quick Start

```bash
make -C ../FLOW all lean CC=clang CXX=clang++
make -C MATH verify-all CC=clang CXX=clang++

# With sibling INFO built (`make -C ../INFO all`):
make -C MATH distill
```
