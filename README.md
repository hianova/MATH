# MATH v1.7.0

**Atlas of Mathematical Classification & Extremal Combinatorics — Pure-`Init` Lean 4 Theory Tower & Ring-0 Pure-GPR C17 Kernels**

Built on [`FLOW`](../FLOW) (`FLOW/core` + `FLOW/sdk` Ring-0 substrates) and [`INFO`](../INFO) (`libinfo.a`), with zero `.olean` build locks and zero Python dependencies in default build/test/verify gates.

---

## Architecture

### 1. Zero-Mathlib (`Init`-only) Lean 4 Theory Tower (`Math/*.lean`)

| Pillar | Module | Focus |
| :--- | :--- | :--- |
| **Layer 0** | `Math/Algebra.lean`, `Math/Ring0Core.lean` | Peano arithmetic, quadratic parity mod 4, $2 \times 2$ determinant multiplicativity, $\mathrm{SL}_2(\mathbb{Z})$ congruence invariance, Bézout witness soundness, `sumFin`/`dotInt` finite-sum algebra |
| **Layer 1** | `Math/Lattice.lean` | $E_8$ Cartan symmetry/evenness/no-unit-vector, hyperbolic $H$, Rokhlin $\sigma \equiv 0 \pmod{16}$, Donaldson definite obstruction, Furuta $10/8+2$, K3 $11/8$ tight bound |
| **Layer 2a** | `Math/Homology.lean` | 5-stage Euler–Poincaré ($\chi_f = \chi_b$), tetrahedron $\partial_1\partial_2=0$, $S^2, T^2, \mathbb{RP}^2, K^2, S^4$, injectivity of $(\text{orient}, \chi)$ on closed 2-surfaces |
| **Layer 2b** | `Math/Knot3D.lean` | Seifert pairing Alexander polynomial $\Delta_K(t)$ palindromy, $\Delta_K(1)=1$, $\Delta_K(-1)=\det(V+V^T)$, trefoil chirality signature flip, Thurston's 8 geometries |
| **Layer 2c** | `Math/LieAlgebra.lean` | ADE/BCFG Cartan classification ($1/p+1/q+1/r>1 \iff D_n, E_{6,7,8}$), Kostant–Coxeter identity, $E_8$ unimodularity bridging Lie algebras & 4D manifolds |
| **Layer 3a** | `Math/Manifold.lean`, `Math/TensorGeometry.lean` | Freedman vs Donaldson $E_8$ bifurcation, Wall $L_n(\mathbb{Z})$ 4-periodicity, Milnor $\Theta_7 = 28$ & $\Theta_{11} = 992$, Markov $\dim \ge 4$ undecidability reduction, tensor geometry |
| **Layer 3b** | `Math/Combinatorics.lean` | Rational interval-cover disproof of $n=5$ sLRC (`55/336 < 1/6`), Schur $S(2)=4, S(3)\ge 13, S(4)\ge 44$, Frankl closure repair, physical No-Go relaxations |
| **Layer 4a** | `Math/MillenniumAndPrimes.lean` | Millennium, Primes & 8-Problem Unification: $\zeta(s)=0$, $\nabla\cdot u=0$, Yang–Mills $\Delta>0$, K3 Hodge diamond ($\chi=24$), BSD Hasse, Collatz $27 \to 1$ in 111 steps, Goldbach $4..200$, Twin Primes $<100$ |
| **Layer 4b** | `Math/FiniteForm.lean` | General `Fin m -> Fin n -> Int` Matrix/Form, Alternating Chain & Overcomplete Frame Engine, Welch & Gerzon equiangular bounds |
| **Layer 4c** | `Math/AdditiveSpectrum.lean` | Additive Combinatorics, Walsh–Hadamard (`Bent-1 0x0356` vs `PARITY_4 0x6996`), Time-Reversal Spectral Duality, Holographic Depth Hierarchy & `Knot3D × LieAlgebra` bridge |
| **Layer 4d** | `Math/ExtremalWitnesses.lean`, `Math/*Cert.lean`, `Math/Hensel2Adic.lean` | Extremal witness certificates ($\mathbb{F}_3^7$ Cap-Set, Schur, Ramsey, Rado, Van der Waerden) and 2-adic Hensel inverse theory (`Math/Hensel2Adic.lean`) |
| **Umbrella** | `Math/Theory.lean` | Re-exports the pure-`Init` theory modules |

---

### 2. Ring-0 Freestanding Pure-GPR C17 Kernels & Host Library

- **Core Classification Kernel (`src/math_ring0.c`, `include/math_core.h`) & Zero-Heap CLI (`src/math_cli.c`)**:
  - Zero libc, zero FPU/SIMD, zero indirect jumps (`blr`/`br`), zero hardware `udiv`/`sdiv`/`__divti3`.
  - Exact Bareiss Determinant, Smith Normal Form & 5-Stage Simplicial Homology ($\mathbb{Z}/2$ torsion on $\mathbb{RP}^2$ & $K^2$), Bunch–Kaufman Lattice Classifier, 3D Knot Seifert Analyzer, 20-Type ADE/BCFG Cartan Generator, Ryser Permanent vs Bareiss Determinant, Number Theory (`collatz`, `goldbach`, `twins`), Walsh–Hadamard (`0x0356` vs `0x6996`), Gram Congruence ($n \le 8$, `__int128`), 8-problem Frontier Atlas, $\mathbb{F}_3^n$ Cap-Set checker, and 9 Lean 4 certificate emitters (`math hunt` / `math emit-cert`).
- **2-Adic Hensel Kernel (`src/math_hensel_ring0.c`, `include/math_hensel_ring0.h`)**:
  - Freestanding Ring-0 16-bit odd modular inverse & 2-adic affine probe/synthesis (consumed directly by downstream WASM builds).
- **Bitmask CEGAR & Shared Ring-0 Substrates (`src/math_cegar_ring0.c`, `include/math_cegar_ring0.h`, `include/math_polytope_ring0.h`, `include/math_field_ring0.h`, `include/math_solver_ring0.h`)**:
  - Pure-GPR bitmask CEGAR (`auditor asm --ring0-gate --strict`, `auditor bug --check-nsw --strict`) plus shared 2D active-set QP, convex hull / ETG geometry, field helpers, and 128-bit solver primitives.
  - Shared Python boundary helper `tools/cegar_boundary_probe.py` is preserved for sibling repos (`Crystal`, `CHEM`, `ELE`).
- **Host Library (`build/libmath_host.a`: `src/math_cegar_host.c`, `src/math_cegar_io.c`)**:
  - Observation-table CEGAR compiler, noisy quarantine, Ring-0/eBPF C code emission, and pure-C17 acceptance suite (`tests/test_math_host.c`).

---

## Zero-Python / Zero-`.olean` Verification Gates

| Gate | Command | What It Verifies |
| :--- | :--- | :--- |
| **Gate 1** | `make gate1` | `clang-format --dry-run --Werror` + `clang-tidy` zero warnings |
| **Gate 2** | `make gate2` | `math_ring0.o`, `math_hensel_ring0.o`, `math_cegar_ring0.o`: `0` undefined symbols, `auditor asm --ring0-gate --strict`, `auditor bug --check-nsw --strict`, C++20 header syntax checks |
| **Gate 3** | `make gate3` | `./build/math selftest`: C17 Ring-0 self-test suite (`fails=0`) |
| **Gate 4** | `make gate4` | `./build/math`: zero `leanshared`, zero heap allocation (`malloc`/`free`/`calloc`/`realloc`) |
| **Gate 7** | `make gate7` | Bit-exact deterministic replay across `selftest`, lattice, homology, surgery, knot, Lie, perm-det, `check-nt`, `classify-frontier`, `check-walsh`, & `check-capset` |
| **Tests** | `make test` | `tests/test_ring0_headers.c` (polytope + field + solver + 16,384-row CEGAR) + `host-test` (`tests/test_math_host.c` + C++20 host header audit + NSW-0) |
| **Auditor** | `make audit` | `auditor scan -C . --bugs --strict` (`violated=0 bugs=0`) |
| **SMT2** | `z3 proofs/math_falsify.smt2` | 19 QF_LIA decidability, anti-vacuity, LP duality, UG frustration, twin prime mod-6, K3 Hodge Euler, 2D Gram congruence, Walsh butterfly, $\mathfrak{su}(2)$ Casimir spacing, $\mathbb{F}_3^n$ zero-3AP & theory-falsification checks |

---

## Quick Start

```bash
make -C MATH all test verify
auditor scan -C MATH --bugs --strict
```
