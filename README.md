# MATH v1.6.0

**Atlas of Mathematical Classification, Cryptography & Frontier Complexity Boundaries — Pure-`Init` 17-Pillar Lean 4 Tower, Ring-0 Exact Kernel & INFO Proof-DAG MDL Gate**

Built on [`FLOW`](../FLOW) (`Flow.Schema` 64-byte hardware-aligned arena ABI + `flow_wire_pack.h` + `flow_sabotage_runner`) and audited by [`INFO`](../INFO) (`info_lean_distill` + `.infp v2` zero-heap proof-DAG roundtrip & isolated `Challenge` replay).

---

## Architecture

### 1. Zero-Mathlib (`Init`-only) 17-Pillar Lean 4 Tower (`414` Public Theorems / `641` Total, `0 sorry`, `0 axiom`)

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
| **Layer 3d** | `Math/Combinatorics.lean` | Rational interval-cover disproof of $n=5$ sLRC (`55/336 < 1/6`), Schur $S(2)=4, S(3)\ge 13, S(4)\ge 44$, Frankl closure repair, Markov 1-NOT vs 2-NOT separation & physical No-Go relaxations | `35` |
| **Layer 4a** | `Math/CryptoFoundations.lean` | Tiers 1–3 Crypto & $P=NP$: RSA $N=pq$ modPow roundtrip, secp256k1 $y^2=x^3+7$ discriminant & ECDH reduction, Karp reductions, SHA-256 `Ch`/`Maj` & pigeonhole collisions, AES $\mathrm{GF}(2^8)$ MixColumns FIPS-197 exact roundtrip, LWE margin, Hamming(7,4), Keccak-$\chi$ bijection, universal ChaCha20 QR invertibility & RFC 8439, Bilinear Pairings, Isogeny Kani split, HAWK $U^T Q U$ | `34` |
| **Layer 4b** | `Math/ComplexityFrontiers.lean` | Tier 4 & $\mathrm{VP}\neq\mathrm{VNP}$: ETH $2^{o(n)}$ vs $c n^2$ contradiction & linear reduction transfer, Strassen $\omega \le \frac{31}{11} < 2.82$, general $m \times n$ integer LP weak duality & complementary slackness (Smale's 9th), Unique Games 3-cycle frustration & $2/3$ witness, `perm` vs `det` | `20` |
| **Layer 4c** | `Math/MillenniumAndPrimes.lean` | Tiers 5–6 Millennium, Primes & 25-Problem Unification: $\zeta(s)=0$ critical-line reflection & Möbius identity ($\le 30$), $\nabla\cdot u=0$ Navier–Stokes viscous decay vs Euler, Yang–Mills $\Delta>0$ & $\mathfrak{su}(2)$ Jacobi identity, K3 Hodge diamond ($\chi=24$), BSD Hasse & $E_5/E_6$ rational points, Collatz $2^k \to 1$ & $27 \to 1$ in 111 steps, Goldbach $4..200$, Twin Primes $6\mid(p+1)$ & 8 pairs $<100$, exhaustive `5+4+3+4+5+4=25` Atlas unification | `26` |
| **Layer 4d** | `Math/FiniteForm.lean` | General `Fin m -> Fin n -> Int` Matrix/Form & Alternating Chain Engine: transpose adjointness $\langle u, Av\rangle = \langle A^T u, v\rangle$, arbitrary-$n$ Gram congruence $v^T(U^T Q U)v = (Uv)^T Q(Uv)$, arbitrary-$d$ Euler–Poincaré over `GradedComplex d`, exact bridges to `Algebra`, `Lattice` ($E_8$), `Homology`, and `Knot3D` (`V + V^T`) | `29` |
| **Layer 4e** | `Math/AdditiveSpectrum.lean` | Additive Combinatorics, Walsh–Hadamard & `Knot3D × LieAlgebra` Quantum-Group Bridge: arbitrary-$n$ Walsh–Parseval identity, covering-radius lower bound, `Bent-1 (0x0356)` vs `PARITY_4 (0x6996)` spectral separation, finite sumset $|A+B|\ge |A|+|B|-1$, Cauchy–Schwarz additive energy $(|A|^2)^2 \le |A+A|E(A)$, $\mathfrak{su}(2)$ Casimir spacing $2j+3$, palindromic $q$-integers & trefoil chirality | `22` |
| **Layer 4f** | `Math/BooleanComplexity.lean` | GF(2) Multiplicative Complexity, Gowers $U^3$ & $\mathbb{F}_3^n$ Cap-Sets: straight-line AND-XOR evaluator `evalMcCircuit`, proven-equivalent `fwhtVec`, Rothaus–Dillon $n=6$ Bent `C1..C4` flatness & exact `MC = {3,4,4,5}` circuits, $n=4$ Gowers $U^3$ non-monotonicity (`403456 > 360448`), $n=5$ $\deg=4$ $U^3$ blind-spot witness separations (`0x0003996c`/`0x00cacaa0`, `0xf8887000`/`0x62e240c0`), & formal zero-3AP $\mathbb{F}_3^n$ Cap-Set witnesses (`n=3: 9`, `n=4: 20`, `n=5: 45`) | `23` |
| **Layer 4g** | `Math/SboxComplexity.lean` | GF(2) Vectorized Shared-AND S-Box & $n=6$ Min-MC/Min-Depth Certificates (Pure-`Init` Lean 4): proven-equivalent `evalVecOutputs` vs `evalMcPointwise`, `C4` Bent + all 9 $n=6$ symmetric targets (`TH_3`, `TH_4`, `MAJ_6_ge4`, `sigma_4`, `EXACT_5`, `sigma_5`, `TH_5`, `EXACT_4`, `EXACT_2`), PRESENT 4-bit (4 AND, depth 2), Ascon 5-bit (5 AND, depth 1), Keccak-$\chi$ 5-bit (5 AND, depth 1), Dillon 6-bit APN permutation (22 AND, depth 4), & AES 8-bit S-box (`AND=32, depth=5` and `AND=33, depth=4`) | `19` |
| **Layer 4h** | `Math/ExtremalWitnesses.lean` | Extremal Combinatorics Witness Certificates (Pure-`Init` Lean 4): `forallPow2`/`forallMaskSet` combinators, $\mathbb{F}_3^7$ zero-3AP Cap-Set witness (`225 > 224`), exact Schur sum-free witnesses `S(4) >= 44` & `S(5) >= 160`, exact Ramsey lower-bound graphs `R(4,4) > 17`, `R(4,5) > 24`, & `R(5,5) > 41`, & Van der Waerden witnesses `W(2;4,4) > 34`, `W(2;3,6) > 31`, & `W(3;3,3,3) > 26` | `14` |
| **Umbrella & ABI** | `Math/Theory.lean`, `Math.lean` | Re-exports all 17 pillars (`414` public / `641` total theorems); compiles 256-slot `16,384 B` `MathArenaMap` C17 ABI header (`build/math_schema_abi.h`) | — |

---

### 2. Complete 25-Problem 6-Tier Frontier Atlas Coverage

| Tier | Category | Covered Problems (Symbol & Scope) |
| :---: | :--- | :--- |
| **1** | **Doomsday (Classical Crypto & $P=NP$)** | `N=pq` (RSA), `y^2=x^3+7` (ECDLP), `SAT ∈ P`, `H^{-1}(y)` (SHA-256), `E_k(m)` (AES MixColumns) |
| **2** | **Post-Quantum Broken** | `As+e` (LWE), `mG+e` (Code/Syndrome), `f[1600]` (SHA-3 Keccak-$\chi$), `x <<< 16` (ChaCha20 ARX) |
| **3** | **Niche Locks** | `e(P,Q)` (Bilinear Pairings), `E → E'` (Isogenies), `U^T Q U` (HAWK Quadratic Form) |
| **4** | **Textbook Rewrite** | `2^{o(n)}` (ETH), `n^\omega` (Matrix Mult), `max c^T x` (Smale's 9th LP), `x_i - x_j ≡ c` (Unique Games) |
| **5** | **Millennium Million** | `ζ(s)=0` (RH), `∇·u=0` (Navier–Stokes), `Δ>0` (Yang–Mills), `H^{p,p}` (Hodge), `L(E,1)` (BSD) |
| **6** | **Numberphile / NT & Algebraic** | `perm ≠ det` (VP ≠ VNP), `3n+1` (Collatz), `2n=p+q` (Goldbach), `p, p+2` (Twin Primes) |

---

### 3. Ring-0 Freestanding Pure-GPR C17 Kernel (`src/math_ring0.c`) & Zero-Heap CLI (`src/math_cli.c`)

- **Zero libc, zero FPU/SIMD, zero indirect jumps (`blr`/`br`), zero hardware `udiv`/`sdiv`/`__divti3`**: pure software 64/128-bit long division, overflow-free `size_t` indexing.
- **Original Geometry & Algebra Kernels**: Bareiss Determinant, Smith Normal Form & 5-Stage Simplicial Homology ($\mathbb{Z}/2$ torsion on $\mathbb{RP}^2$ & $K^2$), Bunch–Kaufman Lattice Classifier, 3D Knot Seifert Analyzer, 20-Type ADE/BCFG Cartan Generator, Ryser Permanent vs Bareiss Determinant.
- **Frontier Atlas Crypto, Number Theory, Walsh, Gram & Boolean Complexity Kernels**: `check-crypto` (`aes`, `chacha20`, `keccak`, `rsa`), `check-nt` (`collatz`, `goldbach`, `twins`), `check-walsh` (`0x0356` Bent-1 vs `0x6996` PARITY_4), `math_quadform_congruence_check` ($n \le 8$, `__int128`), `classify-frontier --id 0..24`, `check-bent6` (Rothaus–Dillon `c1..c4` FWHT + `MC={3,4,4,5}`), `check-u3-blindspot` (`0x0003996c`/`0x00cacaa0` & `0xf8887000`/`0x62e240c0`), and `check-capset` ($\mathbb{F}_3^n$ zero-3AP checker, $n=3..5$).
- **Canonical Packed Binary Wire Codec (`include/math_wire.h`, `"MTH2"`)**: Built on `FLOW/sdk/flow_wire_pack.h` (canonical ULEB128 varints, zigzag signed invariants, FNV-1a64 integrity trailer, `20..80 B` bounded payload) with `pack-wire` / `unpack-wire` CLI and strict truncation/non-canonical varint rejection.
- **12 Lean 4 Certificate Emitters (`math hunt` + `math emit-cert`)**: `e8-separation`, `k3-eleven-eighths`, `rp2-torsion`, `dim7-exotic`, `trefoil-chiral`, `e8-lie-unimodular`, `perm-det-split`, `chacha20-rfc8439`, `rsa-factor-collapse`, `collatz-27-goldbach`, `walsh-bent-parseval`, and `boolean-complexity`.

- **Scope Note**: Pillars 1–15 are backed by both Lean 4 proofs and the Ring-0 C17 / Python oracle / `math_falsify.smt2` cross-checks below; Pillars 16–17 (`Math/SboxComplexity.lean` and `Math/ExtremalWitnesses.lean`) are standalone Pure-`Init` Lean 4 certificate modules verified via `leanchecker` (`Gate 0`) and `INFO` Proof-DAG distillation + isolated `Challenge` replay (`distill`).

---

## 8-Gate Verification, Z3 & INFO MDL Distill

| Gate | Command | What It Proves |
| :--- | :--- | :--- |
| **Gate 0** | `make gate0` | 19 Lean modules compile (`Init` only, `414` public / `641` total theorems across 17 pillars), `0 sorry`/`0 axiom`, `leanchecker` passes, `math_schema_abi.h` bit-exact |
| **Gate 1** | `make gate1` | `clang-format --dry-run --Werror` + `clang-tidy` zero warnings |
| **Gate 2** | `make gate2` | `math_ring0.o`: `0` undefined symbols, `0` hardware div / FP / SIMD / `blr` instructions |
| **Gate 3** | `make gate3` | `./build/math selftest`: 32 test suites `T1..T32` (`fails=0`) |
| **Gate 4** | `make gate4` | `./build/math`: zero `leanshared`, zero heap allocation (`malloc`/`free`/`calloc`/`realloc`) |
| **Gate 5** | `make gate5` | `oracles/verify_math_oracle.py`: independent exact Python verification of all lattices, complexes, surgery, knots, Lie Cartans, perm/det, crypto, NT, 25 frontier IDs, `check-walsh`, `check-bent6`, `check-u3-blindspot`, `check-capset`, `pack-wire`/`unpack-wire` (`MTH2`), & 12 `leanchecker`-verified Lean certs |
| **Gate 6** | `make gate6` | `tools/math_sabotage_check.py`: `50/50` single-fault Ring-0 mutants across 16 categories killed |
| **Gate 7** | `make gate7` | Bit-exact deterministic replay across `selftest`, lattice, homology, surgery, knot, Lie, perm-det, `check-crypto`, `check-nt`, `classify-frontier`, `check-walsh`, `check-bent6`, `check-u3-blindspot`, & `check-capset` |
| **Distill** | `make distill` | `experiments/math_mdl_distill.py`: `0` dead struct fields, `0` unused hypotheses across all 17 pillars, `.infp v2` SHA-256 decode + isolated `Challenge` replay across 12 modules (`Math.Manifold`, `Math.Complexity`, `Math.ProofComplexity`, `Math.Combinatorics`, `Math.CryptoFoundations`, `Math.ComplexityFrontiers`, `Math.MillenniumAndPrimes`, `Math.FiniteForm`, `Math.AdditiveSpectrum`, `Math.BooleanComplexity`, `Math.SboxComplexity`, `Math.ExtremalWitnesses`) |
| **SMT2** | `z3 proofs/math_falsify.smt2` | 19 QF_LIA decidability, anti-vacuity, LP duality, UG frustration, twin prime mod-6, K3 Hodge Euler, 2D Gram congruence, Walsh butterfly, $\mathfrak{su}(2)$ Casimir spacing, Bent-6/Gowers $U^3$, $\mathbb{F}_3^n$ zero-3AP & theory-falsification checks |

---

## Quick Start

```bash
make -C ../FLOW all lean CC=clang CXX=clang++
make -C MATH fmt verify-all CC=clang CXX=clang++
make -C MATH distill
z3 MATH/proofs/math_falsify.smt2
```
