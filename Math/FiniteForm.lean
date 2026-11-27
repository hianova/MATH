/-
  Math.FiniteForm — Pillar 13: General Finite-Dimensional Bilinear Forms, Congruence & Alternating Chain Complexes
  =================================================================================================================
  Pure Lean 4.36.0 formalization (`Init` only, zero Mathlib, zero `sorry`, zero `axiom`, zero `native_decide`).
  Unifies the `Lattice <-> Homology <-> Knot3D` (and `Algebra` / `CryptoFoundations`) wormhole into a
  dimension-generic engine over `Fin m -> Fin n -> Int`:
    1. General finite-dimensional vector/matrix algebra (`matVec`, `matMul`, `matTranspose`, `matId`, `quadFormN`),
       bilinearity, transpose adjointness (`<u, A v> = <A^T u, v>`), and general `n x n` Gram congruence
       `v^T (U^T Q U) v = (U v)^T Q (U v)` generalizing 2x2 `hawk_quadform_congruence`.
    2. General `d`-dimensional alternating Euler-Poincare Theorem over `GradedComplex d` (`Fin (d + 1)`),
       generalizing `Math.Homology.Chain5`, plus `d1 * d2 = 0` chain-complex composition annihilation.
    3. Exact bridge theorems linking `Math.Algebra.Mat2`, `Math.CryptoFoundations.quadForm2`,
       `Math.Lattice.e8Entry` / `e8Quad`, `Math.Homology.tetraD1` / `tetraD2` / `Chain5`,
       and `Math.Knot3D.Seifert2` symmetrized forms `V + V^T` / `seifertSymDet`.
-/
import Math.MillenniumAndPrimes

namespace Math.FiniteForm

open Math.Algebra
open Math.Lattice
open Math.Homology
open Math.Knot3D
open Math.CryptoFoundations
open Math.ComplexityFrontiers

/-! ## 1. General Finite-Dimensional Vector & Matrix Primitives -/

/-- Pointwise sum of two `n`-vectors over `Z`. -/
def vecAdd {n : Nat} (u v : Fin n → Int) : Fin n → Int :=
  fun i => u i + v i

/-- Scalar multiple of an `n`-vector over `Z`. -/
def vecScale {n : Nat} (c : Int) (v : Fin n → Int) : Fin n → Int :=
  fun i => c * v i

/-- Pointwise sum of two `m × n` integer matrices. -/
def matAdd {m n : Nat} (A B : Fin m → Fin n → Int) : Fin m → Fin n → Int :=
  fun i j => A i j + B i j

/-- Matrix-vector product `(A v)_i = sum_j A_{i,j} v_j`. -/
def matVec {m n : Nat} (A : Fin m → Fin n → Int) (v : Fin n → Int) : Fin m → Int :=
  fun i => dotInt (A i) v

/-- Matrix product `(A B)_{i,j} = sum_t A_{i,t} B_{t,j}`. -/
def matMul {m k n : Nat} (A : Fin m → Fin k → Int) (B : Fin k → Fin n → Int) :
    Fin m → Fin n → Int :=
  fun i j => dotInt (A i) (fun t => B t j)

/-- Matrix transpose `(A^T)_{j,i} = A_{i,j}`. -/
def matTranspose {m n : Nat} (A : Fin m → Fin n → Int) : Fin n → Fin m → Int :=
  fun j i => A i j

/-- `n × n` identity matrix over `Z`. -/
def matId (n : Nat) : Fin n → Fin n → Int :=
  fun i j => if i = j then 1 else 0

/-- General `m × n` bilinear form `u^T A v`. -/
def bilinearFormN {m n : Nat} (A : Fin m → Fin n → Int) (u : Fin m → Int) (v : Fin n → Int) :
    Int :=
  dotInt u (matVec A v)

/-- General `n × n` quadratic form `v^T Q v`. -/
def quadFormN {n : Nat} (Q : Fin n → Fin n → Int) (v : Fin n → Int) : Int :=
  dotInt v (matVec Q v)

/-- Symmetry predicate for a square `n × n` integer matrix. -/
def isSymMatrix {n : Nat} (Q : Fin n → Fin n → Int) : Prop :=
  ∀ i j : Fin n, Q i j = Q j i

/-- Evenness predicate for a quadratic form: `v^T Q v ≡ 0 (mod 2)` for all `v`. -/
def isEvenForm {n : Nat} (Q : Fin n → Fin n → Int) : Prop :=
  ∀ v : Fin n → Int, quadFormN Q v % 2 = 0

private theorem sumFin_zero_eq : ∀ {n : Nat}, sumFin (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | _ + 1 => by
    unfold sumFin
    dsimp only
    rw [sumFin_zero_eq]
    omega

private theorem sumFin_single :
    ∀ {n : Nat} (k : Fin n) (f : Fin n → Int),
      (∀ j : Fin n, j ≠ k → f j = 0) → sumFin f = f k
  | 0, k, _, _ => Fin.elim0 k
  | m + 1, k, f, hzero => by
    unfold sumFin
    by_cases hk : k.val = 0
    · have hk0 : k = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hk
      subst hk0
      have htail : sumFin (fun j : Fin m => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) = 0 := by
        have hfun : (fun j : Fin m => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
            (fun _ : Fin m => (0 : Int)) := by
          funext j
          apply hzero
          intro heq
          have hv := congrArg Fin.val heq
          dsimp only at hv
          omega
        rw [hfun]
        exact sumFin_zero_eq
      rw [htail]
      omega
    · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk
      have h0 : f ⟨0, Nat.zero_lt_succ m⟩ = 0 := by
        apply hzero
        intro heq
        have hv := congrArg Fin.val heq
        dsimp only at hv
        omega
      let k' : Fin m := ⟨k.val - 1, by omega⟩
      have hrec : sumFin (fun j : Fin m => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
          f ⟨k'.val + 1, Nat.succ_lt_succ k'.isLt⟩ := by
        apply sumFin_single k' (fun j : Fin m => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
        intro j hj
        apply hzero
        intro heq
        apply hj
        apply Fin.ext
        have hv := congrArg Fin.val heq
        dsimp only [k'] at hv ⊢
        omega
      have hk_eq : (⟨k'.val + 1, Nat.succ_lt_succ k'.isLt⟩ : Fin (m + 1)) = k := by
        apply Fin.ext
        dsimp only [k']
        omega
      rw [h0, hrec, hk_eq]
      omega

/-- 1. Symmetry of the general `n`-dimensional integer inner product. -/
theorem dotInt_comm {n : Nat} (u v : Fin n → Int) :
    dotInt u v = dotInt v u := by
  unfold dotInt
  congr 1
  funext i
  exact Int.mul_comm (u i) (v i)

/-- 2. Left additivity of `dotInt`. -/
theorem dotInt_add_left {n : Nat} (u w v : Fin n → Int) :
    dotInt (vecAdd u w) v = dotInt u v + dotInt w v := by
  unfold dotInt vecAdd
  have h : (fun i => (u i + w i) * v i) = (fun i => u i * v i + w i * v i) := by
    funext i
    exact Int.add_mul (u i) (w i) (v i)
  rw [h]
  exact sumFin_add (fun i => u i * v i) (fun i => w i * v i)

/-- 3. Right additivity of `dotInt`. -/
theorem dotInt_add_right {n : Nat} (u v w : Fin n → Int) :
    dotInt u (vecAdd v w) = dotInt u v + dotInt u w := by
  rw [dotInt_comm u (vecAdd v w), dotInt_add_left, dotInt_comm v u, dotInt_comm w u]

/-- 4. Left scalar homogeneity of `dotInt`. -/
theorem dotInt_scale_left {n : Nat} (c : Int) (u v : Fin n → Int) :
    dotInt (vecScale c u) v = c * dotInt u v := by
  unfold dotInt vecScale
  have h : (fun i => (c * u i) * v i) = (fun i => c * (u i * v i)) := by
    funext i
    exact Int.mul_assoc c (u i) (v i)
  rw [h]
  exact sumFin_mul_left c (fun i => u i * v i)

/-- 5. Right scalar homogeneity of `dotInt`. -/
theorem dotInt_scale_right {n : Nat} (c : Int) (u v : Fin n → Int) :
    dotInt u (vecScale c v) = c * dotInt u v := by
  rw [dotInt_comm u (vecScale c v), dotInt_scale_left, dotInt_comm v u]

/-- 6. Transposition is an exact involution. -/
theorem matTranspose_invol {m n : Nat} (A : Fin m → Fin n → Int) :
    matTranspose (matTranspose A) = A :=
  rfl

/-- 7. Contravariant transpose law `(A B)^T = B^T A^T` in arbitrary dimensions. -/
theorem matTranspose_mul {m k n : Nat} (A : Fin m → Fin k → Int) (B : Fin k → Fin n → Int) :
    matTranspose (matMul A B) = matMul (matTranspose B) (matTranspose A) := by
  funext j i
  unfold matTranspose matMul
  exact dotInt_comm (A i) (fun t => B t j)

/-- 8. Linearity of matrix-vector multiplication: `A (u + v) = A u + A v`. -/
theorem matVec_add {m n : Nat} (A : Fin m → Fin n → Int) (u v : Fin n → Int) :
    matVec A (vecAdd u v) = vecAdd (matVec A u) (matVec A v) := by
  funext i
  exact dotInt_add_right (A i) u v

/-- 9. Scalar homogeneity of matrix-vector multiplication: `A (c v) = c (A v)`. -/
theorem matVec_scale {m n : Nat} (A : Fin m → Fin n → Int) (c : Int) (v : Fin n → Int) :
    matVec A (vecScale c v) = vecScale c (matVec A v) := by
  funext i
  exact dotInt_scale_right c (A i) v

/-- 10. Compatibility of matrix multiplication and matrix-vector action: `(A B) v = A (B v)`. -/
theorem matVec_assoc {m k n : Nat} (A : Fin m → Fin k → Int) (B : Fin k → Fin n → Int)
    (v : Fin n → Int) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i
  unfold matVec matMul dotInt
  have h1 : sumFin (fun j => sumFin (fun t => A i t * B t j) * v j) =
      sumFin (fun j => sumFin (fun t => A i t * (B t j * v j))) := by
    congr 1
    funext j
    rw [← sumFin_mul_right (fun t => A i t * B t j) (v j)]
    congr 1
    funext t
    exact Int.mul_assoc (A i t) (B t j) (v j)
  have h2 : sumFin (fun j => sumFin (fun t => A i t * (B t j * v j))) =
      sumFin (fun t => sumFin (fun j => A i t * (B t j * v j))) :=
    (sumFin_swap (fun t j => A i t * (B t j * v j))).symm
  have h3 : sumFin (fun t => sumFin (fun j => A i t * (B t j * v j))) =
      sumFin (fun t => A i t * sumFin (fun j => B t j * v j)) := by
    congr 1
    funext t
    exact sumFin_mul_left (A i t) (fun j => B t j * v j)
  rw [h1, h2, h3]

/-- 11. Associativity of matrix multiplication `(A B) C = A (B C)` in arbitrary dimensions. -/
theorem matMul_assoc {m k p n : Nat} (A : Fin m → Fin k → Int) (B : Fin k → Fin p → Int)
    (C : Fin p → Fin n → Int) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  change matVec (matMul A B) (fun t => C t j) i = matVec A (matVec B (fun t => C t j)) i
  rw [matVec_assoc]

/-- 12. Identity matrix action `I_n v = v`. -/
theorem matVec_id {n : Nat} (v : Fin n → Int) :
    matVec (matId n) v = v := by
  funext i
  unfold matVec dotInt matId
  have hs := sumFin_single i (fun j => (if i = j then (1 : Int) else 0) * v j) (fun j hj => by
    have hne : i ≠ j := fun h => hj h.symm
    simp [hne])
  simp only [↓reduceIte, Int.one_mul] at hs
  exact hs

/-- 13. Left and right identity laws for `matId`. -/
theorem matMul_id_left_right {m n : Nat} (A : Fin m → Fin n → Int) :
    matMul (matId m) A = A ∧ matMul A (matId n) = A := by
  constructor
  · funext i j
    change matVec (matId m) (fun t => A t j) i = A i j
    rw [matVec_id]
  · funext i j
    unfold matMul dotInt matId
    have hs := sumFin_single j (fun t => A i t * (if t = j then (1 : Int) else 0)) (fun t ht => by
      simp [ht])
    simp only [↓reduceIte, Int.mul_one] at hs
    exact hs

/-- 14. General Transpose Adjointness Theorem: `<u, A v> = <A^T u, v>` for arbitrary `m, n : Nat`. -/
theorem dotInt_matVec_transpose {m n : Nat} (A : Fin m → Fin n → Int)
    (u : Fin m → Int) (v : Fin n → Int) :
    dotInt u (matVec A v) = dotInt (matVec (matTranspose A) u) v := by
  unfold matVec matTranspose dotInt
  have h1 : sumFin (fun i => u i * sumFin (fun j => A i j * v j)) =
      sumFin (fun i => sumFin (fun j => u i * (A i j * v j))) := by
    congr 1
    funext i
    exact (sumFin_mul_left (u i) (fun j => A i j * v j)).symm
  have h2 : sumFin (fun i => sumFin (fun j => u i * (A i j * v j))) =
      sumFin (fun j => sumFin (fun i => u i * (A i j * v j))) :=
    sumFin_swap (fun i j => u i * (A i j * v j))
  have h3 : sumFin (fun j => sumFin (fun i => u i * (A i j * v j))) =
      sumFin (fun j => sumFin (fun i => A i j * u i) * v j) := by
    congr 1
    funext j
    rw [← sumFin_mul_right (fun i => A i j * u i) (v j)]
    congr 1
    funext i
    rw [Int.mul_comm (A i j) (u i), Int.mul_assoc (u i) (A i j) (v j)]
  rw [h1, h2, h3]

/-- 15. Rectangular Gram Congruence Theorem: `v^T (U^T Q U) v = (U v)^T Q (U v)` for arbitrary `k, n : Nat`. -/
theorem quadFormN_congruence_rect {k n : Nat} (U : Fin k → Fin n → Int)
    (Q : Fin k → Fin k → Int) (v : Fin n → Int) :
    quadFormN (matMul (matTranspose U) (matMul Q U)) v = quadFormN Q (matVec U v) := by
  unfold quadFormN
  rw [matVec_assoc, matVec_assoc]
  rw [dotInt_comm v (matVec (matTranspose U) (matVec Q (matVec U v)))]
  rw [← dotInt_matVec_transpose U (matVec Q (matVec U v)) v]
  exact dotInt_comm (matVec Q (matVec U v)) (matVec U v)

/-- 16. General `n × n` Gram Congruence Theorem: `v^T (U^T Q U) v = (U v)^T Q (U v)` for arbitrary `n : Nat`. -/
theorem quadFormN_congruence {n : Nat} (U Q : Fin n → Fin n → Int) (v : Fin n → Int) :
    quadFormN (matMul (matTranspose U) (matMul Q U)) v = quadFormN Q (matVec U v) :=
  quadFormN_congruence_rect U Q v

/-- 17. Quadratic homogeneity: `Q(c v) = c^2 Q(v)`. -/
theorem quadFormN_scale {n : Nat} (Q : Fin n → Fin n → Int) (c : Int) (v : Fin n → Int) :
    quadFormN Q (vecScale c v) = c * c * quadFormN Q v := by
  unfold quadFormN
  rw [matVec_scale, dotInt_scale_left, dotInt_scale_right, Int.mul_assoc]

/-- 18. Symmetry of `bilinearFormN` under a symmetric matrix `Q`. -/
theorem bilinearFormN_sym {n : Nat} (Q : Fin n → Fin n → Int) (hSym : isSymMatrix Q)
    (u v : Fin n → Int) :
    bilinearFormN Q u v = bilinearFormN Q v u := by
  unfold bilinearFormN
  rw [dotInt_matVec_transpose]
  have hQT : matTranspose Q = Q := by
    funext i j
    exact (hSym i j).symm
  rw [hQT, dotInt_comm]

/-- 19. Polarization identity for symmetric quadratic forms: `Q(u + v) = Q(u) + Q(v) + 2 B(u, v)`. -/
theorem quadFormN_polarization {n : Nat} (Q : Fin n → Fin n → Int) (hSym : isSymMatrix Q)
    (u v : Fin n → Int) :
    quadFormN Q (vecAdd u v) = quadFormN Q u + quadFormN Q v + 2 * bilinearFormN Q u v := by
  unfold quadFormN
  rw [matVec_add, dotInt_add_left, dotInt_add_right, dotInt_add_right]
  have huv : dotInt v (matVec Q u) = bilinearFormN Q u v :=
    (bilinearFormN_sym Q hSym u v).symm
  change dotInt u (matVec Q u) + dotInt u (matVec Q v) +
      (dotInt v (matVec Q u) + dotInt v (matVec Q v)) =
    dotInt u (matVec Q u) + dotInt v (matVec Q v) + 2 * bilinearFormN Q u v
  rw [huv]
  change dotInt u (matVec Q u) + bilinearFormN Q u v +
      (bilinearFormN Q u v + dotInt v (matVec Q v)) =
    dotInt u (matVec Q u) + dotInt v (matVec Q v) + 2 * bilinearFormN Q u v
  omega

/-- 20. Gram congruence preserves symmetry, evenness, and unit-vector obstruction in any dimension. -/
theorem quadFormN_congruence_preserves_even_sym {k n : Nat}
    (U : Fin k → Fin n → Int) (Q : Fin k → Fin k → Int)
    (hSym : isSymMatrix Q) (hEven : isEvenForm Q) :
    isSymMatrix (matMul (matTranspose U) (matMul Q U)) ∧
      isEvenForm (matMul (matTranspose U) (matMul Q U)) ∧
      (∀ v : Fin n → Int, quadFormN (matMul (matTranspose U) (matMul Q U)) v ≠ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have hT : matTranspose (matMul (matTranspose U) (matMul Q U)) =
        matMul (matTranspose U) (matMul Q U) := by
      rw [matTranspose_mul, matTranspose_mul, matTranspose_invol]
      have hQT : matTranspose Q = Q := by
        funext a b
        exact (hSym a b).symm
      rw [hQT, matMul_assoc]
    exact congrFun (congrFun hT j) i
  · intro v
    rw [quadFormN_congruence_rect]
    exact hEven (matVec U v)
  · intro v
    rw [quadFormN_congruence_rect]
    have he := hEven (matVec U v)
    omega

/-- 21. Symmetrization `A + A^T` is always symmetric and yields `v^T (A + A^T) v = 2 * (v^T A v)`, hence even. -/
theorem symmetrize_quadFormN_even {n : Nat} (A : Fin n → Fin n → Int) :
    isSymMatrix (matAdd A (matTranspose A)) ∧
      (∀ v : Fin n → Int, quadFormN (matAdd A (matTranspose A)) v = 2 * quadFormN A v) ∧
      isEvenForm (matAdd A (matTranspose A)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold matAdd matTranspose
    omega
  · intro v
    unfold quadFormN
    have hsplit : matVec (matAdd A (matTranspose A)) v =
        vecAdd (matVec A v) (matVec (matTranspose A) v) := by
      funext i
      unfold matVec matAdd vecAdd dotInt
      rw [← sumFin_add]
      congr 1
      funext j
      exact Int.add_mul (A i j) (matTranspose A i j) (v j)
    rw [hsplit, dotInt_add_right]
    have htr : dotInt v (matVec (matTranspose A) v) = dotInt v (matVec A v) := by
      rw [dotInt_comm v (matVec (matTranspose A) v)]
      exact (dotInt_matVec_transpose A v v).symm
    rw [htr]
    omega
  · intro v
    have hsplit : matVec (matAdd A (matTranspose A)) v =
        vecAdd (matVec A v) (matVec (matTranspose A) v) := by
      funext i
      unfold matVec matAdd vecAdd dotInt
      rw [← sumFin_add]
      congr 1
      funext j
      exact Int.add_mul (A i j) (matTranspose A i j) (v j)
    have h2 : quadFormN (matAdd A (matTranspose A)) v = 2 * quadFormN A v := by
      unfold quadFormN
      rw [hsplit, dotInt_add_right]
      have htr : dotInt v (matVec (matTranspose A) v) = dotInt v (matVec A v) := by
        rw [dotInt_comm v (matVec (matTranspose A) v)]
        exact (dotInt_matVec_transpose A v v).symm
      rw [htr]
      omega
    omega


/-! ## 2. General `d`-Dimensional Alternating Chain Complex & Euler-Poincare Theorem -/

/-- Alternating sign `(-1)^k`. -/
def altSign (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

/-- Alternating finite sum `sum_{k=0}^{n-1} (-1)^k f(k)` built directly on `sumFin`. -/
def altSumFin {n : Nat} (f : Fin n → Int) : Int :=
  sumFin (fun i => altSign i.val * f i)

private theorem altSign_succ (k : Nat) : altSign (k + 1) = - altSign k := by
  unfold altSign
  have h : (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 := by omega
  by_cases hk : k % 2 = 0
  · have hn : (k + 1) % 2 ≠ 0 := by omega
    simp [hk, hn]
  · have hn : (k + 1) % 2 = 0 := by omega
    simp [hk, hn]

/-- 22. Additivity and subtraction of `altSumFin`. -/
theorem altSumFin_add_sub {n : Nat} (f g : Fin n → Int) :
    altSumFin (fun i => f i + g i) = altSumFin f + altSumFin g ∧
      altSumFin (fun i => f i - g i) = altSumFin f - altSumFin g := by
  constructor
  · unfold altSumFin
    have h : (fun i : Fin n => altSign i.val * (f i + g i)) =
        (fun i => altSign i.val * f i + altSign i.val * g i) := by
      funext i
      exact Int.mul_add (altSign i.val) (f i) (g i)
    rw [h]
    exact sumFin_add (fun i => altSign i.val * f i) (fun i => altSign i.val * g i)
  · unfold altSumFin
    have h : (fun i : Fin n => altSign i.val * (f i - g i)) =
        (fun i => altSign i.val * f i + -(altSign i.val * g i)) := by
      funext i
      rw [Int.mul_sub]
      omega
    rw [h, sumFin_add]
    have hneg : sumFin (fun i => -(altSign i.val * g i)) = - sumFin (fun i => altSign i.val * g i) := by
      have hm : (fun i : Fin n => -(altSign i.val * g i)) = (fun i => (-1 : Int) * (altSign i.val * g i)) := by
        funext i
        omega
      rw [hm, sumFin_mul_left]
      omega
    rw [hneg]
    omega

/-- Exact telescoping identity for alternating rank sums over arbitrary `n : Nat`. -/
theorem altSumFin_rank_telescope :
    ∀ (n : Nat) (r : Fin (n + 1) → Int),
      altSumFin (fun k : Fin n =>
        r ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ + r ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) =
      r ⟨0, Nat.zero_lt_succ n⟩ - altSign n * r ⟨n, Nat.lt_succ_self n⟩
  | 0, r => by
    unfold altSumFin sumFin altSign
    simp only [Nat.zero_mod, ↓reduceIte, Int.one_mul]
    omega
  | m + 1, r => by
    unfold altSumFin sumFin
    dsimp only
    have h0 : altSign 0 = 1 := rfl
    let r' : Fin (m + 1) → Int := fun j => r ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    have htail :
        sumFin (fun k : Fin m =>
          altSign (k.val + 1) *
            (r ⟨k.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ k.isLt)⟩ +
             r ⟨k.val + 2, Nat.succ_lt_succ (Nat.succ_lt_succ k.isLt)⟩)) =
        - altSumFin (fun k : Fin m =>
            r' ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ + r' ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩) := by
      unfold altSumFin
      have hfn :
          (fun k : Fin m =>
            altSign (k.val + 1) *
              (r ⟨k.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ k.isLt)⟩ +
               r ⟨k.val + 2, Nat.succ_lt_succ (Nat.succ_lt_succ k.isLt)⟩)) =
          (fun k : Fin m => (-1 : Int) * (altSign k.val *
            (r' ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ + r' ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩))) := by
        funext k
        rw [altSign_succ k.val]
        dsimp only [r']
        rw [Int.neg_mul]
        have hneg1 : ∀ a : Int, (-1 : Int) * a = -a := fun a => by omega
        rw [hneg1]
      rw [hfn, sumFin_mul_left]
      dsimp only
      omega
    have ih := altSumFin_rank_telescope m r'
    have hsuc : altSign (m + 1) = - altSign m := altSign_succ m
    rw [h0, Int.one_mul, htail, ih, hsuc]
    dsimp only [r']
    rw [Int.neg_mul]
    omega

/-- General `d`-dimensional graded chain complex with simplex counts `faces` and boundary ranks `rank`. -/
structure GradedComplex (d : Nat) where
  faces : Fin (d + 1) → Int
  rank : Fin (d + 2) → Int
  rank_zero : rank ⟨0, Nat.zero_lt_succ (d + 1)⟩ = 0
  rank_top : rank ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ = 0

/-- Rank-nullity Betti number `beta_k = f_k - r_k - r_{k+1}` at degree `k : Fin (d + 1)`. -/
def GradedComplex.betti {d : Nat} (c : GradedComplex d) (k : Fin (d + 1)) : Int :=
  c.faces k - c.rank ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ - c.rank ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩

/-- 23. General Alternating Euler-Poincare Theorem for arbitrary dimension `d : Nat`: `altSum(beta) = altSum(f)`. -/
theorem euler_poincare_general (d : Nat) (c : GradedComplex d) :
    altSumFin c.betti = altSumFin c.faces := by
  have hbetti : c.betti = (fun k : Fin (d + 1) =>
      c.faces k - (c.rank ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ +
        c.rank ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)) := by
    funext k
    unfold GradedComplex.betti
    omega
  rw [hbetti, (altSumFin_add_sub c.faces _).2]
  rw [altSumFin_rank_telescope (d + 1) c.rank, c.rank_zero, c.rank_top]
  rw [Int.mul_zero]
  omega

/-- 24. Chain-complex composition law: `d1 * d2 = 0` implies `d1 (d2 v) = 0` for every chain `v`. -/
theorem chain_boundary_sq_zero {m k n : Nat} (d1 : Fin m → Fin k → Int) (d2 : Fin k → Fin n → Int)
    (hComp : ∀ i j, matMul d1 d2 i j = 0) (v : Fin n → Int) (i : Fin m) :
    matVec d1 (matVec d2 v) i = 0 := by
  have hassoc := congrFun (matVec_assoc d1 d2 v) i
  rw [← hassoc]
  unfold matVec dotInt
  have hzero : (fun j : Fin n => matMul d1 d2 i j * v j) = (fun _ : Fin n => (0 : Int)) := by
    funext j
    rw [hComp i j]
    exact Int.zero_mul (v j)
  rw [hzero]
  exact sumFin_zero_eq


/-! ## 3. Concrete Bridge Theorems (`Algebra`, `CryptoFoundations`, `Lattice`, `Homology`, `Knot3D`) -/

/-- Embed `Math.Algebra.Mat2` into `Fin 2 -> Fin 2 -> Int`. -/
def mat2ToFin2 (m : Mat2) : Fin 2 → Fin 2 → Int :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => m.a
    | 0, 1 => m.b
    | 1, 0 => m.c
    | _, _ => m.d

/-- Extract a `Math.Algebra.Mat2` from a `Fin 2 -> Fin 2 -> Int` matrix. -/
def fin2ToMat2 (A : Fin 2 → Fin 2 → Int) : Mat2 :=
  { a := A 0 0, b := A 0 1, c := A 1 0, d := A 1 1 }

/-- Embed `(x, y)` into `Fin 2 -> Int`. -/
def vec2ToFin2 (x y : Int) : Fin 2 → Int :=
  fun i => if i.val = 0 then x else y

private theorem fin2_cases (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i := by
  intro ⟨i, hi⟩
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | _ + 2 => omega

private theorem sumFin_2 (f : Fin 2 → Int) : sumFin f = f 0 + f 1 := by
  simp only [sumFin]
  change f 0 + (f 1 + 0) = f 0 + f 1
  omega

private theorem sumFin_5 (f : Fin 5 → Int) :
    sumFin f = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp only [sumFin]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + 0)))) = f 0 + f 1 + f 2 + f 3 + f 4
  omega

private theorem sumFin_6 (f : Fin 6 → Int) :
    sumFin f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [sumFin]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + 0))))) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5
  omega

private theorem sumFin_8 (f : Fin 8 → Int) :
    sumFin f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp only [sumFin]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + 0))))))) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7
  omega

/-- 25. `Algebra` bridge: `Mat2` identity, transpose, multiplication, and `quadForm2` match the general engine. -/
theorem algebra_mat2_bridge (u q : Mat2) (vx vy : Int) :
    mat2ToFin2 id2 = matId 2 ∧
      matTranspose (mat2ToFin2 u) = mat2ToFin2 (transpose2 u) ∧
      matMul (mat2ToFin2 u) (mat2ToFin2 q) = mat2ToFin2 (mul2 u q) ∧
      quadFormN (mat2ToFin2 q) (vec2ToFin2 vx vy) = quadForm2 q vx vy ∧
      quadForm2 (mul2 (transpose2 u) (mul2 q u)) vx vy =
        quadForm2 q (u.a * vx + u.b * vy) (u.c * vx + u.d * vy) := by
  have hid : mat2ToFin2 id2 = matId 2 := by
    funext i j
    refine fin2_cases (fun i => mat2ToFin2 id2 i j = matId 2 i j) ?_ ?_ i <;>
      refine fin2_cases (fun j => mat2ToFin2 id2 _ j = matId 2 _ j) (by decide) (by decide) j
  have htr : matTranspose (mat2ToFin2 u) = mat2ToFin2 (transpose2 u) := by
    funext i j
    refine fin2_cases (fun i => matTranspose (mat2ToFin2 u) i j = mat2ToFin2 (transpose2 u) i j) ?_ ?_ i <;>
      refine fin2_cases (fun j => matTranspose (mat2ToFin2 u) _ j = mat2ToFin2 (transpose2 u) _ j) rfl rfl j
  have hmul : ∀ x y : Mat2, matMul (mat2ToFin2 x) (mat2ToFin2 y) = mat2ToFin2 (mul2 x y) := by
    intro x y
    funext i j
    refine fin2_cases (fun i => matMul (mat2ToFin2 x) (mat2ToFin2 y) i j = mat2ToFin2 (mul2 x y) i j) ?_ ?_ i <;>
      refine fin2_cases (fun j => matMul (mat2ToFin2 x) (mat2ToFin2 y) _ j = mat2ToFin2 (mul2 x y) _ j)
        (by unfold matMul dotInt; dsimp only; rw [sumFin_2]; rfl)
        (by unfold matMul dotInt; dsimp only; rw [sumFin_2]; rfl) j
  have hqf : ∀ (m : Mat2) (x y : Int),
      quadFormN (mat2ToFin2 m) (vec2ToFin2 x y) = quadForm2 m x y := by
    intro m x y
    unfold quadFormN matVec dotInt
    dsimp only
    rw [sumFin_2, sumFin_2, sumFin_2]
    change x * (m.a * x + m.b * y) + y * (m.c * x + m.d * y) = quadForm2 m x y
    rfl
  refine ⟨hid, htr, hmul u q, hqf q vx vy, ?_⟩
  have hcon := quadFormN_congruence (mat2ToFin2 u) (mat2ToFin2 q) (vec2ToFin2 vx vy)
  rw [hmul q u, htr, hmul (transpose2 u) (mul2 q u), hqf _ vx vy] at hcon
  have hmv : matVec (mat2ToFin2 u) (vec2ToFin2 vx vy) =
      vec2ToFin2 (u.a * vx + u.b * vy) (u.c * vx + u.d * vy) := by
    funext i
    refine fin2_cases (fun i => matVec (mat2ToFin2 u) (vec2ToFin2 vx vy) i =
        vec2ToFin2 (u.a * vx + u.b * vy) (u.c * vx + u.d * vy) i)
      (by unfold matVec dotInt; rw [sumFin_2]; rfl)
      (by unfold matVec dotInt; rw [sumFin_2]; rfl) i
  rw [hmv, hqf q] at hcon
  exact hcon

private theorem e8Quad_eq_quadFormN (v : Fin 8 → Int) :
    quadFormN e8Entry v = e8Quad v := by
  unfold quadFormN matVec dotInt e8Quad
  rw [sumFin_8]
  simp only [sumFin_8]
  rw [(by decide : e8Entry 0 0 = 2), (by decide : e8Entry 0 1 = -1),
      (by decide : e8Entry 0 2 = 0), (by decide : e8Entry 0 3 = 0),
      (by decide : e8Entry 0 4 = 0), (by decide : e8Entry 0 5 = 0),
      (by decide : e8Entry 0 6 = 0), (by decide : e8Entry 0 7 = 0),
      (by decide : e8Entry 1 0 = -1), (by decide : e8Entry 1 1 = 2),
      (by decide : e8Entry 1 2 = -1), (by decide : e8Entry 1 3 = 0),
      (by decide : e8Entry 1 4 = 0), (by decide : e8Entry 1 5 = 0),
      (by decide : e8Entry 1 6 = 0), (by decide : e8Entry 1 7 = 0),
      (by decide : e8Entry 2 0 = 0), (by decide : e8Entry 2 1 = -1),
      (by decide : e8Entry 2 2 = 2), (by decide : e8Entry 2 3 = -1),
      (by decide : e8Entry 2 4 = 0), (by decide : e8Entry 2 5 = 0),
      (by decide : e8Entry 2 6 = 0), (by decide : e8Entry 2 7 = -1),
      (by decide : e8Entry 3 0 = 0), (by decide : e8Entry 3 1 = 0),
      (by decide : e8Entry 3 2 = -1), (by decide : e8Entry 3 3 = 2),
      (by decide : e8Entry 3 4 = -1), (by decide : e8Entry 3 5 = 0),
      (by decide : e8Entry 3 6 = 0), (by decide : e8Entry 3 7 = 0),
      (by decide : e8Entry 4 0 = 0), (by decide : e8Entry 4 1 = 0),
      (by decide : e8Entry 4 2 = 0), (by decide : e8Entry 4 3 = -1),
      (by decide : e8Entry 4 4 = 2), (by decide : e8Entry 4 5 = -1),
      (by decide : e8Entry 4 6 = 0), (by decide : e8Entry 4 7 = 0),
      (by decide : e8Entry 5 0 = 0), (by decide : e8Entry 5 1 = 0),
      (by decide : e8Entry 5 2 = 0), (by decide : e8Entry 5 3 = 0),
      (by decide : e8Entry 5 4 = -1), (by decide : e8Entry 5 5 = 2),
      (by decide : e8Entry 5 6 = -1), (by decide : e8Entry 5 7 = 0),
      (by decide : e8Entry 6 0 = 0), (by decide : e8Entry 6 1 = 0),
      (by decide : e8Entry 6 2 = 0), (by decide : e8Entry 6 3 = 0),
      (by decide : e8Entry 6 4 = 0), (by decide : e8Entry 6 5 = -1),
      (by decide : e8Entry 6 6 = 2), (by decide : e8Entry 6 7 = 0),
      (by decide : e8Entry 7 0 = 0), (by decide : e8Entry 7 1 = 0),
      (by decide : e8Entry 7 2 = -1), (by decide : e8Entry 7 3 = 0),
      (by decide : e8Entry 7 4 = 0), (by decide : e8Entry 7 5 = 0),
      (by decide : e8Entry 7 6 = 0), (by decide : e8Entry 7 7 = 2)]
  simp only [Int.zero_mul, Int.add_zero, Int.zero_add, Int.mul_add, Int.neg_mul, Int.mul_neg,
    Int.one_mul]
  have c10 : v 1 * v 0 = v 0 * v 1 := Int.mul_comm _ _
  have c21 : v 2 * v 1 = v 1 * v 2 := Int.mul_comm _ _
  have c32 : v 3 * v 2 = v 2 * v 3 := Int.mul_comm _ _
  have c43 : v 4 * v 3 = v 3 * v 4 := Int.mul_comm _ _
  have c54 : v 5 * v 4 = v 4 * v 5 := Int.mul_comm _ _
  have c65 : v 6 * v 5 = v 5 * v 6 := Int.mul_comm _ _
  have c72 : v 7 * v 2 = v 2 * v 7 := Int.mul_comm _ _
  have hmul2 : ∀ x y : Int, x * (2 * y) = 2 * (x * y) := by
    intro x y
    rw [Int.mul_left_comm]
  repeat rw [hmul2]
  omega

/-- 26. `Lattice` bridge: `E_8` Cartan matrix is symmetric and even under `quadFormN`, and every pullback `U^T E_8 U` remains symmetric, even, and unit-vector free. -/
theorem lattice_e8_bridge {n : Nat} (U : Fin 8 → Fin n → Int) (v : Fin n → Int)
    (w : Fin 8 → Int) :
    quadFormN e8Entry w = e8Quad w ∧
      isSymMatrix e8Entry ∧
      isEvenForm e8Entry ∧
      isSymMatrix (matMul (matTranspose U) (matMul e8Entry U)) ∧
      quadFormN (matMul (matTranspose U) (matMul e8Entry U)) v ≠ 1 := by
  have hSym : isSymMatrix e8Entry := e8_symm
  have hEven : isEvenForm e8Entry := by
    intro x
    rw [e8Quad_eq_quadFormN]
    exact e8_quad_even x
  have hCong := quadFormN_congruence_preserves_even_sym U e8Entry hSym hEven
  exact ⟨e8Quad_eq_quadFormN w, hSym, hEven, hCong.1, hCong.2.2 v⟩

/-- Embed a 5-stage `Math.Homology.Chain5` complex into a general `GradedComplex 4`. -/
def chain5ToGraded (c : Chain5) : GradedComplex 4 where
  faces k :=
    match k.val with
    | 0 => (c.f0 : Int)
    | 1 => (c.f1 : Int)
    | 2 => (c.f2 : Int)
    | 3 => (c.f3 : Int)
    | _ => (c.f4 : Int)
  rank k :=
    match k.val with
    | 0 => 0
    | 1 => (c.r1 : Int)
    | 2 => (c.r2 : Int)
    | 3 => (c.r3 : Int)
    | 4 => (c.r4 : Int)
    | _ => 0
  rank_zero := rfl
  rank_top := rfl

/-- 27. `Homology` bridge: `tetraD1`/`tetraD2` satisfies `matMul tetraD1 tetraD2 = 0` and `Chain5` Euler-Poincare follows from `euler_poincare_general 4`. -/
theorem homology_bridge (c : Chain5) (chain : Fin 4 → Int) (v : Fin 4) :
    (∀ i j : Fin 4, matMul tetraD1 tetraD2 i j = 0) ∧
      matVec tetraD1 (matVec tetraD2 chain) v = 0 ∧
      altSumFin (chain5ToGraded c).faces = eulerAlt c ∧
      altSumFin (chain5ToGraded c).betti = bettiEulerAlt c ∧
      bettiEulerAlt c = eulerAlt c := by
  have hMat : ∀ i j : Fin 4, matMul tetraD1 tetraD2 i j = 0 := by
    intro i j
    have he := tetra_d1_d2_zero i j
    unfold tetraD1D2Entry at he
    unfold matMul dotInt
    rw [sumFin_6]
    exact he
  have hChain : matVec tetraD1 (matVec tetraD2 chain) v = 0 :=
    chain_boundary_sq_zero tetraD1 tetraD2 hMat chain v
  have hf : altSumFin (chain5ToGraded c).faces = eulerAlt c := by
    unfold altSumFin
    rw [sumFin_5]
    change (1 : Int) * (c.f0 : Int) + (-1 : Int) * (c.f1 : Int) + (1 : Int) * (c.f2 : Int) +
        (-1 : Int) * (c.f3 : Int) + (1 : Int) * (c.f4 : Int) = eulerAlt c
    unfold eulerAlt
    omega
  have hb : altSumFin (chain5ToGraded c).betti = bettiEulerAlt c := by
    unfold altSumFin
    rw [sumFin_5]
    change (1 : Int) * ((c.f0 : Int) - 0 - (c.r1 : Int)) +
        (-1 : Int) * ((c.f1 : Int) - (c.r1 : Int) - (c.r2 : Int)) +
        (1 : Int) * ((c.f2 : Int) - (c.r2 : Int) - (c.r3 : Int)) +
        (-1 : Int) * ((c.f3 : Int) - (c.r3 : Int) - (c.r4 : Int)) +
        (1 : Int) * ((c.f4 : Int) - (c.r4 : Int) - 0) = bettiEulerAlt c
    unfold bettiEulerAlt betti0 betti1 betti2 betti3 betti4
    omega
  have hep := euler_poincare_general 4 (chain5ToGraded c)
  rw [hf, hb] at hep
  exact ⟨hMat, hChain, hf, hb, hep⟩

/-- Symmetrized 2x2 Seifert intersection matrix `V + V^T` embedded in `Fin 2 -> Fin 2 -> Int`. -/
def seifertSymMat (v : Seifert2) : Fin 2 → Fin 2 → Int :=
  matAdd (mat2ToFin2 v) (matTranspose (mat2ToFin2 v))

/-- 28. `Knot3D` bridge: `seifertSymMat V = V + V^T` is symmetric, even (`x^T (V + V^T) x = 2 x^T V x`), and has exact determinant `seifertSymDet V`. -/
theorem knot3d_seifert_bridge (v : Seifert2) (x : Fin 2 → Int) :
    isSymMatrix (seifertSymMat v) ∧
      quadFormN (seifertSymMat v) x = 2 * quadFormN (mat2ToFin2 v) x ∧
      quadFormN (seifertSymMat v) x % 2 = 0 ∧
      det2 (fin2ToMat2 (seifertSymMat v)) = seifertSymDet v := by
  have hSym := symmetrize_quadFormN_even (mat2ToFin2 v)
  have hDet : det2 (fin2ToMat2 (seifertSymMat v)) = seifertSymDet v := by
    change (v.a + v.a) * (v.d + v.d) - (v.b + v.c) * (v.c + v.b) = seifertSymDet v
    unfold seifertSymDet
    have h4 : (v.a + v.a) * (v.d + v.d) = 4 * v.a * v.d := by
      simp only [Int.add_mul, Int.mul_add]
      have ha : 4 * v.a * v.d = 4 * (v.a * v.d) := Int.mul_assoc 4 v.a v.d
      omega
    have hbc : v.c + v.b = v.b + v.c := Int.add_comm v.c v.b
    rw [h4, hbc]
  exact ⟨hSym.1, hSym.2.1 x, hSym.2.2 x, hDet⟩

end Math.FiniteForm
