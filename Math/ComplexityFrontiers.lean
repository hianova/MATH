/-
  Math.ComplexityFrontiers — Layer 4b: Tier 4 Complexity Boundaries & VP != VNP (Pure Init)
  =========================================================================================
  Pure Lean 4.36.0 formalization (`Init` only, zero Mathlib, zero `sorry`, zero `axiom`).
  Covers Tier 4 (Textbook Rewrite) & Tier 6 algebraic complexity:
    13. 2^{o(n)}        (ETH subexponential barrier vs quadratic P-time collapse & linear reduction transfer)
    14. n^omega         (Matrix multiplication output lower bound, Strassen omega <= log2(7) < 2.82)
    15. max c^T x       (Smale's 9th: general n-dim integer LP weak duality, complementary slackness, bit-length gap)
    16. x_i - x_j ≡ c   (Unique Games path propagation, 3-cycle frustration no-go, exact 2/3 witness)
    22. perm != det     (VP vs VNP projection transfer & char-0 vs char-2 J_3 collapse contrast)
-/
import Math.CryptoFoundations

namespace Math.ComplexityFrontiers

open Math.Algebra
open Math.Complexity
open Math.ProofComplexity
open Math.CryptoFoundations

/-! ## 13. Exponential Time Hypothesis (`2^{o(n)}`) -/

/-- Exact cubic domination: for all `u >= 10`, `u^3 < 2^u`. -/
theorem pow2_beats_cube (u : Nat) (hu : 10 ≤ u) : u * u * u < 2 ^ u := by
  induction u with
  | zero => exact absurd hu (by omega)
  | succ k ih =>
    by_cases hk : k < 10
    · have hk9 : k = 9 := by omega
      subst hk9; decide
    · have ih' := ih (by omega)
      have hge10 : 10 ≤ k := by omega
      have hstep : (k + 1) * (k + 1) * (k + 1) =
          k * k * k + (3 * (k * k) + 3 * k + 1) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        have h3 : 3 * k * k = 3 * (k * k) := Nat.mul_assoc 3 k k
        have h3b : k * (k * 1) = k * k := by simp
        omega
      have hk2 : 3 * (k * k) + 3 * k + 1 ≤ k * k * k := by
        have h10k : 10 * (k * k) ≤ k * (k * k) := Nat.mul_le_mul_right (k * k) hge10
        have hk3 : k * k * k = k * (k * k) := Nat.mul_assoc k k k
        have h10k1 : 10 * k ≤ k * k := Nat.mul_le_mul_right k hge10
        omega
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
        rw [Nat.pow_succ]
        omega
      omega

/-- Subquadratic time bound `T(n) <= c * n^2` violates ETH (`T(n) >= 2^{n / k}`). -/
theorem eth_contradicts_poly_time (T : Nat → Nat) (c k : Nat)
    (hk : 1 ≤ k)
    (hPoly : ∀ n, T n ≤ c * (n * n))
    (hETH : ∀ n, 2 ^ (n / k) ≤ T n) : False := by
  let u := max 10 (c * k * k + 1)
  have hu10 : 10 ≤ u := Nat.le_max_left 10 _
  have huck : c * k * k + 1 ≤ u := Nat.le_max_right 10 _
  have hdiv : (u * k) / k = u := Nat.mul_div_left u hk
  have hlo : 2 ^ u ≤ T (u * k) := by
    have h := hETH (u * k)
    rw [hdiv] at h
    exact h
  have hhi : T (u * k) ≤ c * ((u * k) * (u * k)) := hPoly (u * k)
  have hcube : u * u * u < 2 ^ u := pow2_beats_cube u hu10
  have hre : c * ((u * k) * (u * k)) = (c * k * k) * (u * u) := by
    have h1 : (u * k) * (u * k) = (k * k) * (u * u) := by
      rw [Nat.mul_assoc u k (u * k), Nat.mul_left_comm k u k, ← Nat.mul_assoc u u (k * k),
        Nat.mul_comm (u * u) (k * k)]
    rw [h1, ← Nat.mul_assoc c (k * k) (u * u), Nat.mul_assoc c k k]
  have hmul : (c * k * k) * (u * u) ≤ u * (u * u) := Nat.mul_le_mul_right (u * u) (by omega)
  have hassoc : u * (u * u) = u * u * u := (Nat.mul_assoc u u u).symm
  omega

/-- Linear-size reduction with monotone target runtime transfers exponential ETH lower bounds. -/
theorem linear_reduction_transfers_eth (T1 T2 : Nat → Nat) (cr k1 : Nat)
    (hMono : ∀ a b, a ≤ b → T2 a ≤ T2 b)
    (hRed : ∀ n, T1 n ≤ T2 (cr * n))
    (hEth1 : ∀ n, 2 ^ (n / k1) ≤ T1 n) :
    ∀ n, 2 ^ ((n / cr) / k1) ≤ T2 n := by
  intro n
  have h1 : 2 ^ ((n / cr) / k1) ≤ T1 (n / cr) := hEth1 (n / cr)
  have h2 : T1 (n / cr) ≤ T2 (cr * (n / cr)) := hRed (n / cr)
  have h3 : T2 (cr * (n / cr)) ≤ T2 n := hMono _ _ (Nat.mul_div_le n cr)
  omega


/-! ## 14. Matrix Multiplication (`n^ω`) -/

/-- Reading/writing `n^2` matrix entries bounds total work from below (`n^2 <= work`, hence `n <= work`). -/
theorem matmul_output_lower_bound (n work : Nat) (hn : 1 ≤ n) (h : n * n ≤ work) :
    n ≤ work := by
  have hn2 : n ≤ n * n := Nat.le_mul_of_pos_right n hn
  omega

/-- Strassen recursion exponent strictly sits in `(2, 3)`: `4^k < 7^k < 8^k` for all `k >= 1`. -/
theorem strassen_between_2_and_3 (k : Nat) (hk : 1 ≤ k) :
    (4 : Nat) ^ k < 7 ^ k ∧ (7 : Nat) ^ k < 8 ^ k := by
  constructor
  · induction k with
    | zero => exact absurd hk (by omega)
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; decide
      · have ih' := ih (by omega)
        rw [Nat.pow_succ, Nat.pow_succ]
        have hp4 : 1 ≤ (4 : Nat) ^ m := Nat.one_le_pow m 4 (by decide)
        omega
  · exact strassen_7_beats_naive_8 k hk

/-- Tight rational Strassen exponent certificate: `7^11 < 2^31` implies `omega <= 31/11 < 2.82`. -/
theorem strassen_exponent_lt_282 : (7 : Nat) ^ 11 < 2 ^ 31 := by
  decide


/-! ## 15. Smale's 9th Problem (`max c^T x`: General Linear Programming Weak Duality) -/

/-- Exact finite integer sum `sum_{i=0}^{n-1} f(i)` over `Fin n`. -/
def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFin (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Exact integer inner product `sum_{i=0}^{n-1} u(i) * v(i)`. -/
def dotInt {n : Nat} (u v : Fin n → Int) : Int :=
  sumFin (fun i => u i * v i)

/-- Sum of nonnegative terms is nonnegative. -/
theorem sumFin_nonneg : ∀ {n : Nat} (f : Fin n → Int), (∀ i, 0 ≤ f i) → 0 ≤ sumFin f
  | 0, _, _ => Int.le_refl 0
  | m + 1, f, hf => by
    unfold sumFin
    have h0 : 0 ≤ f ⟨0, Nat.zero_lt_succ m⟩ := hf _
    have hr := sumFin_nonneg (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun i => hf _)
    omega

/-- Pointwise dominance `f <= g` lifts to `sumFin f <= sumFin g`. -/
theorem sumFin_le_sumFin : ∀ {n : Nat} (f g : Fin n → Int), (∀ i, f i ≤ g i) → sumFin f ≤ sumFin g
  | 0, _, _, _ => Int.le_refl 0
  | m + 1, f, g, hfg => by
    unfold sumFin
    have h0 := hfg ⟨0, Nat.zero_lt_succ m⟩
    have hr := sumFin_le_sumFin
      (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => hfg _)
    omega

/-- Additivity of `sumFin`. -/
theorem sumFin_add : ∀ {n : Nat} (f g : Fin n → Int),
    sumFin (fun i => f i + g i) = sumFin f + sumFin g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    unfold sumFin
    dsimp only
    rw [sumFin_add (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
    omega

/-- Left scalar linearity of `sumFin`. -/
theorem sumFin_mul_left : ∀ {n : Nat} (a : Int) (f : Fin n → Int),
    sumFin (fun i => a * f i) = a * sumFin f
  | 0, a, _ => (Int.mul_zero a).symm
  | _ + 1, a, f => by
    unfold sumFin
    rw [sumFin_mul_left a (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), Int.mul_add]

/-- Right scalar linearity of `sumFin`. -/
theorem sumFin_mul_right : ∀ {n : Nat} (f : Fin n → Int) (b : Int),
    sumFin (fun i => f i * b) = sumFin f * b
  | 0, _, b => (Int.zero_mul b).symm
  | _ + 1, f, b => by
    unfold sumFin
    rw [sumFin_mul_right (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) b, Int.add_mul]

private theorem sumFin_zero : ∀ {n : Nat}, sumFin (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | _ + 1 => by
    unfold sumFin
    dsimp only
    rw [sumFin_zero]
    omega

/-- Fubini sum interchange over `Fin m × Fin n` (`sum_i sum_j F i j = sum_j sum_i F i j`). -/
theorem sumFin_swap : ∀ {m n : Nat} (F : Fin m → Fin n → Int),
    sumFin (fun i => sumFin (fun j => F i j)) = sumFin (fun j => sumFin (fun i => F i j))
  | 0, _, _ => by
    change 0 = sumFin (fun _ => 0)
    exact sumFin_zero.symm
  | _, 0, _ => by
    change sumFin (fun _ => 0) = 0
    exact sumFin_zero
  | _ + 1, _ + 1, F => by
    change (F ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ +
        sumFin (fun j => F ⟨0, Nat.zero_lt_succ _⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) +
        sumFin (fun i =>
          F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.zero_lt_succ _⟩ +
          sumFin (fun j => F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) =
      (F ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ +
        sumFin (fun i => F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.zero_lt_succ _⟩)) +
        sumFin (fun j =>
          F ⟨0, Nat.zero_lt_succ _⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ +
          sumFin (fun i => F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))
    rw [sumFin_add, sumFin_add]
    rw [sumFin_swap (fun i j =>
      F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)]
    omega

/-- General `m × n` Integer Linear Programming Weak Duality (`max c^T x <= min b^T y`). -/
theorem lp_weak_duality {m n : Nat}
    (A : Fin m → Fin n → Int) (b : Fin m → Int) (c : Fin n → Int)
    (x : Fin n → Int) (y : Fin m → Int)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ i, 0 ≤ y i)
    (hPrimal : ∀ i, dotInt (A i) x ≤ b i)
    (hDual : ∀ j, c j ≤ dotInt (fun i => A i j) y) :
    dotInt c x ≤ dotInt b y := by
  have h1 : dotInt c x ≤ sumFin (fun j => dotInt (fun i => A i j) y * x j) := by
    apply sumFin_le_sumFin
    intro j
    exact Int.mul_le_mul_of_nonneg_right (hDual j) (hx j)
  have hmid1 : sumFin (fun j => dotInt (fun i => A i j) y * x j) =
      sumFin (fun j => sumFin (fun i => y i * (A i j * x j))) := by
    congr 1
    funext j
    unfold dotInt
    rw [← sumFin_mul_right]
    congr 1
    funext i
    dsimp only
    rw [Int.mul_assoc]
    exact Int.mul_left_comm (A i j) (y i) (x j)
  have hswap : sumFin (fun j => sumFin (fun i => y i * (A i j * x j))) =
      sumFin (fun i => sumFin (fun j => y i * (A i j * x j))) :=
    (sumFin_swap (fun i j => y i * (A i j * x j))).symm
  have hmid2 : sumFin (fun i => sumFin (fun j => y i * (A i j * x j))) =
      sumFin (fun i => y i * dotInt (A i) x) := by
    congr 1
    funext i
    exact sumFin_mul_left (y i) (fun j => A i j * x j)
  have h2 : sumFin (fun i => y i * dotInt (A i) x) ≤ dotInt b y := by
    have hb : dotInt b y = sumFin (fun i => y i * b i) := by
      unfold dotInt
      congr 1
      funext i
      exact Int.mul_comm (b i) (y i)
    rw [hb]
    apply sumFin_le_sumFin
    intro i
    exact Int.mul_le_mul_of_nonneg_left (hPrimal i) (hy i)
  omega

/-- Zero duality gap (`c^T x* = b^T y*`) certifies global optimality of `x*` over all feasible `x`. -/
theorem lp_complementary_slackness_optimal {m n : Nat}
    (A : Fin m → Fin n → Int) (b : Fin m → Int) (c : Fin n → Int)
    (xStar : Fin n → Int) (yStar : Fin m → Int)
    (hy : ∀ i, 0 ≤ yStar i)
    (hDual : ∀ j, c j ≤ dotInt (fun i => A i j) yStar)
    (hGap : dotInt c xStar = dotInt b yStar) :
    ∀ x : Fin n → Int, (∀ j, 0 ≤ x j) → (∀ i, dotInt (A i) x ≤ b i) → dotInt c x ≤ dotInt c xStar := by
  intro x hx hPrimal
  have hw := lp_weak_duality A b c x yStar hx hy hPrimal hDual
  omega

/-- Weakly vs strongly polynomial gap: any `B(n)` is beaten by bit-length scaling `n * L` for large `L`. -/
theorem weakly_vs_strongly_poly_gap (n B : Nat) (hn : 1 ≤ n) :
    ∃ L : Nat, B < n * L := by
  refine ⟨B + 1, ?_⟩
  have h1 : B + 1 ≤ n * (B + 1) := Nat.le_mul_of_pos_left (B + 1) hn
  omega


/-! ## 16. Unique Games Conjecture (`x_i - x_j ≡ c (mod q)`) -/

/-- Path propagation of Unique Games modular difference constraints. -/
theorem ug_path_propagation (q x0 x1 x2 c01 c12 : Int)
    (h1 : (x1 - x0) % q = c01 % q)
    (h2 : (x2 - x1) % q = c12 % q) :
    (x2 - x0) % q = (c01 + c12) % q := by
  have heq : x2 - x0 = (x2 - x1) + (x1 - x0) := by omega
  rw [heq, Int.add_emod, h2, h1, ← Int.add_emod, Int.add_comm c12 c01]

/-- Unique Games 3-cycle frustration No-Go: inconsistent cycle sum forbids satisfying all 3 edges! -/
theorem ug_3cycle_frustration (q x0 x1 x2 c01 c12 c20 : Int)
    (hFrust : (c01 + c12 + c20) % q ≠ 0)
    (h1 : (x1 - x0) % q = c01 % q)
    (h2 : (x2 - x1) % q = c12 % q)
    (h3 : (x0 - x2) % q = c20 % q) : False := by
  have hsum0 : (x1 - x0) + (x2 - x1) + (x0 - x2) = 0 := by omega
  have hmod : ((x1 - x0) + (x2 - x1) + (x0 - x2)) % q = (c01 + c12 + c20) % q := by
    rw [Int.add_emod ((x1 - x0) + (x2 - x1)), Int.add_emod (x1 - x0), h1, h2, h3]
    rw [← Int.add_emod c01 c12 q, ← Int.add_emod (c01 + c12) c20 q]
  rw [hsum0, Int.zero_emod] at hmod
  exact hFrust hmod.symm

/-- Frustrated Unique Games 3-cycle always satisfies 2 of 3 constraints (`2/3 < 1` soundness gap). -/
theorem ug_3cycle_max_two_of_three (q c01 c12 : Int) :
    let x0 : Int := 0
    let x1 : Int := c01
    let x2 : Int := c01 + c12
    (x1 - x0) % q = c01 % q ∧ (x2 - x1) % q = c12 % q := by
  dsimp only
  have ha : c01 - 0 = c01 := by omega
  have hb : c01 + c12 - c01 = c12 := by omega
  rw [ha, hb]
  exact ⟨rfl, rfl⟩


/-! ## 22. perm != det (`VP != VNP` Algebraic Complexity Contrast) -/

/-- Characteristic-0 separation vs characteristic-2 collapse on `J_3`: `perm = 6 != 0 = det`, yet `6 ≡ 0 (mod 2)`. -/
theorem perm_det_char0_vs_char2_split :
    perm3 allOnes3 = 6 ∧ det3 allOnes3 = 0 ∧
      perm3 allOnes3 ≠ det3 allOnes3 ∧
      perm3 allOnes3 % 2 = det3 allOnes3 % 2 := by
  decide

/-- Abstract projection completeness: if Permanent has poly-size algebraic circuits (`inVP Perm`), every VNP target reduces into VP. -/
theorem valiant_vnp_collapse_if_perm_in_vp {PolyFam : Type}
    (inVP : PolyFam → Prop) (perm : PolyFam)
    (projTo : PolyFam → PolyFam → Prop)
    (hVPClosed : ∀ f g, projTo f g → inVP g → inVP f)
    (hPermVP : inVP perm)
    (f : PolyFam) (hRed : projTo f perm) :
    inVP f :=
  hVPClosed f perm hRed hPermVP

end Math.ComplexityFrontiers
