/-
  Math.AdditiveSpectrum — Layer 4e: Pillar 14 (Additive Combinatorics, Walsh-Fourier & Quantum-Group Bridge)
  ==========================================================================================================
  Pure-`Init` Lean 4.36.0 (`0 sorry`, `0 axiom`, zero Mathlib, zero `native_decide`).
  Imports `Math.MillenniumAndPrimes` (giving access to `Math.Knot3D`, `Math.LieAlgebra`,
  `Math.Combinatorics`, and `Math.Algebra`).

  Three cross-domain pillars:
    A. Walsh-Hadamard & Parseval (`Combinatorics x Algebra`):
       - Exact recursive Walsh-Hadamard transform over `Fin (2^n) -> Int`
       - Exact butterfly energy conservation `(x+y)^2 + (x-y)^2 = 2*(x^2 + y^2)`
       - General `n`-bit Walsh-Parseval Identity by induction on `n`
       - Covering-radius minimax lower bound & Bent flatness saturation
       - Concrete `n = 4` `Bent-1 (0x0356)` vs `PARITY_4 (0x6996)` spectral separation
    B. Additive Combinatorics (`Combinatorics x MillenniumAndPrimes`):
       - Finite integer sumset lower bound `|A + B| >= |A| + |B| - 1` for strictly increasing lists
       - General `n`-dim integer Cauchy-Schwarz Inequality reusing `Math.Algebra.sumFin`
       - Exact additive energy `E(A)` and `(|A|^2)^2 <= |A + A| * E(A)`
       - Concrete prime sumset / Goldbach additive energy witness
    C. `Knot3D x LieAlgebra` Quantum-Group Bridge:
       - `su(2)` Casimir `C_2(j) = j * (j + 2)` strict monotonicity & level spacing `2*j + 3`
       - Symmetric `q`-integer Laurent coefficient palindromicity, `q = 1` specialization `[n]_1 = n`,
         and Clebsch-Gordan `(q + q^{-1}) * [n]_q = [n+1]_q + [n-1]_q` recursion
       - Concrete trefoil chiral asymmetry & Jones/Seifert/Lie `A_1` bridge
-/
import Math.LieAlgebra
import Math.Knot3D
import Math.MillenniumAndPrimes

namespace Math.AdditiveSpectrum

open Math.Algebra
open Math.Knot3D
open Math.LieAlgebra
open Math.MillenniumAndPrimes

/-! ## Section 0: Shared `sumFin` Helpers -/

private theorem two_pow_pos : ∀ n : Nat, 0 < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    rw [Nat.pow_succ]
    have h := two_pow_pos n
    omega

private theorem sumFin_congr : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i, f i = g i) → sumFin f = sumFin g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, hfg => by
    unfold sumFin
    have h0 : f ⟨0, Nat.zero_lt_succ _⟩ = g ⟨0, Nat.zero_lt_succ _⟩ := hfg _
    have hr := sumFin_congr (fun i => hfg ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    omega

private theorem sumFin_const : ∀ (n : Nat) (c : Int),
    sumFin (fun _ : Fin n => c) = (n : Int) * c
  | 0, c => by
    change (0 : Int) = (0 : Int) * c
    rw [Int.zero_mul]
  | m + 1, c => by
    change c + sumFin (fun _ : Fin m => c) = ((m + 1 : Nat) : Int) * c
    rw [sumFin_const m c]
    have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hsucc, Int.add_mul, Int.one_mul]
    omega

private theorem sumFin_sub : ∀ {n : Nat} (f g : Fin n → Int),
    sumFin (fun i => f i - g i) = sumFin f - sumFin g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    unfold sumFin
    dsimp only
    rw [sumFin_sub (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
    omega

private theorem sumFin_cast_eq {a b : Nat} (h : a = b) (f : Fin a → Int) (g : Fin b → Int)
    (hfg : ∀ (i : Fin a) (hi : i.val < b), f i = g ⟨i.val, hi⟩) :
    sumFin f = sumFin g := by
  subst h
  apply sumFin_congr
  intro i
  exact hfg i i.isLt

private theorem sumFin_split_add : ∀ (m k : Nat) (g : Fin (m + k) → Int),
    sumFin g =
      sumFin (fun i : Fin m => g ⟨i.val, by omega⟩) +
      sumFin (fun j : Fin k => g ⟨j.val + m, by omega⟩)
  | 0, k, g => by
    have hzero : sumFin (fun i : Fin 0 => g ⟨i.val, by omega⟩) = 0 := rfl
    rw [hzero, Int.zero_add]
    exact sumFin_cast_eq (Nat.zero_add k) g (fun j => g ⟨j.val + 0, by omega⟩)
      (fun i _ => rfl)
  | m + 1, k, g => by
    have hassoc : m + 1 + k = (m + k) + 1 := Nat.succ_add m k
    let g' : Fin ((m + k) + 1) → Int := fun i => g ⟨i.val, by omega⟩
    have hg : sumFin g = sumFin g' :=
      sumFin_cast_eq hassoc g g' (fun _ _ => rfl)
    have htail := sumFin_split_add m k
      (fun i : Fin (m + k) => g' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have hL : sumFin (fun i : Fin (m + 1) => g ⟨i.val, by omega⟩) =
        g ⟨0, by omega⟩ + sumFin (fun i : Fin m => g ⟨i.val + 1, by omega⟩) := rfl
    have h1 : sumFin (fun i : Fin m => g' ⟨(⟨i.val, by omega⟩ : Fin (m + k)).val + 1, Nat.succ_lt_succ (by omega)⟩) =
        sumFin (fun i : Fin m => g ⟨i.val + 1, by omega⟩) := by
      apply sumFin_congr
      intro i
      rfl
    have h2 : sumFin (fun j : Fin k => g' ⟨(⟨j.val + m, by omega⟩ : Fin (m + k)).val + 1, Nat.succ_lt_succ (by omega)⟩) =
        sumFin (fun j : Fin k => g ⟨j.val + (m + 1), by omega⟩) := by
      apply sumFin_congr
      intro j
      rfl
    have h0 : g' ⟨0, Nat.zero_lt_succ (m + k)⟩ = g ⟨0, by omega⟩ := rfl
    have hstep : sumFin g' =
        g' ⟨0, Nat.zero_lt_succ (m + k)⟩ +
          sumFin (fun i : Fin (m + k) => g' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := rfl
    rw [hg, hstep, h0, htail, h1, h2, hL]
    omega

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := Int.neg_nonneg_of_nonpos h
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul, Int.mul_neg, Int.neg_neg] using hm


/-! ## Bridge A: Walsh-Hadamard Transform & Parseval Identity (`Combinatorics x Algebra`) -/

/-- Lower-half restriction `x ↦ f(0, x)` of a function on `{0, 1}^{n+1}`. -/
def half0 {n : Nat} (f : Fin (2 ^ (n + 1)) → Int) : Fin (2 ^ n) → Int :=
  fun i => f ⟨i.val, by rw [Nat.pow_succ]; omega⟩

/-- Upper-half restriction `x ↦ f(1, x)` of a function on `{0, 1}^{n+1}`. -/
def half1 {n : Nat} (f : Fin (2 ^ (n + 1)) → Int) : Fin (2 ^ n) → Int :=
  fun i => f ⟨i.val + 2 ^ n, by rw [Nat.pow_succ]; omega⟩

/-- Splitting `sumFin` over `Fin (2^(n+1))` into its lower and upper halves of size `2^n`. -/
private theorem sumFin_pow2_split (n : Nat) (g : Fin (2 ^ (n + 1)) → Int) :
    sumFin g = sumFin (half0 g) + sumFin (half1 g) := by
  have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
    rw [Nat.pow_succ]
    omega
  let g' : Fin (2 ^ n + 2 ^ n) → Int := fun i => g ⟨i.val, by omega⟩
  have h1 : sumFin g = sumFin g' := sumFin_cast_eq hpow g g' (fun _ _ => rfl)
  rw [h1, sumFin_split_add (2 ^ n) (2 ^ n) g']
  rfl

/-- Exact recursive integer Walsh-Hadamard transform `W_f(a) = ∑_x f(x) (-1)^{⟨a, x⟩}`. -/
def walshCoeff : (n : Nat) → (Fin (2 ^ n) → Int) → Fin (2 ^ n) → Int
  | 0, f, _ => f ⟨0, by decide⟩
  | n + 1, f, a =>
    if h : a.val < 2 ^ n then
      walshCoeff n (half0 f) ⟨a.val, h⟩ + walshCoeff n (half1 f) ⟨a.val, h⟩
    else
      have hhi : a.val - 2 ^ n < 2 ^ n := by
        have ha : a.val < 2 ^ (n + 1) := a.isLt
        have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
        omega
      walshCoeff n (half0 f) ⟨a.val - 2 ^ n, hhi⟩ - walshCoeff n (half1 f) ⟨a.val - 2 ^ n, hhi⟩

/-- Sign-valued Boolean function `x ↦ (-1)^{bit(x)}` from a `2^n`-bit truth table. -/
def signBoolFun (n : Nat) (tt : Nat) : Fin (2 ^ n) → Int :=
  fun x => if (tt / 2 ^ x.val) % 2 = 1 then -1 else 1

/-- 1. Exact Walsh-Hadamard butterfly energy conservation: `(x + y)^2 + (x - y)^2 = 2 * (x^2 + y^2)`. -/
theorem walsh_butterfly_energy (x y : Int) :
    (x + y) * (x + y) + (x - y) * (x - y) = 2 * (x * x + y * y) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have hxy : y * x = x * y := Int.mul_comm y x
  omega

private theorem walshCoeff_succ_lt {n : Nat} (f : Fin (2 ^ (n + 1)) → Int) (a : Fin (2 ^ n)) :
    walshCoeff (n + 1) f ⟨a.val, by rw [Nat.pow_succ]; omega⟩ =
      walshCoeff n (half0 f) a + walshCoeff n (half1 f) a := by
  dsimp only [walshCoeff]
  split
  · rfl
  · exact absurd a.isLt (by assumption)

private theorem walshCoeff_succ_ge {n : Nat} (f : Fin (2 ^ (n + 1)) → Int) (a : Fin (2 ^ n)) :
    walshCoeff (n + 1) f ⟨a.val + 2 ^ n, by rw [Nat.pow_succ]; omega⟩ =
      walshCoeff n (half0 f) a - walshCoeff n (half1 f) a := by
  dsimp only [walshCoeff]
  split
  · rename_i hlt
    have hlt' : a.val + 2 ^ n < 2 ^ n := hlt
    omega
  · have hsub : (⟨(⟨a.val + 2 ^ n, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (n + 1))).val - 2 ^ n, by
        have ha : a.val + 2 ^ n < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
        have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
        omega⟩ : Fin (2 ^ n)) = a := by
      apply Fin.ext
      dsimp only
      omega
    rw [hsub]

/-- 2. The DC Walsh coefficient `W_f(0)` equals the exact sum `∑_x f(x)` for every dimension `n`. -/
theorem walshCoeff_zero_eq_sum : ∀ (n : Nat) (f : Fin (2 ^ n) → Int),
    walshCoeff n f ⟨0, two_pow_pos n⟩ = sumFin f
  | 0, f => by
    change f ⟨0, by decide⟩ = f ⟨0, by decide⟩ + 0
    exact (Int.add_zero _).symm
  | n + 1, f => by
    have h0eq : (⟨0, two_pow_pos (n + 1)⟩ : Fin (2 ^ (n + 1))) =
        ⟨(⟨0, two_pow_pos n⟩ : Fin (2 ^ n)).val, by rw [Nat.pow_succ]; omega⟩ := rfl
    rw [h0eq, walshCoeff_succ_lt f ⟨0, two_pow_pos n⟩]
    rw [walshCoeff_zero_eq_sum n (half0 f), walshCoeff_zero_eq_sum n (half1 f)]
    exact (sumFin_pow2_split n f).symm

/-- 3. General `n`-bit Walsh-Parseval Identity: `∑_a W_f(a)^2 = 2^n ∑_x f(x)^2` for arbitrary `n`. -/
theorem walsh_parseval_identity : ∀ (n : Nat) (f : Fin (2 ^ n) → Int),
    sumFin (fun a => walshCoeff n f a * walshCoeff n f a) =
      ((2 ^ n : Nat) : Int) * sumFin (fun x => f x * f x)
  | 0, f => by
    change f ⟨0, by decide⟩ * f ⟨0, by decide⟩ + 0 =
      (1 : Int) * (f ⟨0, by decide⟩ * f ⟨0, by decide⟩ + 0)
    rw [Int.add_zero, Int.one_mul]
  | n + 1, f => by
    rw [sumFin_pow2_split n (fun a => walshCoeff (n + 1) f a * walshCoeff (n + 1) f a)]
    have h0 : sumFin (half0 (fun a => walshCoeff (n + 1) f a * walshCoeff (n + 1) f a)) =
        sumFin (fun a : Fin (2 ^ n) =>
          (walshCoeff n (half0 f) a + walshCoeff n (half1 f) a) *
          (walshCoeff n (half0 f) a + walshCoeff n (half1 f) a)) := by
      apply sumFin_congr
      intro a
      change walshCoeff (n + 1) f ⟨a.val, _⟩ * walshCoeff (n + 1) f ⟨a.val, _⟩ = _
      rw [walshCoeff_succ_lt f a]
    have h1 : sumFin (half1 (fun a => walshCoeff (n + 1) f a * walshCoeff (n + 1) f a)) =
        sumFin (fun a : Fin (2 ^ n) =>
          (walshCoeff n (half0 f) a - walshCoeff n (half1 f) a) *
          (walshCoeff n (half0 f) a - walshCoeff n (half1 f) a)) := by
      apply sumFin_congr
      intro a
      change walshCoeff (n + 1) f ⟨a.val + 2 ^ n, _⟩ * walshCoeff (n + 1) f ⟨a.val + 2 ^ n, _⟩ = _
      rw [walshCoeff_succ_ge f a]
    rw [h0, h1, ← sumFin_add]
    have hbut : sumFin (fun a : Fin (2 ^ n) =>
        (walshCoeff n (half0 f) a + walshCoeff n (half1 f) a) *
        (walshCoeff n (half0 f) a + walshCoeff n (half1 f) a) +
        (walshCoeff n (half0 f) a - walshCoeff n (half1 f) a) *
        (walshCoeff n (half0 f) a - walshCoeff n (half1 f) a)) =
      2 * (sumFin (fun a => walshCoeff n (half0 f) a * walshCoeff n (half0 f) a) +
           sumFin (fun a => walshCoeff n (half1 f) a * walshCoeff n (half1 f) a)) := by
      rw [← sumFin_add, ← sumFin_mul_left]
      apply sumFin_congr
      intro a
      exact walsh_butterfly_energy (walshCoeff n (half0 f) a) (walshCoeff n (half1 f) a)
    rw [hbut]
    rw [walsh_parseval_identity n (half0 f), walsh_parseval_identity n (half1 f)]
    have hsplitF := sumFin_pow2_split n (fun x => f x * f x)
    have hpow : ((2 ^ (n + 1) : Nat) : Int) = 2 * ((2 ^ n : Nat) : Int) := by
      have hnat : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      rw [hnat]
      omega
    rw [hpow, hsplitF]
    have hl0 : sumFin (half0 (fun x => f x * f x)) = sumFin (fun x => half0 f x * half0 f x) := rfl
    have hl1 : sumFin (half1 (fun x => f x * f x)) = sumFin (fun x => half1 f x * half1 f x) := rfl
    rw [hl0, hl1]
    rw [← Int.mul_add ((2 ^ n : Nat) : Int), ← Int.mul_assoc 2 ((2 ^ n : Nat) : Int)]

private theorem sign_sq_eq_one {x : Int} (hx : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases hx with rfl | rfl <;> decide

/-- 4. Total Walsh-Hadamard spectral energy of any sign-valued Boolean function is `2^(2n)`. -/
theorem walsh_boolean_total_energy (n : Nat) (f : Fin (2 ^ n) → Int)
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    sumFin (fun a => walshCoeff n f a * walshCoeff n f a) =
      ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
  rw [walsh_parseval_identity n f]
  have hsq : sumFin (fun x => f x * f x) = ((2 ^ n : Nat) : Int) := by
    have h1 : sumFin (fun x => f x * f x) = sumFin (fun _ : Fin (2 ^ n) => (1 : Int)) := by
      apply sumFin_congr
      intro x
      exact sign_sq_eq_one (hf x)
    rw [h1, sumFin_const, Int.mul_one]
  rw [hsq]

private theorem int_sq_eq_natAbs_sq (x : Int) : x * x = ((x.natAbs * x.natAbs : Nat) : Int) := by
  cases x <;> rfl

/-- 5. Spectral minimax / covering-radius bound: no `2k`-bit Boolean function has all `|W(a)| < 2^k`. -/
theorem walsh_covering_radius_lower_bound (k M : Nat) (f : Fin (2 ^ (2 * k)) → Int)
    (hf : ∀ x, f x = 1 ∨ f x = -1)
    (hbound : ∀ a, (walshCoeff (2 * k) f a).natAbs ≤ M) :
    2 ^ k ≤ M := by
  have htot := walsh_boolean_total_energy (2 * k) f hf
  have hle : sumFin (fun a => walshCoeff (2 * k) f a * walshCoeff (2 * k) f a) ≤
      sumFin (fun _ : Fin (2 ^ (2 * k)) => ((M * M : Nat) : Int)) := by
    apply sumFin_le_sumFin
    intro a
    rw [int_sq_eq_natAbs_sq]
    have hmul : (walshCoeff (2 * k) f a).natAbs * (walshCoeff (2 * k) f a).natAbs ≤ M * M :=
      Nat.mul_le_mul (hbound a) (hbound a)
    exact Int.ofNat_le.mpr hmul
  rw [htot, sumFin_const] at hle
  have hpow : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by
    rw [Nat.two_mul, Nat.pow_add]
  have hpos : 0 < ((2 ^ (2 * k) : Nat) : Int) :=
    Int.ofNat_lt.mpr (two_pow_pos (2 * k))
  have hsq_le : ((2 ^ (2 * k) : Nat) : Int) ≤ ((M * M : Nat) : Int) :=
    Int.le_of_mul_le_mul_left hle hpos
  have hnat : 2 ^ k * 2 ^ k ≤ M * M := by
    have h1 := Int.ofNat_le.mp hsq_le
    rw [← hpow]
    exact h1
  by_cases hle2 : 2 ^ k ≤ M
  · exact hle2
  · have hm : M + 1 ≤ 2 ^ k := by omega
    have hsq_strict : (M + 1) * (M + 1) ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul hm hm
    have hexp : (M + 1) * (M + 1) = M * M + 2 * M + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    omega

/-- 6. Bent flatness saturates Parseval: `|W(a)| = 2^k` implies uniform spectrum `W(a)^2 = 2^(2k)`. -/
theorem bent_flat_saturates_parseval (k : Nat) (f : Fin (2 ^ (2 * k)) → Int)
    (hf : ∀ x, f x = 1 ∨ f x = -1)
    (hbent : ∀ a, (walshCoeff (2 * k) f a).natAbs = 2 ^ k) :
    (∀ a, walshCoeff (2 * k) f a * walshCoeff (2 * k) f a = ((2 ^ (2 * k) : Nat) : Int)) ∧
      sumFin (fun a => walshCoeff (2 * k) f a * walshCoeff (2 * k) f a) =
        ((2 ^ (2 * k) : Nat) : Int) * sumFin (fun x => f x * f x) := by
  have hpow : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by
    rw [Nat.two_mul, Nat.pow_add]
  have hunif : ∀ a, walshCoeff (2 * k) f a * walshCoeff (2 * k) f a =
      ((2 ^ (2 * k) : Nat) : Int) := by
    intro a
    rw [int_sq_eq_natAbs_sq, hbent a, ← hpow]
  have htot := walsh_boolean_total_energy (2 * k) f hf
  have hparse := walsh_parseval_identity (2 * k) f
  have hsum_eq : sumFin (fun x => f x * f x) = ((2 ^ (2 * k) : Nat) : Int) := by
    have hpos : ((2 ^ (2 * k) : Nat) : Int) ≠ 0 := by
      have hp : 0 < 2 ^ (2 * k) := two_pow_pos (2 * k)
      omega
    exact Int.eq_of_mul_eq_mul_left hpos (hparse.symm.trans htot)
  exact ⟨hunif, by rw [htot, hsum_eq]⟩

/-- 7. Concrete `n = 4` Bent-1 (`0x0356`) flatness: `|W(a)| = 4` for all 16 masks and `∑ W^2 = 256`. -/
theorem bent1_0x0356_walsh_flat :
    (∀ a : Fin 16, (walshCoeff 4 (signBoolFun 4 0x0356) a).natAbs = 4) ∧
      sumFin (fun a => walshCoeff 4 (signBoolFun 4 0x0356) a *
        walshCoeff 4 (signBoolFun 4 0x0356) a) = 256 := by
  decide

/-- 8. Spectral separation (`Bent-1 0x0356` vs `PARITY_4 0x6996`): equal Parseval energy `256`,
       yet `PARITY_4` concentrates all energy at `0xF` (`|W(15)| = 16`, all others `0`) vs flat `4`. -/
theorem bent1_vs_parity4_spectral_separation :
    (walshCoeff 4 (signBoolFun 4 0x6996) ⟨15, by decide⟩).natAbs = 16 ∧
      (∀ a : Fin 16, a.val ≠ 15 → walshCoeff 4 (signBoolFun 4 0x6996) a = 0) ∧
      sumFin (fun a => walshCoeff 4 (signBoolFun 4 0x6996) a *
        walshCoeff 4 (signBoolFun 4 0x6996) a) = 256 ∧
      (∀ a : Fin 16, (walshCoeff 4 (signBoolFun 4 0x0356) a).natAbs = 4) ∧
      (4 : Nat) ≠ 16 := by
  decide


/-! ## Bridge B: Additive Combinatorics, Cauchy-Schwarz & Additive Energy (`Combinatorics x MillenniumAndPrimes`) -/

/-- Strictly increasing integer list predicate (executable `Bool` for kernel `decide`). -/
def isStrictlyInc : List Int → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && isStrictlyInc (y :: rest)

/-- Raw Cartesian sum list `A + B`. -/
def rawSumset : List Int → List Int → List Int
  | [], _ => []
  | a :: as, B => B.map (fun b => a + b) ++ rawSumset as B

/-- Deduplicate an integer list while preserving membership. -/
def dedupInts : List Int → List Int
  | [] => []
  | x :: xs => if x ∈ xs then dedupInts xs else x :: dedupInts xs

/-- Exact finite deduplicated integer sumset `A + B`. -/
def sumset (A B : List Int) : List Int :=
  dedupInts (rawSumset A B)

private theorem mem_dedupInts_iff (x : Int) : ∀ L : List Int, x ∈ dedupInts L ↔ x ∈ L
  | [] => Iff.rfl
  | y :: ys => by
    unfold dedupInts
    split
    · rename_i hy
      rw [mem_dedupInts_iff x ys]
      constructor
      · intro hx; exact List.mem_cons_of_mem y hx
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hy
        · exact hmem
    · constructor
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem y ((mem_dedupInts_iff x ys).mp hmem)
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem y ((mem_dedupInts_iff x ys).mpr hmem)

private theorem mem_rawSumset_iff (s : Int) : ∀ (A B : List Int),
    s ∈ rawSumset A B ↔ ∃ a ∈ A, ∃ b ∈ B, s = a + b
  | [], _ => by
    simp only [rawSumset, List.not_mem_nil, false_and, exists_false]
  | a :: as, B => by
    unfold rawSumset
    rw [List.mem_append, List.mem_map, mem_rawSumset_iff s as B]
    constructor
    · rintro (⟨b, hb, rfl⟩ | ⟨a', ha', b, hb, rfl⟩)
      · exact ⟨a, List.mem_cons_self, b, hb, rfl⟩
      · exact ⟨a', List.mem_cons_of_mem a ha', b, hb, rfl⟩
    · rintro ⟨a', ha', b, hb, rfl⟩
      rcases List.mem_cons.mp ha' with rfl | htail
      · left; exact ⟨b, hb, rfl⟩
      · right; exact ⟨a', htail, b, hb, rfl⟩

/-- 9. Exact membership specification of the finite sumset `A + B`. -/
theorem sumset_mem_iff (s : Int) (A B : List Int) :
    s ∈ sumset A B ↔ ∃ a ∈ A, ∃ b ∈ B, s = a + b :=
  (mem_dedupInts_iff s (rawSumset A B)).trans (mem_rawSumset_iff s A B)

private theorem strictlyInc_tail {x : Int} {xs : List Int} (h : isStrictlyInc (x :: xs) = true) :
    isStrictlyInc xs = true := by
  cases xs with
  | nil => rfl
  | cons y rest =>
    simp only [isStrictlyInc, Bool.and_eq_true] at h
    exact h.2

private theorem strictlyInc_head_lt_mem :
    ∀ (x : Int) (xs : List Int), isStrictlyInc (x :: xs) = true → ∀ y ∈ xs, x < y
  | _, [], _, _, hy => by cases hy
  | x, z :: zs, hinc, y, hy => by
    simp only [isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at hinc
    rcases hinc with ⟨hxz, hzs⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hxz
    · have hzy := strictlyInc_head_lt_mem z zs hzs y hy'
      omega

private def eraseFirst (x : Int) : List Int → List Int
  | [] => []
  | y :: ys => if y = x then ys else y :: eraseFirst x ys

private theorem eraseFirst_length_of_mem (x : Int) :
    ∀ L : List Int, x ∈ L → (eraseFirst x L).length + 1 = L.length
  | [], hx => by cases hx
  | y :: ys, hx => by
    unfold eraseFirst
    split
    · simp only [List.length_cons]
    · rename_i hyx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact absurd rfl hyx
      · have ih := eraseFirst_length_of_mem x ys hmem
        simp only [List.length_cons]
        omega

private theorem mem_eraseFirst_of_ne (x y : Int) :
    ∀ L : List Int, y ≠ x → y ∈ L → y ∈ eraseFirst x L
  | [], _, hy => by cases hy
  | z :: zs, hne, hy => by
    unfold eraseFirst
    split
    · rename_i hzx
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact absurd hzx hne
      · exact hmem
    · rcases List.mem_cons.mp hy with rfl | hmem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem z (mem_eraseFirst_of_ne x y zs hne hmem)

private theorem strictlyInc_length_le_of_subset :
    ∀ (L1 L2 : List Int), isStrictlyInc L1 = true → (∀ x ∈ L1, x ∈ L2) → L1.length ≤ L2.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, L2, hinc, hsub => by
    have hxL2 : x ∈ L2 := hsub x List.mem_cons_self
    have hxs_inc : isStrictlyInc xs = true := strictlyInc_tail hinc
    have hxs_sub : ∀ y ∈ xs, y ∈ eraseFirst x L2 := by
      intro y hy
      have hlt : x < y := strictlyInc_head_lt_mem x xs hinc y hy
      exact mem_eraseFirst_of_ne x y L2 (by omega) (hsub y (List.mem_cons_of_mem x hy))
    have ih := strictlyInc_length_le_of_subset xs (eraseFirst x L2) hxs_inc hxs_sub
    have hlen := eraseFirst_length_of_mem x L2 hxL2
    simp only [List.length_cons]
    omega

private def listLast (d : Int) : List Int → Int
  | [] => d
  | [x] => x
  | _ :: rest => listLast d rest

private theorem listLast_mem (d : Int) : ∀ (L : List Int), L ≠ [] → listLast d L ∈ L
  | [], hne => absurd rfl hne
  | [_], _ => List.mem_cons_self
  | x :: y :: rest, _ =>
    List.mem_cons_of_mem x (listLast_mem d (y :: rest) (by simp))

private theorem strictlyInc_mem_le_listLast (d : Int) :
    ∀ (L : List Int), isStrictlyInc L = true → ∀ b ∈ L, b ≤ listLast d L
  | [], _, _, hb => by cases hb
  | [x], _, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hnil
    · exact Int.le_refl _
    · cases hnil
  | x :: y :: rest, hinc, b, hb => by
    have hyr := strictlyInc_tail hinc
    have hih := strictlyInc_mem_le_listLast d (y :: rest) hyr
    rcases List.mem_cons.mp hb with rfl | htail
    · simp only [isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at hinc
      have hxy : b < y := hinc.1
      have hyl := hih y List.mem_cons_self
      change b ≤ listLast d (y :: rest)
      omega
    · exact hih b htail

private theorem strictlyInc_map_add (c : Int) :
    ∀ L : List Int, isStrictlyInc L = true → isStrictlyInc (L.map (fun x => x + c)) = true
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: rest, hinc => by
    simp only [List.map_cons, isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at hinc ⊢
    exact ⟨by omega, strictlyInc_map_add c (y :: rest) hinc.2⟩

private theorem strictlyInc_map_add_left (c : Int) :
    ∀ L : List Int, isStrictlyInc L = true → isStrictlyInc (L.map (fun x => c + x)) = true
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: rest, hinc => by
    simp only [List.map_cons, isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at hinc ⊢
    exact ⟨by omega, strictlyInc_map_add_left c (y :: rest) hinc.2⟩

private theorem strictlyInc_append :
    ∀ (L1 L2 : List Int), isStrictlyInc L1 = true → isStrictlyInc L2 = true →
      (∀ x ∈ L1, ∀ y ∈ L2, x < y) → isStrictlyInc (L1 ++ L2) = true
  | [], L2, _, h2, _ => h2
  | [_], [], h1, _, _ => h1
  | [x], y :: ys, _, h2, hlt => by
    simp only [List.singleton_append, isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hlt x List.mem_cons_self y List.mem_cons_self, h2⟩
  | x :: z :: zs, L2, h1, h2, hlt => by
    simp only [List.cons_append, isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
    refine ⟨h1.1, strictlyInc_append (z :: zs) L2 h1.2 h2 ?_⟩
    intro u hu y hy
    exact hlt u (List.mem_cons_of_mem x hu) y hy

/-- 10. Finite integer sumset lower bound: `|A + B| >= |A| + |B| - 1` for nonempty strictly increasing lists. -/
theorem sumset_length_lower_bound (A B : List Int)
    (hA_ne : A ≠ []) (hB_ne : B ≠ [])
    (hA_inc : isStrictlyInc A = true) (hB_inc : isStrictlyInc B = true) :
    A.length + B.length - 1 ≤ (sumset A B).length := by
  cases A with
  | nil => exact absurd rfl hA_ne
  | cons a0 as =>
    let bMax := listLast 0 B
    let chain := B.map (fun b => a0 + b) ++ as.map (fun a => a + bMax)
    have hbMax_mem : bMax ∈ B := listLast_mem 0 B hB_ne
    have hchain_inc : isStrictlyInc chain = true := by
      apply strictlyInc_append
      · exact strictlyInc_map_add_left a0 B hB_inc
      · exact strictlyInc_map_add bMax as (strictlyInc_tail hA_inc)
      · intro x hx y hy
        rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
        rcases List.mem_map.mp hy with ⟨a, ha, rfl⟩
        have hle : b ≤ bMax := strictlyInc_mem_le_listLast 0 B hB_inc b hb
        have hlt : a0 < a := strictlyInc_head_lt_mem a0 as hA_inc a ha
        omega
    have hchain_sub : ∀ s ∈ chain, s ∈ sumset (a0 :: as) B := by
      intro s hs
      rw [sumset_mem_iff]
      rcases List.mem_append.mp hs with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨b, hb, rfl⟩
        exact ⟨a0, List.mem_cons_self, b, hb, rfl⟩
      · rcases List.mem_map.mp h2 with ⟨a, ha, rfl⟩
        exact ⟨a, List.mem_cons_of_mem a0 ha, bMax, hbMax_mem, rfl⟩
    have hlen_le := strictlyInc_length_le_of_subset chain (sumset (a0 :: as) B) hchain_inc hchain_sub
    have hlen_chain : chain.length = (a0 :: as).length + B.length - 1 := by
      simp only [chain, List.length_append, List.length_map, List.length_cons]
      omega
    omega

/-- 11. Arithmetic progressions saturate the sumset lower bound `|A + B| = |A| + |B| - 1`. -/
theorem ap_sumset_saturates_lower_bound :
    let A : List Int := [1, 3, 5, 7]
    let B : List Int := [2, 4, 6]
    isStrictlyInc A = true ∧ isStrictlyInc B = true ∧
      (sumset A B).length = A.length + B.length - 1 := by
  decide

/-- 12. General `n`-dimensional integer Cauchy-Schwarz Inequality: `(∑ r_i)^2 <= n * ∑ r_i^2`. -/
theorem cauchy_schwarz_sumFin : ∀ (n : Nat) (r : Fin n → Int),
    sumFin r * sumFin r ≤ (n : Int) * sumFin (fun i => r i * r i)
  | 0, _ => by
    change (0 : Int) * 0 ≤ (0 : Int) * 0
    decide
  | m + 1, r => by
    let a := r ⟨0, Nat.zero_lt_succ m⟩
    let r' : Fin m → Int := fun i => r ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have ih := cauchy_schwarz_sumFin m r'
    have hdiff_nn : 0 ≤ sumFin (fun i : Fin m => (a - r' i) * (a - r' i)) := by
      apply sumFin_nonneg
      intro i
      exact sq_nonneg (a - r' i)
    have hdiff_eq : sumFin (fun i : Fin m => (a - r' i) * (a - r' i)) =
        (m : Int) * (a * a) - 2 * a * sumFin r' + sumFin (fun i => r' i * r' i) := by
      have hexp : sumFin (fun i : Fin m => (a - r' i) * (a - r' i)) =
          sumFin (fun i : Fin m => (a * a - 2 * a * r' i) + r' i * r' i) := by
        apply sumFin_congr
        intro i
        simp only [Int.sub_mul, Int.mul_sub]
        have h1 : r' i * a = a * r' i := Int.mul_comm (r' i) a
        have h2 : 2 * a * r' i = a * r' i + a * r' i := by
          rw [Int.two_mul, Int.add_mul]
        omega
      rw [hexp, sumFin_add, sumFin_sub, sumFin_const, sumFin_mul_left (2 * a) r']
    have hgoal_lhs : sumFin r = a + sumFin r' := rfl
    have hgoal_rhs : sumFin (fun i => r i * r i) = a * a + sumFin (fun i => r' i * r' i) := rfl
    rw [hgoal_lhs, hgoal_rhs]
    have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hsucc]
    have hlhs : (a + sumFin r') * (a + sumFin r') =
        a * a + 2 * a * sumFin r' + sumFin r' * sumFin r' := by
      simp only [Int.add_mul, Int.mul_add]
      have h1 : sumFin r' * a = a * sumFin r' := Int.mul_comm (sumFin r') a
      have h2 : 2 * a * sumFin r' = a * sumFin r' + a * sumFin r' := by
        rw [Int.two_mul, Int.add_mul]
      omega
    have hrhs : ((m : Int) + 1) * (a * a + sumFin (fun i => r' i * r' i)) =
        (m : Int) * (a * a) + a * a + (m : Int) * sumFin (fun i => r' i * r' i) +
          sumFin (fun i => r' i * r' i) := by
      simp only [Int.add_mul, Int.mul_add, Int.one_mul]
      omega
    rw [hlhs, hrhs]
    omega

/-- Representation count `r_{A+A}(s) = #{(i, j) : A_i + A_j = s}` over `Fin m`. -/
def repCountFin {m : Nat} (A : Fin m → Int) (s : Int) : Int :=
  sumFin (fun i : Fin m => sumFin (fun j : Fin m => if A i + A j = s then (1 : Int) else 0))

/-- Exact additive energy `E(A) = #{(i1, j1, i2, j2) : A_{i1} + A_{j1} = A_{i2} + A_{j2}}`. -/
def additiveEnergyFin {m : Nat} (A : Fin m → Int) : Int :=
  sumFin (fun i1 : Fin m =>
    sumFin (fun j1 : Fin m =>
      sumFin (fun i2 : Fin m =>
        sumFin (fun j2 : Fin m => if A i1 + A j1 = A i2 + A j2 then (1 : Int) else 0))))

private theorem sumFin_delta_mul : ∀ {k : Nat} (P : Fin k → Prop) [DecidablePred P]
    (t0 : Fin k), P t0 → (∀ t, P t → t = t0) →
    ∀ (g : Fin k → Int), sumFin (fun t => (if P t then (1 : Int) else 0) * g t) = g t0
  | 0, _, _, t0, _, _, _ => Fin.elim0 t0
  | k + 1, P, _, t0, hP, hUniq, g => by
    unfold sumFin
    dsimp only
    cases ht0 : t0.val with
    | zero =>
      have h0eq : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = t0 := Fin.ext ht0.symm
      have hP0 : P ⟨0, Nat.zero_lt_succ k⟩ := h0eq ▸ hP
      have htail : sumFin (fun i : Fin k =>
          (if P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ then (1 : Int) else 0) *
            g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = 0 := by
        have hz : sumFin (fun i : Fin k =>
            (if P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ then (1 : Int) else 0) *
              g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
            sumFin (fun _ : Fin k => (0 : Int)) := by
          apply sumFin_congr
          intro i
          have hnot : ¬ P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
            intro hp
            have heq := hUniq _ hp
            have hval := congrArg Fin.val heq
            simp [ht0] at hval
          split
          · contradiction
          · rw [Int.zero_mul]
        rw [hz, sumFin_const, Int.mul_zero]
      split
      · rw [Int.one_mul, htail, Int.add_zero, h0eq]
      · contradiction
    | succ m =>
      have hm_lt : m < k := by
        have := t0.isLt
        omega
      let t0' : Fin k := ⟨m, hm_lt⟩
      have hnot0 : ¬ P ⟨0, Nat.zero_lt_succ k⟩ := by
        intro hp
        have heq := hUniq _ hp
        have hval := congrArg Fin.val heq
        simp [ht0] at hval
      have ht0_succ : (⟨t0'.val + 1, Nat.succ_lt_succ t0'.isLt⟩ : Fin (k + 1)) = t0 :=
        Fin.ext ht0.symm
      have hih := sumFin_delta_mul
        (fun i : Fin k => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        t0' (ht0_succ ▸ hP)
        (fun i hp => by
          have heq := hUniq _ hp
          exact Fin.ext (by have hv := congrArg Fin.val heq; simp [ht0] at hv; exact hv))
        (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      split
      · contradiction
      · rw [Int.zero_mul, Int.zero_add, hih, ht0_succ]

/-- 13. Representation counts partition all `|A|^2` pairs: `∑_{s ∈ S} r(s) = |A|^2`. -/
theorem repCount_sum_eq_sq {m k : Nat} (A : Fin m → Int) (S : Fin k → Int)
    (hCover : ∀ i j : Fin m, ∃ t : Fin k, A i + A j = S t)
    (hInj : ∀ t1 t2 : Fin k, S t1 = S t2 → t1 = t2) :
    sumFin (fun t : Fin k => repCountFin A (S t)) = (m : Int) * (m : Int) := by
  unfold repCountFin
  rw [sumFin_swap]
  have hinner : sumFin (fun i : Fin m =>
      sumFin (fun t : Fin k => sumFin (fun j : Fin m =>
        if A i + A j = S t then (1 : Int) else 0))) =
      sumFin (fun i : Fin m => sumFin (fun j : Fin m =>
        sumFin (fun t : Fin k => (if A i + A j = S t then (1 : Int) else 0) * 1))) := by
    apply sumFin_congr
    intro i
    rw [sumFin_swap]
    apply sumFin_congr
    intro j
    apply sumFin_congr
    intro t
    exact (Int.mul_one _).symm
  rw [hinner]
  have hones : sumFin (fun i : Fin m => sumFin (fun j : Fin m =>
      sumFin (fun t : Fin k => (if A i + A j = S t then (1 : Int) else 0) * 1))) =
      sumFin (fun _ : Fin m => sumFin (fun _ : Fin m => (1 : Int))) := by
    apply sumFin_congr
    intro i
    apply sumFin_congr
    intro j
    obtain ⟨t0, ht0⟩ := hCover i j
    exact sumFin_delta_mul (fun t => A i + A j = S t) t0 ht0
      (fun t ht => hInj t t0 (ht.symm.trans ht0)) (fun _ => 1)
  rw [hones]
  have hrow : sumFin (fun _ : Fin m => sumFin (fun _ : Fin m => (1 : Int))) =
      sumFin (fun _ : Fin m => (m : Int)) := by
    apply sumFin_congr
    intro _
    rw [sumFin_const, Int.mul_one]
  rw [hrow, sumFin_const]

/-- 14. Sum of squared representation counts equals additive energy: `∑_{s ∈ S} r(s)^2 = E(A)`. -/
theorem repCount_sq_sum_eq_additiveEnergy {m k : Nat} (A : Fin m → Int) (S : Fin k → Int)
    (hCover : ∀ i j : Fin m, ∃ t : Fin k, A i + A j = S t)
    (hInj : ∀ t1 t2 : Fin k, S t1 = S t2 → t1 = t2) :
    sumFin (fun t : Fin k => repCountFin A (S t) * repCountFin A (S t)) =
      additiveEnergyFin A := by
  have hexp : sumFin (fun t : Fin k => repCountFin A (S t) * repCountFin A (S t)) =
      sumFin (fun t : Fin k =>
        sumFin (fun i1 : Fin m => sumFin (fun j1 : Fin m =>
          sumFin (fun i2 : Fin m => sumFin (fun j2 : Fin m =>
            (if A i1 + A j1 = S t then (1 : Int) else 0) *
            (if A i2 + A j2 = S t then (1 : Int) else 0)))))) := by
    apply sumFin_congr
    intro t
    unfold repCountFin
    rw [← sumFin_mul_right]
    apply sumFin_congr
    intro i1
    rw [← sumFin_mul_right]
    apply sumFin_congr
    intro j1
    rw [← sumFin_mul_left]
    apply sumFin_congr
    intro i2
    rw [← sumFin_mul_left]
  rw [hexp, sumFin_swap]
  apply sumFin_congr
  intro i1
  rw [sumFin_swap]
  apply sumFin_congr
  intro j1
  rw [sumFin_swap]
  apply sumFin_congr
  intro i2
  rw [sumFin_swap]
  apply sumFin_congr
  intro j2
  obtain ⟨t0, ht0⟩ := hCover i1 j1
  rw [sumFin_delta_mul (fun t => A i1 + A j1 = S t) t0 ht0
    (fun t ht => hInj t t0 (ht.symm.trans ht0))
    (fun t => if A i2 + A j2 = S t then (1 : Int) else 0)]
  by_cases heq : A i1 + A j1 = A i2 + A j2
  · have h2 : A i2 + A j2 = S t0 := heq.symm.trans ht0
    simp [heq, h2]
  · have h2 : A i2 + A j2 ≠ S t0 := fun h => heq (ht0.trans h.symm)
    simp [heq, h2]

/-- 15. Fundamental Cauchy-Schwarz Additive Energy Bound: `(|A|^2)^2 <= |A + A| * E(A)`. -/
theorem additive_energy_cauchy_schwarz {m k : Nat} (A : Fin m → Int) (S : Fin k → Int)
    (hCover : ∀ i j : Fin m, ∃ t : Fin k, A i + A j = S t)
    (hInj : ∀ t1 t2 : Fin k, S t1 = S t2 → t1 = t2) :
    ((m : Int) * (m : Int)) * ((m : Int) * (m : Int)) ≤ (k : Int) * additiveEnergyFin A := by
  have hcs := cauchy_schwarz_sumFin k (fun t : Fin k => repCountFin A (S t))
  rw [repCount_sum_eq_sq A S hCover hInj] at hcs
  rw [repCount_sq_sum_eq_additiveEnergy A S hCover hInj] at hcs
  exact hcs

/-- Executable list-based additive energy `E(A)` for concrete witnesses. -/
def additiveEnergyList (A : List Int) : Int :=
  A.foldl (fun acc1 a1 =>
    acc1 + A.foldl (fun acc2 b1 =>
      acc2 + A.foldl (fun acc3 a2 =>
        acc3 + A.foldl (fun acc4 b2 =>
          if a1 + b1 = a2 + b2 then acc4 + 1 else acc4) 0) 0) 0) 0

/-- 16. Prime sumset & Goldbach additive energy witness on `[3, 5, 7, 11]`:
        all elements pass `isPrimeBool`, `|P + P| = 8 >= 4 + 4 - 1`, `P + P` hits `[6..18]`,
        `E(P) = 36`, and `(4^2)^2 = 256 <= 8 * 36 = 288`. -/
theorem prime_sumset_goldbach_energy_witness :
    let P : List Int := [3, 5, 7, 11]
    ([3, 5, 7, 11].all isPrimeBool = true) ∧
      isStrictlyInc P = true ∧
      (sumset P P).length = 8 ∧
      P.length + P.length - 1 ≤ (sumset P P).length ∧
      ([6, 8, 10, 12, 14, 16, 18].all (fun g => decide (g ∈ sumset P P)) = true) ∧
      additiveEnergyList P = 36 ∧
      ((4 : Int) * 4) * (4 * 4) ≤ 8 * additiveEnergyList P := by
  decide


/-! ## Bridge C: `Knot3D x LieAlgebra` Quantum-Group Bridge -/

/-- Exact integer `su(2)` Casimir eigenvalue `C_2(j) = j * (j + 2)` (matching `lieDim ⟨.A, j⟩`). -/
def su2Casimir (j : Nat) : Nat :=
  j * (j + 2)

/-- 17. Exact `su(2)` Casimir level spacing: `C_2(j + 1) = C_2(j) + (2 * j + 3)` and gap `2 * j + 3`. -/
theorem su2_casimir_level_spacing (j : Nat) :
    su2Casimir (j + 1) = su2Casimir j + (2 * j + 3) ∧
      su2Casimir (j + 1) - su2Casimir j = 2 * j + 3 := by
  unfold su2Casimir
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

/-- 18. Strict monotonicity of `su(2)` Casimir eigenvalues across spin levels `j1 < j2`. -/
theorem su2_casimir_strict_mono (j1 j2 : Nat) (h : j1 < j2) :
    su2Casimir j1 < su2Casimir j2 := by
  unfold su2Casimir
  have hle : j1 + 2 ≤ j2 + 2 := Nat.add_le_add_right (Nat.le_of_lt h) 2
  have h1 : j1 * (j1 + 2) ≤ j1 * (j2 + 2) := Nat.mul_le_mul_left j1 hle
  have h2 : j1 * (j2 + 2) < j2 * (j2 + 2) :=
    Nat.mul_lt_mul_of_pos_right h (Nat.zero_lt_succ (j2 + 1))
  omega

/-- Symmetric `q`-integer `[n]_q = ∑_{k=0}^{n-1} q^{2k - (n-1)}` encoded as a length-`(2n-1)`
    Laurent coefficient list (exponents `-(n-1), ..., +(n-1)`). -/
def qIntLaurent : Nat → List Int
  | 0 => []
  | 1 => [1]
  | n + 2 => 1 :: 0 :: qIntLaurent (n + 1)

/-- Pointwise sum of two Laurent coefficient lists of matching support. -/
def laurentAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: laurentAdd xs ys

/-- Classical `q = 1` specialization summing all Laurent coefficients. -/
def laurentEvalOne : List Int → Int
  | [] => 0
  | c :: cs => c + laurentEvalOne cs

private theorem qIntLaurent_succ_eq (n : Nat) (hn : 1 ≤ n) :
    qIntLaurent (n + 1) = 1 :: 0 :: qIntLaurent n := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ m => rfl

private theorem qIntLaurent_snoc (n : Nat) (hn : 1 ≤ n) :
    qIntLaurent (n + 1) = qIntLaurent n ++ [0, 1] := by
  induction n with
  | zero => exact absurd hn (by omega)
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ k =>
      have ih' := ih (by omega)
      change 1 :: 0 :: qIntLaurent (k + 2) = 1 :: 0 :: (qIntLaurent (k + 1) ++ [0, 1])
      rw [ih']

/-- 19. Every symmetric `q`-integer Laurent coefficient vector is strictly palindromic (`L.reverse = L`). -/
theorem qIntLaurent_palindromic : ∀ n : Nat, (qIntLaurent n).reverse = qIntLaurent n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have ih := qIntLaurent_palindromic (n + 1)
    rw [qIntLaurent_succ_eq (n + 1) (by omega)]
    have hsnoc := qIntLaurent_snoc (n + 1) (by omega)
    rw [List.reverse_cons, List.reverse_cons, ih, List.append_assoc]
    have h01 : ([0] : List Int) ++ [1] = [0, 1] := rfl
    rw [h01, ← hsnoc, qIntLaurent_succ_eq (n + 1) (by omega)]

/-- 20. Classical `q = 1` specialization recovers exact integer `[n]_1 = n` for all `n : Nat`. -/
theorem qIntLaurent_eval_one : ∀ n : Nat, laurentEvalOne (qIntLaurent n) = (n : Int)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    rw [qIntLaurent_succ_eq (n + 1) (by omega)]
    change 1 + (0 + laurentEvalOne (qIntLaurent (n + 1))) = ((n + 2 : Nat) : Int)
    rw [qIntLaurent_eval_one (n + 1)]
    omega

private theorem laurentAdd_shift_pair : ∀ (n : Nat), 1 ≤ n →
    laurentAdd (qIntLaurent n ++ [0, 0]) (qIntLaurent (n + 1)) =
      laurentAdd (qIntLaurent (n + 1)) (qIntLaurent n)
  | 0, hn => absurd hn (by omega)
  | 1, _ => rfl
  | n + 2, _ => by
    have ih := laurentAdd_shift_pair (n + 1) (by omega)
    rw [qIntLaurent_succ_eq (n + 2) (by omega), qIntLaurent_succ_eq (n + 1) (by omega)]
    change (1 + 1) :: (0 + 0) :: laurentAdd (qIntLaurent (n + 1) ++ [0, 0]) (qIntLaurent (n + 2)) =
      (1 + 1) :: (0 + 0) :: laurentAdd (qIntLaurent (n + 2)) (qIntLaurent (n + 1))
    rw [ih]

/-- 21. Quantum Clebsch-Gordan / `U_q(su(2))` recursion `(q + q^{-1}) * [n]_q = [n+1]_q + [n-1]_q`. -/
theorem qIntLaurent_clebsch_gordan_step : ∀ (n : Nat), 1 ≤ n →
    laurentAdd (qIntLaurent n ++ [0, 0]) ([0, 0] ++ qIntLaurent n) =
      laurentAdd (qIntLaurent (n + 1)) (0 :: 0 :: qIntLaurent (n - 1))
  | 0, hn => absurd hn (by omega)
  | 1, _ => rfl
  | n + 2, _ => by
    rw [qIntLaurent_succ_eq (n + 2) (by omega), qIntLaurent_succ_eq (n + 1) (by omega)]
    change (1 + 0) :: (0 + 0) :: laurentAdd (qIntLaurent (n + 1) ++ [0, 0]) (1 :: 0 :: qIntLaurent (n + 1)) =
      (1 + 0) :: (0 + 0) :: laurentAdd (1 :: 0 :: qIntLaurent (n + 1)) (qIntLaurent (n + 1))
    rw [← qIntLaurent_succ_eq (n + 1) (by omega)]
    rw [laurentAdd_shift_pair (n + 1) (by omega)]

/-- Trefoil Jones polynomial `V_{3_1}(t) = t + t^3 - t^4` evaluated at `t = ±1, 2`. -/
def trefoilJonesEval (t : Int) : Int :=
  t + t * t * t - t * t * t * t

/-- Mirror trefoil Jones polynomial `V_{3_1^*}(t) = t^{-1} + t^{-3} - t^{-4}` cleared by `t^4`:
    `t^3 + t - 1`. -/
def mirrorTrefoilJonesScaled (t : Int) : Int :=
  t * t * t + t - 1

/-- 22. Concrete Trefoil Quantum-Lie Chiral Bridge:
        links `Math.Knot3D.knotTrefoil` Seifert determinant `3` and Murasugi signature flip `-2 ↔ +2`
        with `Math.LieAlgebra.lieDim ⟨.A, 1⟩ = 3 = su2Casimir 1`, `[3]_1 = 3`, and Jones chirality
        (`V_{3_1}(1) = 1`, `|V_{3_1}(-1)| = 3`, `V_{3_1}(2) = -6 ≠ 9 = V_{3_1^*}(2)`). -/
theorem trefoil_quantum_lie_chiral_bridge :
    seifertSymDet knotTrefoil = (lieDim ⟨.A, 1⟩ : Int) ∧
      lieDim ⟨.A, 1⟩ = su2Casimir 1 ∧
      su2Casimir 1 = 3 ∧
      laurentEvalOne (qIntLaurent 3) = 3 ∧
      seifertSig2 knotTrefoil = -2 ∧
      seifertSig2 (mirrorSeifert knotTrefoil) = 2 ∧
      seifertSig2 knotTrefoil ≠ seifertSig2 (mirrorSeifert knotTrefoil) ∧
      trefoilJonesEval 1 = 1 ∧
      (trefoilJonesEval (-1)).natAbs = lieDim ⟨.A, 1⟩ ∧
      trefoilJonesEval 2 ≠ mirrorTrefoilJonesScaled 2 := by
  decide

/-! ## Bridge D: Bent Dual-Domain Anti-Compression (`Info.SuperpositionStorage` Anti-Dual-Basis Floor) -/

/-- Exact count of `true` entries in a Boolean selection mask over `Fin m`. -/
def countTrueFin : {m : Nat} → (Fin m → Bool) → Nat
  | 0, _ => 0
  | _ + 1, keep =>
    (if keep ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) +
      countTrueFin (fun i => keep ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Masked integer sum `∑_{i : keep i} f(i)`. -/
def maskedSumFin {m : Nat} (keep : Fin m → Bool) (f : Fin m → Int) : Int :=
  sumFin (fun i => if keep i then f i else 0)

private theorem countTrueFin_add_complement :
    ∀ {m : Nat} (keep : Fin m → Bool),
      countTrueFin keep + countTrueFin (fun i => !keep i) = m
  | 0, _ => rfl
  | m + 1, keep => by
    unfold countTrueFin
    have ih := countTrueFin_add_complement (fun i : Fin m => keep ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    cases h0 : keep ⟨0, Nat.zero_lt_succ m⟩
    · simp only [h0, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      omega

private theorem maskedSumFin_const :
    ∀ {m : Nat} (keep : Fin m → Bool) (c : Int),
      maskedSumFin keep (fun _ => c) = (countTrueFin keep : Int) * c
  | 0, _, c => by
    change (0 : Int) = (0 : Int) * c
    rw [Int.zero_mul]
  | m + 1, keep, c => by
    unfold maskedSumFin sumFin countTrueFin
    dsimp only
    have ih := maskedSumFin_const (fun i : Fin m => keep ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) c
    unfold maskedSumFin at ih
    rw [ih]
    cases h0 : keep ⟨0, Nat.zero_lt_succ m⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Int.zero_add]
    · simp only [↓reduceIte]
      have hsucc : ((1 + countTrueFin (fun i : Fin m => keep ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) : Nat) : Int) =
          1 + (countTrueFin (fun i : Fin m => keep ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) : Int) := by
        omega
      rw [hsucc, Int.add_mul, Int.one_mul]

/-- 23. Dual-Domain Anti-Compression Floor for Bent Sign Superpositions:
        a `2k`-bit Bent sign function `f` has flat energy `1` everywhere in time domain and
        flat energy `2^(2k)` everywhere in Walsh domain, so ANY Top-`k` subset in EITHER domain
        captures exact proportional energy `count(keep) * E_mode` and drops `(2^(2k) - count(keep)) * E_mode`. -/
theorem bent_dual_domain_topk_energy_bound (k : Nat) (f : Fin (2 ^ (2 * k)) → Int)
    (hf : ∀ x, f x = 1 ∨ f x = -1)
    (hbent : ∀ a, (walshCoeff (2 * k) f a).natAbs = 2 ^ k)
    (keepT keepW : Fin (2 ^ (2 * k)) → Bool) :
    maskedSumFin keepT (fun x => f x * f x) = (countTrueFin keepT : Int) ∧
      maskedSumFin (fun x => !keepT x) (fun x => f x * f x) =
        ((2 ^ (2 * k) - countTrueFin keepT : Nat) : Int) ∧
      maskedSumFin keepW (fun a => walshCoeff (2 * k) f a * walshCoeff (2 * k) f a) =
        (countTrueFin keepW : Int) * ((2 ^ (2 * k) : Nat) : Int) ∧
      maskedSumFin (fun a => !keepW a) (fun a => walshCoeff (2 * k) f a * walshCoeff (2 * k) f a) =
        ((2 ^ (2 * k) - countTrueFin keepW : Nat) : Int) * ((2 ^ (2 * k) : Nat) : Int) := by
  have hFlat := (bent_flat_saturates_parseval k f hf hbent).1
  have hTConst : (fun x : Fin (2 ^ (2 * k)) => f x * f x) = fun _ => (1 : Int) := by
    funext x
    exact sign_sq_eq_one (hf x)
  have hWConst :
      (fun a : Fin (2 ^ (2 * k)) => walshCoeff (2 * k) f a * walshCoeff (2 * k) f a) =
        fun _ => ((2 ^ (2 * k) : Nat) : Int) := by
    funext a
    exact hFlat a
  have hCompT := countTrueFin_add_complement keepT
  have hCompW := countTrueFin_add_complement keepW
  have hSubT : countTrueFin (fun x => !keepT x) = 2 ^ (2 * k) - countTrueFin keepT := by omega
  have hSubW : countTrueFin (fun a => !keepW a) = 2 ^ (2 * k) - countTrueFin keepW := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hTConst, maskedSumFin_const, Int.mul_one]
  · rw [hTConst, maskedSumFin_const, hSubT, Int.mul_one]
  · rw [hWConst, maskedSumFin_const]
  · rw [hWConst, maskedSumFin_const, hSubW]

/-- 24. Concrete `n = 4` Top-1 Separation Witness: `PARITY_4 (0x6996)` concentrates `100%` of
        its Walsh energy (`256 / 256`) in a single mode `0xF`, whereas `Bent-1 (0x0356)` forces
        any Top-1 mask in either time or Walsh domain to drop `15/16` of total energy (`15/16` & `240/256`). -/
theorem bent1_vs_parity4_top1_anti_compression :
    let keep15 : Fin 16 → Bool := fun a => a.val == 15
    let parityF := signBoolFun 4 0x6996
    let bentF := signBoolFun 4 0x0356
    countTrueFin keep15 = 1 ∧
      maskedSumFin keep15 (fun a => walshCoeff 4 parityF a * walshCoeff 4 parityF a) = 256 ∧
      maskedSumFin (fun a => !keep15 a) (fun a => walshCoeff 4 parityF a * walshCoeff 4 parityF a) = 0 ∧
      (∀ a0 : Fin 16,
        let keep1 : Fin 16 → Bool := fun a => a == a0
        countTrueFin keep1 = 1 ∧
          maskedSumFin keep1 (fun x => bentF x * bentF x) = 1 ∧
          maskedSumFin (fun x => !keep1 x) (fun x => bentF x * bentF x) = 15 ∧
          maskedSumFin keep1 (fun a => walshCoeff 4 bentF a * walshCoeff 4 bentF a) = 16 ∧
          maskedSumFin (fun a => !keep1 a) (fun a => walshCoeff 4 bentF a * walshCoeff 4 bentF a) = 240) := by
  decide

/-! ## Bridge E: Time-Reversal Symmetry Breaking, Wiener-Khinchin & 3rd-Order Bispectrum Phase Arrow -/

private theorem sumFin_neg {n : Nat} (f : Fin n → Int) :
    sumFin (fun i => -f i) = -sumFin f := by
  have h : (fun i => -f i) = (fun i => (-1 : Int) * f i) := by
    funext i
    rw [Int.neg_mul, Int.one_mul]
  rw [h, sumFin_mul_left (-1) f, Int.neg_mul, Int.one_mul]

private theorem ite_congr_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) (a b : Int) :
    (if P then a else b) = (if Q then a else b) := by
  split
  · rename_i hp
    have _hq : Q := h.mp hp
    split
    · rfl
    · contradiction
  · rename_i hnp
    have _hnq : ¬ Q := fun hq => hnp (h.mpr hq)
    split
    · contradiction
    · rfl

private theorem sumFin_perm {n : Nat} (σ σInv : Fin n → Fin n)
    (hLeft : ∀ i, σInv (σ i) = i) (hRight : ∀ j, σ (σInv j) = j)
    (f : Fin n → Int) :
    sumFin (fun i => f (σ i)) = sumFin f := by
  have hL : sumFin (fun i => f (σ i)) =
      sumFin (fun i => sumFin (fun j => (if j = σ i then (1 : Int) else 0) * f j)) := by
    apply sumFin_congr
    intro i
    exact (sumFin_delta_mul (fun j => j = σ i) (σ i) rfl (fun _ hj => hj) f).symm
  rw [hL, sumFin_swap]
  apply sumFin_congr
  intro j
  have hR : sumFin (fun i => (if j = σ i then (1 : Int) else 0) * f j) =
      sumFin (fun i => (if i = σInv j then (1 : Int) else 0) * f j) := by
    apply sumFin_congr
    intro i
    have hIff : (j = σ i) ↔ (i = σInv j) := by
      constructor
      · intro h1
        have h' := congrArg σInv h1
        rw [hLeft i] at h'
        exact h'.symm
      · intro h2
        have h' := congrArg σ h2
        rw [hRight j] at h'
        exact h'.symm
    rw [ite_congr_iff hIff 1 0]
  rw [hR]
  exact sumFin_delta_mul (fun i => i = σInv j) (σInv j) rfl (fun _ hi => hi) (fun _ => f j)

/-- Cyclic addition on `Fin n`. -/
def cycAdd {n : Nat} (a b : Fin n) : Fin n :=
  ⟨(a.val + b.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)⟩

/-- Cyclic subtraction on `Fin n`. -/
def cycSub {n : Nat} (a b : Fin n) : Fin n :=
  ⟨(a.val + (n - b.val)) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)⟩

/-- Cyclic time reversal `t ↦ (-t) mod n` on `Fin n`. -/
def cycNeg {n : Nat} (a : Fin n) : Fin n :=
  ⟨(n - a.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)⟩

private theorem cycAdd_sub_cancel {n : Nat} (t s : Fin n) : cycAdd (cycSub t s) s = t := by
  apply Fin.ext
  change ((t.val + (n - s.val)) % n + s.val) % n = t.val
  rw [Nat.add_mod, Nat.mod_mod]
  have hs : s.val < n := s.isLt
  have ht : t.val < n := t.isLt
  have hsum : t.val + (n - s.val) + s.val = t.val + n := by omega
  rw [← Nat.add_mod, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ht]

private theorem cycSub_add_cancel {n : Nat} (t s : Fin n) : cycSub (cycAdd t s) s = t := by
  apply Fin.ext
  change ((t.val + s.val) % n + (n - s.val)) % n = t.val
  rw [Nat.add_mod, Nat.mod_mod]
  have hs : s.val < n := s.isLt
  have ht : t.val < n := t.isLt
  have hsum : t.val + s.val + (n - s.val) = t.val + n := by omega
  rw [← Nat.add_mod, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ht]

private theorem cycSub_cycAdd_comm {n : Nat} (t s τ : Fin n) :
    cycAdd (cycSub t s) τ = cycSub (cycAdd t τ) s := by
  apply Fin.ext
  change ((t.val + (n - s.val)) % n + τ.val) % n = ((t.val + τ.val) % n + (n - s.val)) % n
  rw [Nat.add_mod ((t.val + (n - s.val)) % n) τ.val, Nat.mod_mod, ← Nat.add_mod]
  rw [Nat.add_mod ((t.val + τ.val) % n) (n - s.val), Nat.mod_mod, ← Nat.add_mod]
  have hAssoc : t.val + (n - s.val) + τ.val = t.val + τ.val + (n - s.val) := by omega
  rw [hAssoc]

private theorem cycNeg_invol {n : Nat} (a : Fin n) : cycNeg (cycNeg a) = a := by
  apply Fin.ext
  change (n - (n - a.val) % n) % n = a.val
  have ha : a.val < n := a.isLt
  by_cases hz : a.val = 0
  · simp [hz, Nat.mod_self]
  · have hlt1 : n - a.val < n := by omega
    rw [Nat.mod_eq_of_lt hlt1]
    have hsub : n - (n - a.val) = a.val := by omega
    rw [hsub, Nat.mod_eq_of_lt ha]

private def cycRevLag {n : Nat} (τ t : Fin n) : Fin n :=
  cycNeg (cycAdd t τ)

private theorem cycAdd_cycRevLag {n : Nat} (τ t : Fin n) :
    cycAdd (cycRevLag τ t) τ = cycNeg t := by
  apply Fin.ext
  change ((n - (t.val + τ.val) % n) % n + τ.val) % n = (n - t.val) % n
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have ht : t.val < n := t.isLt
  have hτ : τ.val < n := τ.isLt
  by_cases hlt : t.val + τ.val < n
  · rw [Nat.mod_eq_of_lt hlt]
    have hEq : n - (t.val + τ.val) + τ.val = n - t.val := by omega
    rw [hEq]
  · have hge : n ≤ t.val + τ.val := by omega
    have hrem : t.val + τ.val - n < n := by omega
    have hmod : (t.val + τ.val) % n = t.val + τ.val - n := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hrem]
    rw [hmod]
    have hEq : n - (t.val + τ.val - n) + τ.val = (n - t.val) + n := by omega
    rw [hEq, Nat.add_mod_right]

private theorem cycRevLag_invol {n : Nat} (τ t : Fin n) :
    cycRevLag τ (cycRevLag τ t) = t := by
  unfold cycRevLag
  change cycNeg (cycAdd (cycRevLag τ t) τ) = t
  rw [cycAdd_cycRevLag, cycNeg_invol]

/-- Cyclic time shift `(S_s x)(t) = x((t - s) mod n)`. -/
def cyclicShift {n : Nat} (s : Fin n) (x : Fin n → Int) : Fin n → Int :=
  fun t => x (cycSub t s)

/-- Cyclic time reversal `(R x)(t) = x((-t) mod n)`. -/
def cyclicRev {n : Nat} (x : Fin n → Int) : Fin n → Int :=
  fun t => x (cycNeg t)

/-- Cyclic 2nd-order autocorrelation `R_x(τ) = ∑_t x_t * x_{t + τ}`. -/
def cyclicAutocorr {n : Nat} (x : Fin n → Int) (τ : Fin n) : Int :=
  sumFin (fun t => x t * x (cycAdd t τ))

/-- Arbitrary shift-invariant quadratic functional `∑_τ w_τ * R_x(τ)`. -/
def quadFormSI {n : Nat} (w : Fin n → Int) (x : Fin n → Int) : Int :=
  sumFin (fun τ => w τ * cyclicAutocorr x τ)

/-- Asymmetric 3rd-order temporal skewness `A_3(x, τ) = ∑_t (x_t * x_{t+τ}^2 - x_t^2 * x_{t+τ})`. -/
def skew3 {n : Nat} (x : Fin n → Int) (τ : Fin n) : Int :=
  sumFin (fun t => x t * (x (cycAdd t τ) * x (cycAdd t τ)) - (x t * x t) * x (cycAdd t τ))

/-- 25. Cyclic 2nd-order autocorrelation is strictly invariant under cyclic time shifts for any `n`. -/
theorem cyclicAutocorr_shift_invariant {n : Nat} (s : Fin n) (x : Fin n → Int) (τ : Fin n) :
    cyclicAutocorr (cyclicShift s x) τ = cyclicAutocorr x τ := by
  unfold cyclicAutocorr cyclicShift
  have hCon : sumFin (fun t => x (cycSub t s) * x (cycSub (cycAdd t τ) s)) =
      sumFin (fun t => x (cycSub t s) * x (cycAdd (cycSub t s) τ)) := by
    apply sumFin_congr
    intro t
    rw [cycSub_cycAdd_comm]
  rw [hCon]
  exact sumFin_perm (fun t => cycSub t s) (fun t => cycAdd t s)
    (fun t => cycAdd_sub_cancel t s) (fun t => cycSub_add_cancel t s)
    (fun u => x u * x (cycAdd u τ))

/-- 26. Cyclic 2nd-order autocorrelation is strictly blind to time reversal (`R_{rev x}(τ) = R_x(τ)`). -/
theorem cyclicAutocorr_rev_invariant {n : Nat} (x : Fin n → Int) (τ : Fin n) :
    cyclicAutocorr (cyclicRev x) τ = cyclicAutocorr x τ := by
  unfold cyclicAutocorr cyclicRev
  have hCon : sumFin (fun t => x (cycNeg t) * x (cycNeg (cycAdd t τ))) =
      sumFin (fun t => x (cycRevLag τ t) * x (cycAdd (cycRevLag τ t) τ)) := by
    apply sumFin_congr
    intro t
    rw [cycAdd_cycRevLag, Int.mul_comm]
    rfl
  rw [hCon]
  exact sumFin_perm (cycRevLag τ) (cycRevLag τ)
    (cycRevLag_invol τ) (cycRevLag_invol τ) (fun u => x u * x (cycAdd u τ))

/-- 27. Degree-1 and Degree-2 shift-invariant statistics cannot distinguish `x` from time-reversed `R x`. -/
theorem degree1_degree2_shift_inv_blind_to_rev {n : Nat}
    (c : Int) (w : Fin n → Int) (s : Fin n) (x : Fin n → Int) :
    c * sumFin (cyclicRev x) = c * sumFin x ∧
      quadFormSI w (cyclicShift s x) = quadFormSI w x ∧
      quadFormSI w (cyclicRev x) = quadFormSI w x := by
  refine ⟨?_, ?_, ?_⟩
  · unfold cyclicRev
    rw [sumFin_perm cycNeg cycNeg cycNeg_invol cycNeg_invol x]
  · unfold quadFormSI
    apply sumFin_congr
    intro τ
    rw [cyclicAutocorr_shift_invariant]
  · unfold quadFormSI
    apply sumFin_congr
    intro τ
    rw [cyclicAutocorr_rev_invariant]

/-- 28. Asymmetric 3rd-order skewness `A_3(x, τ)` is strictly shift-invariant. -/
theorem skew3_shift_invariant {n : Nat} (s : Fin n) (x : Fin n → Int) (τ : Fin n) :
    skew3 (cyclicShift s x) τ = skew3 x τ := by
  unfold skew3 cyclicShift
  have hCon :
      sumFin (fun t => x (cycSub t s) * (x (cycSub (cycAdd t τ) s) * x (cycSub (cycAdd t τ) s)) -
        (x (cycSub t s) * x (cycSub t s)) * x (cycSub (cycAdd t τ) s)) =
      sumFin (fun t => x (cycSub t s) * (x (cycAdd (cycSub t s) τ) * x (cycAdd (cycSub t s) τ)) -
        (x (cycSub t s) * x (cycSub t s)) * x (cycAdd (cycSub t s) τ)) := by
    apply sumFin_congr
    intro t
    rw [cycSub_cycAdd_comm]
  rw [hCon]
  exact sumFin_perm (fun t => cycSub t s) (fun t => cycAdd t s)
    (fun t => cycAdd_sub_cancel t s) (fun t => cycSub_add_cancel t s)
    (fun u => x u * (x (cycAdd u τ) * x (cycAdd u τ)) - (x u * x u) * x (cycAdd u τ))

/-- 29. Asymmetric 3rd-order skewness `A_3` flips sign under cyclic time reversal (`A_3(R x, τ) = -A_3(x, τ)`). -/
theorem skew3_rev_neg {n : Nat} (x : Fin n → Int) (τ : Fin n) :
    skew3 (cyclicRev x) τ = -skew3 x τ := by
  unfold skew3 cyclicRev
  have hCon :
      sumFin (fun t => x (cycNeg t) * (x (cycNeg (cycAdd t τ)) * x (cycNeg (cycAdd t τ))) -
        (x (cycNeg t) * x (cycNeg t)) * x (cycNeg (cycAdd t τ))) =
      sumFin (fun t => -(x (cycRevLag τ t) * (x (cycAdd (cycRevLag τ t) τ) * x (cycAdd (cycRevLag τ t) τ)) -
        (x (cycRevLag τ t) * x (cycRevLag τ t)) * x (cycAdd (cycRevLag τ t) τ))) := by
    apply sumFin_congr
    intro t
    rw [cycAdd_cycRevLag]
    change x (cycNeg t) * (x (cycRevLag τ t) * x (cycRevLag τ t)) -
        (x (cycNeg t) * x (cycNeg t)) * x (cycRevLag τ t) =
      -(x (cycRevLag τ t) * (x (cycNeg t) * x (cycNeg t)) -
        (x (cycRevLag τ t) * x (cycRevLag τ t)) * x (cycNeg t))
    rw [Int.mul_comm (x (cycNeg t)) (x (cycRevLag τ t) * x (cycRevLag τ t))]
    rw [Int.mul_comm (x (cycNeg t) * x (cycNeg t)) (x (cycRevLag τ t))]
    omega
  rw [hCon, sumFin_neg]
  rw [sumFin_perm (cycRevLag τ) (cycRevLag τ) (cycRevLag_invol τ) (cycRevLag_invol τ)
    (fun u => x u * (x (cycAdd u τ) * x (cycAdd u τ)) - (x u * x u) * x (cycAdd u τ))]

/-- 30. Every time-reversible (even up to cyclic shift) signal satisfies `A_3(x, τ) = 0`. -/
theorem skew3_zero_of_shift_reversible {n : Nat} (x : Fin n → Int) (τ : Fin n)
    (hRev : ∃ s : Fin n, ∀ t : Fin n, cyclicRev x t = cyclicShift s x t) :
    skew3 x τ = 0 := by
  obtain ⟨s, hs⟩ := hRev
  have hEq : cyclicRev x = cyclicShift s x := funext hs
  have hNeg := skew3_rev_neg x τ
  rw [hEq, skew3_shift_invariant s x τ] at hNeg
  omega

/-- Exact Gaussian integers `Z[i]`. -/
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

/-- Gaussian integer multiplication over `Z[i]`. -/
def gMul (a b : GaussInt) : GaussInt :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

/-- Complex conjugation over `Z[i]`. -/
def gConj (a : GaussInt) : GaussInt :=
  ⟨a.re, -a.im⟩

/-- Squared modulus `|z|^2 = re^2 + im^2` over `Z[i]`. -/
def gNormSq (a : GaussInt) : Int :=
  a.re * a.re + a.im * a.im

/-- Roots of unity `(-i)^m` for `m : Fin 4`. -/
def powNegI (m : Fin 4) : GaussInt :=
  match m.val with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, -1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, 1⟩

/-- Roots of unity `(+i)^m` for `m : Fin 4`. -/
def powPosI (m : Fin 4) : GaussInt :=
  match m.val with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, -1⟩

/-- Exact 4-point DFT `X(k) = ∑_{t=0}^3 x_t (-i)^{k t}` over `Z[i]`. -/
def dft4 (x : Fin 4 → Int) (k : Fin 4) : GaussInt :=
  match k.val with
  | 0 => ⟨x 0 + x 1 + x 2 + x 3, 0⟩
  | 1 => ⟨x 0 - x 2, x 3 - x 1⟩
  | 2 => ⟨x 0 - x 1 + x 2 - x 3, 0⟩
  | _ => ⟨x 0 - x 2, x 1 - x 3⟩

/-- Scaled inverse 4-point DFT `∑_{k=0}^3 (+i)^{k t} X(k)` over `Z[i]`. -/
def idft4Scaled (X : Fin 4 → GaussInt) (t : Fin 4) : GaussInt :=
  let m0 := powPosI ⟨0, by decide⟩
  let m1 := powPosI ⟨t.val % 4, Nat.mod_lt _ (by decide)⟩
  let m2 := powPosI ⟨(2 * t.val) % 4, Nat.mod_lt _ (by decide)⟩
  let m3 := powPosI ⟨(3 * t.val) % 4, Nat.mod_lt _ (by decide)⟩
  let t0 := gMul m0 (X 0)
  let t1 := gMul m1 (X 1)
  let t2 := gMul m2 (X 2)
  let t3 := gMul m3 (X 3)
  ⟨t0.re + t1.re + t2.re + t3.re, t0.im + t1.im + t2.im + t3.im⟩

/-- 4-point power spectrum `|X(k)|^2` over `Int`. -/
def power4 (x : Fin 4 → Int) (k : Fin 4) : Int :=
  gNormSq (dft4 x k)

/-- Exact 3rd-order Bispectrum `B_x(k1, k2) = X(k1) X(k2) conj(X(k1 + k2))` over `Z[i]`. -/
def bispectrum4 (x : Fin 4 → Int) (k1 k2 : Fin 4) : GaussInt :=
  gMul (gMul (dft4 x k1) (dft4 x k2)) (gConj (dft4 x (cycAdd k1 k2)))

private theorem fin4_cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  decide

private theorem sumFin4_expand (f : Fin 4 → Int) :
    sumFin f = f 0 + f 1 + f 2 + f 3 := by
  change f 0 + (f 1 + (f 2 + (f 3 + 0))) = f 0 + f 1 + f 2 + f 3
  omega

/-- 31. Exact DFT-4 Parseval energy conservation and lossless 4-scaled inverse transform. -/
theorem dft4_parseval_and_inversion (x : Fin 4 → Int) :
    sumFin (power4 x) = 4 * sumFin (fun t => x t * x t) ∧
      (∀ t : Fin 4, (idft4Scaled (dft4 x) t).re = 4 * x t ∧
        (idft4Scaled (dft4 x) t).im = 0) := by
  constructor
  · rw [sumFin4_expand (power4 x), sumFin4_expand (fun t => x t * x t)]
    have hp0 : power4 x 0 = (x 0 + x 1 + x 2 + x 3) * (x 0 + x 1 + x 2 + x 3) := by
      change (x 0 + x 1 + x 2 + x 3) * (x 0 + x 1 + x 2 + x 3) + 0 * 0 = _
      omega
    have hp1 : power4 x 1 = (x 0 - x 2) * (x 0 - x 2) + (x 3 - x 1) * (x 3 - x 1) := rfl
    have hp2 : power4 x 2 = (x 0 - x 1 + x 2 - x 3) * (x 0 - x 1 + x 2 - x 3) := by
      change (x 0 - x 1 + x 2 - x 3) * (x 0 - x 1 + x 2 - x 3) + 0 * 0 = _
      omega
    have hp3 : power4 x 3 = (x 0 - x 2) * (x 0 - x 2) + (x 1 - x 3) * (x 1 - x 3) := rfl
    rw [hp0, hp1, hp2, hp3]
    have h02 := walsh_butterfly_energy (x 0 + x 2) (x 1 + x 3)
    have hA := walsh_butterfly_energy (x 0) (x 2)
    have hB := walsh_butterfly_energy (x 1) (x 3)
    have he0 : x 0 + x 1 + x 2 + x 3 = (x 0 + x 2) + (x 1 + x 3) := by omega
    have he2 : x 0 - x 1 + x 2 - x 3 = (x 0 + x 2) - (x 1 + x 3) := by omega
    have he3 : (x 1 - x 3) * (x 1 - x 3) = (x 3 - x 1) * (x 3 - x 1) := by
      have hm : x 1 - x 3 = -(x 3 - x 1) := by omega
      rw [hm, Int.neg_mul_neg]
    rw [he0, he2, he3]
    omega
  · intro t
    rcases fin4_cases t with rfl | rfl | rfl | rfl
    · change (1 * (x 0 + x 1 + x 2 + x 3) - 0 * 0) + (1 * (x 0 - x 2) - 0 * (x 3 - x 1)) +
        (1 * (x 0 - x 1 + x 2 - x 3) - 0 * 0) + (1 * (x 0 - x 2) - 0 * (x 1 - x 3)) = 4 * x 0 ∧
        (1 * 0 + 0 * (x 0 + x 1 + x 2 + x 3)) + (1 * (x 3 - x 1) + 0 * (x 0 - x 2)) +
        (1 * 0 + 0 * (x 0 - x 1 + x 2 - x 3)) + (1 * (x 1 - x 3) + 0 * (x 0 - x 2)) = 0
      constructor <;> omega
    · change (1 * (x 0 + x 1 + x 2 + x 3) - 0 * 0) + (0 * (x 0 - x 2) - 1 * (x 3 - x 1)) +
        ((-1) * (x 0 - x 1 + x 2 - x 3) - 0 * 0) + (0 * (x 0 - x 2) - (-1) * (x 1 - x 3)) = 4 * x 1 ∧
        (1 * 0 + 0 * (x 0 + x 1 + x 2 + x 3)) + (0 * (x 3 - x 1) + 1 * (x 0 - x 2)) +
        ((-1) * 0 + 0 * (x 0 - x 1 + x 2 - x 3)) + (0 * (x 1 - x 3) + (-1) * (x 0 - x 2)) = 0
      simp only [Int.zero_mul, Int.one_mul, Int.neg_mul]
      constructor <;> omega
    · change (1 * (x 0 + x 1 + x 2 + x 3) - 0 * 0) + ((-1) * (x 0 - x 2) - 0 * (x 3 - x 1)) +
        (1 * (x 0 - x 1 + x 2 - x 3) - 0 * 0) + ((-1) * (x 0 - x 2) - 0 * (x 1 - x 3)) = 4 * x 2 ∧
        (1 * 0 + 0 * (x 0 + x 1 + x 2 + x 3)) + ((-1) * (x 3 - x 1) + 0 * (x 0 - x 2)) +
        (1 * 0 + 0 * (x 0 - x 1 + x 2 - x 3)) + ((-1) * (x 1 - x 3) + 0 * (x 0 - x 2)) = 0
      simp only [Int.zero_mul, Int.one_mul, Int.neg_mul]
      constructor <;> omega
    · change (1 * (x 0 + x 1 + x 2 + x 3) - 0 * 0) + (0 * (x 0 - x 2) - (-1) * (x 3 - x 1)) +
        ((-1) * (x 0 - x 1 + x 2 - x 3) - 0 * 0) + (0 * (x 0 - x 2) - 1 * (x 1 - x 3)) = 4 * x 3 ∧
        (1 * 0 + 0 * (x 0 + x 1 + x 2 + x 3)) + (0 * (x 3 - x 1) + (-1) * (x 0 - x 2)) +
        ((-1) * 0 + 0 * (x 0 - x 1 + x 2 - x 3)) + (0 * (x 1 - x 3) + 1 * (x 0 - x 2)) = 0
      simp only [Int.zero_mul, Int.one_mul, Int.neg_mul]
      constructor <;> omega

private theorem sq_pair_expand (a b c d : Int) :
    (a - b) * (a - b) + (c - d) * (c - d) =
      (a * a + b * b + c * c + d * d) - 2 * (a * b + c * d) := by
  simp only [Int.sub_mul, Int.mul_sub]
  have hab : b * a = a * b := Int.mul_comm b a
  have hcd : d * c = c * d := Int.mul_comm d c
  have h2 : 2 * (a * b + c * d) = a * b + a * b + (c * d + c * d) := by omega
  omega

private theorem sq_sum4_expand (a b c d : Int) :
    (a + b + c + d) * (a + b + c + d) =
      (a * a + b * b + c * c + d * d) +
      2 * ((a * b + b * c + c * d + d * a) + (a * c + b * d)) := by
  have hca : c * a = a * c := Int.mul_comm c a
  have hdb : d * b = b * d := Int.mul_comm d b
  have hcb : c * b = b * c := Int.mul_comm c b
  have had : d * a = a * d := Int.mul_comm d a
  have hba : b * a = a * b := Int.mul_comm b a
  have hdc : d * c = c * d := Int.mul_comm d c
  have h1 : (a + b + c + d) * (a + b + c + d) =
      (a + c) * (a + c) + 2 * ((a + c) * (b + d)) + (b + d) * (b + d) := by
    have hsplit : a + b + c + d = (a + c) + (b + d) := by omega
    rw [hsplit]
    simp only [Int.add_mul, Int.mul_add]
    omega
  rw [h1]
  simp only [Int.add_mul, Int.mul_add]
  omega

/-- 32. Exact Wiener-Khinchin Theorem at `N = 4`: `DFT(R_x)(k) = |X(k)|^2` universally over `Z`. -/
theorem wiener_khinchin4_exact (x : Fin 4 → Int) (k : Fin 4) :
    dft4 (cyclicAutocorr x) k = ⟨power4 x k, 0⟩ := by
  have hR0 : cyclicAutocorr x 0 = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 := by
    change x 0 * x 0 + (x 1 * x 1 + (x 2 * x 2 + (x 3 * x 3 + 0))) = _
    omega
  have hR1 : cyclicAutocorr x 1 = x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 0 := by
    change x 0 * x 1 + (x 1 * x 2 + (x 2 * x 3 + (x 3 * x 0 + 0))) = _
    omega
  have hR2 : cyclicAutocorr x 2 = x 0 * x 2 + x 1 * x 3 + x 2 * x 0 + x 3 * x 1 := by
    change x 0 * x 2 + (x 1 * x 3 + (x 2 * x 0 + (x 3 * x 1 + 0))) = _
    omega
  have hR3 : cyclicAutocorr x 3 = x 0 * x 3 + x 1 * x 0 + x 2 * x 1 + x 3 * x 2 := by
    change x 0 * x 3 + (x 1 * x 0 + (x 2 * x 1 + (x 3 * x 2 + 0))) = _
    omega
  have hc20 : x 2 * x 0 = x 0 * x 2 := Int.mul_comm _ _
  have hc31 : x 3 * x 1 = x 1 * x 3 := Int.mul_comm _ _
  have hc10 : x 1 * x 0 = x 0 * x 1 := Int.mul_comm _ _
  have hc21 : x 2 * x 1 = x 1 * x 2 := Int.mul_comm _ _
  have hc32 : x 3 * x 2 = x 2 * x 3 := Int.mul_comm _ _
  have hc03 : x 0 * x 3 = x 3 * x 0 := Int.mul_comm _ _
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · change (⟨cyclicAutocorr x 0 + cyclicAutocorr x 1 + cyclicAutocorr x 2 + cyclicAutocorr x 3, 0⟩ : GaussInt) =
      ⟨(x 0 + x 1 + x 2 + x 3) * (x 0 + x 1 + x 2 + x 3) + 0 * 0, 0⟩
    rw [hR0, hR1, hR2, hR3]
    congr 1
    have hE := sq_sum4_expand (x 0) (x 1) (x 2) (x 3)
    omega
  · change (⟨cyclicAutocorr x 0 - cyclicAutocorr x 2, cyclicAutocorr x 3 - cyclicAutocorr x 1⟩ : GaussInt) =
      ⟨(x 0 - x 2) * (x 0 - x 2) + (x 3 - x 1) * (x 3 - x 1), 0⟩
    rw [hR0, hR1, hR2, hR3]
    have hS := sq_pair_expand (x 0) (x 2) (x 3) (x 1)
    congr 1 <;> omega
  · change (⟨cyclicAutocorr x 0 - cyclicAutocorr x 1 + cyclicAutocorr x 2 - cyclicAutocorr x 3, 0⟩ : GaussInt) =
      ⟨(x 0 - x 1 + x 2 - x 3) * (x 0 - x 1 + x 2 - x 3) + 0 * 0, 0⟩
    rw [hR0, hR1, hR2, hR3]
    congr 1
    have hE := sq_sum4_expand (x 0) (-x 1) (x 2) (-x 3)
    have hsq1 : (-x 1) * (-x 1) = x 1 * x 1 := Int.neg_mul_neg _ _
    have hsq3 : (-x 3) * (-x 3) = x 3 * x 3 := Int.neg_mul_neg _ _
    have hsum : x 0 + (-x 1) + x 2 + (-x 3) = x 0 - x 1 + x 2 - x 3 := by omega
    rw [hsum, hsq1, hsq3] at hE
    simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg] at hE
    omega
  · change (⟨cyclicAutocorr x 0 - cyclicAutocorr x 2, cyclicAutocorr x 1 - cyclicAutocorr x 3⟩ : GaussInt) =
      ⟨(x 0 - x 2) * (x 0 - x 2) + (x 1 - x 3) * (x 1 - x 3), 0⟩
    rw [hR0, hR1, hR2, hR3]
    have hS := sq_pair_expand (x 0) (x 2) (x 1) (x 3)
    congr 1 <;> omega

private theorem gNormSq_mul (a b : GaussInt) :
    gNormSq (gMul a b) = gNormSq a * gNormSq b := by
  unfold gNormSq gMul
  dsimp only
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  have h1 : a.re * b.re * (a.im * b.im) = a.re * b.im * (a.im * b.re) := by
    rw [Int.mul_assoc a.re b.re (a.im * b.im), Int.mul_left_comm b.re a.im b.im]
    rw [← Int.mul_assoc a.re a.im (b.re * b.im), Int.mul_comm b.re b.im]
    rw [Int.mul_assoc a.re a.im (b.im * b.re), Int.mul_left_comm a.im b.im b.re]
    rw [← Int.mul_assoc a.re b.im (a.im * b.re)]
  have h1b : a.im * b.im * (a.re * b.re) = a.re * b.re * (a.im * b.im) := Int.mul_comm _ _
  have h2 : a.im * b.re * (a.re * b.im) = a.re * b.im * (a.im * b.re) := Int.mul_comm _ _
  have h3 : (a.re * b.re) * (a.re * b.re) = (a.re * a.re) * (b.re * b.re) := by
    rw [Int.mul_assoc, Int.mul_left_comm b.re a.re b.re, ← Int.mul_assoc]
  have h4 : (a.im * b.im) * (a.im * b.im) = (a.im * a.im) * (b.im * b.im) := by
    rw [Int.mul_assoc, Int.mul_left_comm b.im a.im b.im, ← Int.mul_assoc]
  have h5 : (a.re * b.im) * (a.re * b.im) = (a.re * a.re) * (b.im * b.im) := by
    rw [Int.mul_assoc, Int.mul_left_comm b.im a.re b.im, ← Int.mul_assoc]
  have h6 : (a.im * b.re) * (a.im * b.re) = (a.im * a.im) * (b.re * b.re) := by
    rw [Int.mul_assoc, Int.mul_left_comm b.re a.im b.re, ← Int.mul_assoc]
  omega

private theorem gNormSq_powNegI : ∀ m : Fin 4, gNormSq (powNegI m) = 1 := by
  decide

private theorem gNormSq_conj (a : GaussInt) : gNormSq (gConj a) = gNormSq a := by
  unfold gNormSq gConj
  dsimp only
  rw [Int.neg_mul_neg]

private theorem dft4_shift_phase_eigen (x : Fin 4 → Int) (s k : Fin 4) :
    dft4 (cyclicShift s x) k =
      gMul (powNegI ⟨(k.val * s.val) % 4, Nat.mod_lt _ (by decide)⟩) (dft4 x k) := by
  rcases fin4_cases s with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases k with rfl | rfl | rfl | rfl
  · change (⟨x 0 + x 1 + x 2 + x 3, 0⟩ : GaussInt) = ⟨1 * (x 0 + x 1 + x 2 + x 3) - 0 * 0, 1 * 0 + 0 * (x 0 + x 1 + x 2 + x 3)⟩
    simp only [Int.zero_mul, Int.one_mul, Int.sub_zero, Int.add_zero]
  · change (⟨x 0 - x 2, x 3 - x 1⟩ : GaussInt) = ⟨1 * (x 0 - x 2) - 0 * (x 3 - x 1), 1 * (x 3 - x 1) + 0 * (x 0 - x 2)⟩
    simp only [Int.zero_mul, Int.one_mul, Int.sub_zero, Int.add_zero]
  · change (⟨x 0 - x 1 + x 2 - x 3, 0⟩ : GaussInt) = ⟨1 * (x 0 - x 1 + x 2 - x 3) - 0 * 0, 1 * 0 + 0 * (x 0 - x 1 + x 2 - x 3)⟩
    simp only [Int.zero_mul, Int.one_mul, Int.sub_zero, Int.add_zero]
  · change (⟨x 0 - x 2, x 1 - x 3⟩ : GaussInt) = ⟨1 * (x 0 - x 2) - 0 * (x 1 - x 3), 1 * (x 1 - x 3) + 0 * (x 0 - x 2)⟩
    simp only [Int.zero_mul, Int.one_mul, Int.sub_zero, Int.add_zero]
  · change (⟨x 3 + x 0 + x 1 + x 2, 0⟩ : GaussInt) = ⟨1 * (x 0 + x 1 + x 2 + x 3) - 0 * 0, 1 * 0 + 0 * (x 0 + x 1 + x 2 + x 3)⟩
    simp only [Int.zero_mul, Int.one_mul, Int.sub_zero, Int.add_zero]; congr 1; omega
  · change (⟨x 3 - x 1, x 2 - x 0⟩ : GaussInt) = ⟨0 * (x 0 - x 2) - (-1) * (x 3 - x 1), 0 * (x 3 - x 1) + (-1) * (x 0 - x 2)⟩
    simp only [Int.zero_mul, Int.neg_mul, Int.one_mul]; congr 1 <;> omega
  · change (⟨x 3 - x 0 + x 1 - x 2, 0⟩ : GaussInt) = ⟨(-1) * (x 0 - x 1 + x 2 - x 3) - 0 * 0, (-1) * 0 + 0 * (x 0 - x 1 + x 2 - x 3)⟩
    simp only [Int.zero_mul, Int.neg_mul, Int.one_mul]; congr 1; omega
  · change (⟨x 3 - x 1, x 0 - x 2⟩ : GaussInt) = ⟨0 * (x 0 - x 2) - 1 * (x 1 - x 3), 0 * (x 1 - x 3) + 1 * (x 0 - x 2)⟩
    simp only [Int.zero_mul, Int.one_mul]; congr 1 <;> omega
  · change (⟨x 2 + x 3 + x 0 + x 1, 0⟩ : GaussInt) = ⟨1 * (x 0 + x 1 + x 2 + x 3) - 0 * 0, 1 * 0 + 0 * (x 0 + x 1 + x 2 + x 3)⟩
    simp only [Int.zero_mul, Int.one_mul]; congr 1; omega
  · change (⟨x 2 - x 0, x 1 - x 3⟩ : GaussInt) = ⟨(-1) * (x 0 - x 2) - 0 * (x 3 - x 1), (-1) * (x 3 - x 1) + 0 * (x 0 - x 2)⟩
    simp only [Int.zero_mul, Int.neg_mul, Int.one_mul]; congr 1 <;> omega
  · change (⟨x 2 - x 3 + x 0 - x 1, 0⟩ : GaussInt) = ⟨1 * (x 0 - x 1 + x 2 - x 3) - 0 * 0, 1 * 0 + 0 * (x 0 - x 1 + x 2 - x 3)⟩
    simp only [Int.zero_mul, Int.one_mul]; congr 1; omega
  · change (⟨x 2 - x 0, x 3 - x 1⟩ : GaussInt) = ⟨(-1) * (x 0 - x 2) - 0 * (x 1 - x 3), (-1) * (x 1 - x 3) + 0 * (x 0 - x 2)⟩
    simp only [Int.zero_mul, Int.neg_mul, Int.one_mul]; congr 1 <;> omega
  · change (⟨x 1 + x 2 + x 3 + x 0, 0⟩ : GaussInt) = ⟨1 * (x 0 + x 1 + x 2 + x 3) - 0 * 0, 1 * 0 + 0 * (x 0 + x 1 + x 2 + x 3)⟩
    simp only [Int.zero_mul, Int.one_mul]; congr 1; omega
  · change (⟨x 1 - x 3, x 0 - x 2⟩ : GaussInt) = ⟨0 * (x 0 - x 2) - 1 * (x 3 - x 1), 0 * (x 3 - x 1) + 1 * (x 0 - x 2)⟩
    simp only [Int.zero_mul, Int.one_mul]; congr 1 <;> omega
  · change (⟨x 1 - x 2 + x 3 - x 0, 0⟩ : GaussInt) = ⟨(-1) * (x 0 - x 1 + x 2 - x 3) - 0 * 0, (-1) * 0 + 0 * (x 0 - x 1 + x 2 - x 3)⟩
    simp only [Int.zero_mul, Int.neg_mul, Int.one_mul]; congr 1; omega
  · change (⟨x 1 - x 3, x 2 - x 0⟩ : GaussInt) = ⟨0 * (x 0 - x 2) - (-1) * (x 1 - x 3), 0 * (x 1 - x 3) + (-1) * (x 0 - x 2)⟩
    simp only [Int.zero_mul, Int.neg_mul, Int.one_mul]; congr 1 <;> omega

private theorem dft4_rev_conj (x : Fin 4 → Int) (k : Fin 4) :
    dft4 (cyclicRev x) k = gConj (dft4 x k) := by
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · change (⟨x 0 + x 3 + x 2 + x 1, 0⟩ : GaussInt) = ⟨x 0 + x 1 + x 2 + x 3, -0⟩
    congr 1; omega
  · change (⟨x 0 - x 2, x 1 - x 3⟩ : GaussInt) = ⟨x 0 - x 2, -(x 3 - x 1)⟩
    congr 1; omega
  · change (⟨x 0 - x 3 + x 2 - x 1, 0⟩ : GaussInt) = ⟨x 0 - x 1 + x 2 - x 3, -0⟩
    congr 1; omega
  · change (⟨x 0 - x 2, x 3 - x 1⟩ : GaussInt) = ⟨x 0 - x 2, -(x 1 - x 3)⟩
    congr 1; omega

/-- 33. Fourier eigenspace characterization of time shifts (`(-i)^{ks}`) and time reversal (`conj X`),
        proving power-spectrum blindness and `Im X(k) = 0 <-> cyclicRev x = x`. -/
theorem dft4_shift_phase_eigen_and_rev_conj (x : Fin 4 → Int) :
    (∀ s k : Fin 4, dft4 (cyclicShift s x) k =
        gMul (powNegI ⟨(k.val * s.val) % 4, Nat.mod_lt _ (by decide)⟩) (dft4 x k)) ∧
      (∀ s k : Fin 4, power4 (cyclicShift s x) k = power4 x k) ∧
      (∀ k : Fin 4, dft4 (cyclicRev x) k = gConj (dft4 x k)) ∧
      (∀ k : Fin 4, power4 (cyclicRev x) k = power4 x k) ∧
      ((∀ k : Fin 4, (dft4 x k).im = 0) ↔ (∀ t : Fin 4, cyclicRev x t = x t)) := by
  refine ⟨dft4_shift_phase_eigen x, ?_, dft4_rev_conj x, ?_, ?_⟩
  · intro s k
    unfold power4
    rw [dft4_shift_phase_eigen, gNormSq_mul, gNormSq_powNegI, Int.one_mul]
  · intro k
    unfold power4
    rw [dft4_rev_conj, gNormSq_conj]
  · constructor
    · intro hIm t
      have h1 := hIm 1
      change x 3 - x 1 = 0 at h1
      rcases fin4_cases t with rfl | rfl | rfl | rfl
      · rfl
      · change x 3 = x 1; omega
      · rfl
      · change x 1 = x 3; omega
    · intro hSym k
      have hk := congrArg GaussInt.im (dft4_rev_conj x k)
      have hx : cyclicRev x = x := funext hSym
      rw [hx] at hk
      change (dft4 x k).im = -(dft4 x k).im at hk
      omega

private theorem gMul_comm (a b : GaussInt) : gMul a b = gMul b a := by
  unfold gMul
  have h1 : a.re * b.re = b.re * a.re := Int.mul_comm _ _
  have h2 : a.im * b.im = b.im * a.im := Int.mul_comm _ _
  have h3 : a.re * b.im = b.im * a.re := Int.mul_comm _ _
  have h4 : a.im * b.re = b.re * a.im := Int.mul_comm _ _
  congr 1 <;> omega

private theorem gMul_assoc (a b c : GaussInt) : gMul (gMul a b) c = gMul a (gMul b c) := by
  unfold gMul
  dsimp only
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  have m1 : a.re * b.re * c.re = a.re * (b.re * c.re) := Int.mul_assoc _ _ _
  have m2 : a.im * b.im * c.re = a.im * (b.im * c.re) := Int.mul_assoc _ _ _
  have m3 : a.re * b.im * c.im = a.re * (b.im * c.im) := Int.mul_assoc _ _ _
  have m4 : a.im * b.re * c.im = a.im * (b.re * c.im) := Int.mul_assoc _ _ _
  have m5 : a.re * b.re * c.im = a.re * (b.re * c.im) := Int.mul_assoc _ _ _
  have m6 : a.im * b.im * c.im = a.im * (b.im * c.im) := Int.mul_assoc _ _ _
  have m7 : a.re * b.im * c.re = a.re * (b.im * c.re) := Int.mul_assoc _ _ _
  have m8 : a.im * b.re * c.re = a.im * (b.re * c.re) := Int.mul_assoc _ _ _
  congr 1 <;> omega

private theorem gConj_mul (a b : GaussInt) : gConj (gMul a b) = gMul (gConj a) (gConj b) := by
  unfold gConj gMul
  dsimp only
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  congr 1 <;> omega

private theorem gMul_one_left (a : GaussInt) : gMul ⟨1, 0⟩ a = a := by
  unfold gMul
  dsimp only
  simp only [Int.one_mul, Int.zero_mul, Int.sub_zero, Int.add_zero]

private theorem powNegI_bispec_cancel :
    ∀ s k1 k2 : Fin 4,
      gMul (gMul (powNegI ⟨(k1.val * s.val) % 4, Nat.mod_lt _ (by decide)⟩)
                 (powNegI ⟨(k2.val * s.val) % 4, Nat.mod_lt _ (by decide)⟩))
           (gConj (powNegI ⟨((cycAdd k1 k2).val * s.val) % 4, Nat.mod_lt _ (by decide)⟩)) =
        ⟨1, 0⟩ := by
  decide

/-- 34. Exact 3rd-order Bispectrum symmetry laws: strictly shift-invariant yet time-reversal conjugating
        (`B_{rev x} = conj(B_x)`), so `Im B_x ≠ 0` certifies broken time-reversal symmetry up to arbitrary shifts. -/
theorem bispectrum4_shift_inv_and_rev_conj (x : Fin 4 → Int) (k1 k2 : Fin 4) :
    (∀ s : Fin 4, bispectrum4 (cyclicShift s x) k1 k2 = bispectrum4 x k1 k2) ∧
      bispectrum4 (cyclicRev x) k1 k2 = gConj (bispectrum4 x k1 k2) ∧
      (bispectrum4 (cyclicRev x) k1 k2).im = -(bispectrum4 x k1 k2).im ∧
      ((∃ s : Fin 4, ∀ t : Fin 4, cyclicRev x t = cyclicShift s x t) →
        (bispectrum4 x k1 k2).im = 0) := by
  have hShift : ∀ s : Fin 4, bispectrum4 (cyclicShift s x) k1 k2 = bispectrum4 x k1 k2 := by
    intro s
    unfold bispectrum4
    rw [dft4_shift_phase_eigen x s k1, dft4_shift_phase_eigen x s k2,
        dft4_shift_phase_eigen x s (cycAdd k1 k2), gConj_mul]
    let p1 := powNegI ⟨(k1.val * s.val) % 4, Nat.mod_lt _ (by decide)⟩
    let p2 := powNegI ⟨(k2.val * s.val) % 4, Nat.mod_lt _ (by decide)⟩
    let p3 := gConj (powNegI ⟨((cycAdd k1 k2).val * s.val) % 4, Nat.mod_lt _ (by decide)⟩)
    let x1 := dft4 x k1
    let x2 := dft4 x k2
    let x3 := gConj (dft4 x (cycAdd k1 k2))
    change gMul (gMul (gMul p1 x1) (gMul p2 x2)) (gMul p3 x3) = gMul (gMul x1 x2) x3
    have h12 : gMul (gMul p1 x1) (gMul p2 x2) = gMul (gMul p1 p2) (gMul x1 x2) := by
      rw [gMul_assoc p1 x1 (gMul p2 x2), gMul_comm x1 (gMul p2 x2)]
      rw [gMul_assoc p2 x2 x1, gMul_comm x2 x1, ← gMul_assoc p1 p2 (gMul x1 x2)]
    rw [h12, gMul_assoc (gMul p1 p2) (gMul x1 x2) (gMul p3 x3)]
    rw [gMul_comm (gMul x1 x2) (gMul p3 x3), gMul_assoc p3 x3 (gMul x1 x2)]
    rw [← gMul_assoc (gMul p1 p2) p3 (gMul x3 (gMul x1 x2))]
    have hcan : gMul (gMul p1 p2) p3 = ⟨1, 0⟩ := powNegI_bispec_cancel s k1 k2
    rw [hcan, gMul_one_left, gMul_comm]
  have hRev : bispectrum4 (cyclicRev x) k1 k2 = gConj (bispectrum4 x k1 k2) := by
    unfold bispectrum4
    rw [dft4_rev_conj x k1, dft4_rev_conj x k2, dft4_rev_conj x (cycAdd k1 k2)]
    rw [gConj_mul, gConj_mul]
  have hIm : (bispectrum4 (cyclicRev x) k1 k2).im = -(bispectrum4 x k1 k2).im := by
    rw [hRev]
    rfl
  refine ⟨hShift, hRev, hIm, ?_⟩
  intro ⟨s, hs⟩
  have hEq : cyclicRev x = cyclicShift s x := funext hs
  have hRevIm := hIm
  rw [hEq, congrArg GaussInt.im (hShift s)] at hRevIm
  omega

/-- 35. Exact Frequency-Time Phase-Arrow Duality: `Im B_x(1, 1) = 2 * A_3(x, 1)` for every signal `x : Fin 4 -> Int`. -/
theorem bispectrum4_imag_eq_two_skew3 (x : Fin 4 → Int) :
    (bispectrum4 x 1 1).im = 2 * skew3 x 1 := by
  have hL : (bispectrum4 x 1 1).im =
      2 * ((x 0 - x 2) * (x 3 - x 1) * (x 0 - x 1 + x 2 - x 3)) := by
    have hcyc : cycAdd (1 : Fin 4) 1 = 2 := rfl
    change ((gMul (gMul (dft4 x 1) (dft4 x 1)) (gConj (dft4 x (cycAdd 1 1)))).im) = _
    rw [hcyc]
    change (((x 0 - x 2) * (x 0 - x 2) - (x 3 - x 1) * (x 3 - x 1)) * (-0) +
      ((x 0 - x 2) * (x 3 - x 1) + (x 3 - x 1) * (x 0 - x 2)) * (x 0 - x 1 + x 2 - x 3)) = _
    have hc : (x 3 - x 1) * (x 0 - x 2) = (x 0 - x 2) * (x 3 - x 1) := Int.mul_comm _ _
    have hmul : ((x 0 - x 2) * (x 3 - x 1) + (x 3 - x 1) * (x 0 - x 2)) * (x 0 - x 1 + x 2 - x 3) =
        2 * ((x 0 - x 2) * (x 3 - x 1) * (x 0 - x 1 + x 2 - x 3)) := by
      have h2 : (x 0 - x 2) * (x 3 - x 1) + (x 3 - x 1) * (x 0 - x 2) =
          2 * ((x 0 - x 2) * (x 3 - x 1)) := by omega
      rw [h2, Int.mul_assoc]
    have hz : ((x 0 - x 2) * (x 0 - x 2) - (x 3 - x 1) * (x 3 - x 1)) * (-0) = 0 := by omega
    rw [hz, Int.zero_add, hmul]
  have hS : skew3 x 1 =
      x 0 * (x 1 * x 1) - (x 0 * x 0) * x 1 +
      (x 1 * (x 2 * x 2) - (x 1 * x 1) * x 2) +
      (x 2 * (x 3 * x 3) - (x 2 * x 2) * x 3) +
      (x 3 * (x 0 * x 0) - (x 3 * x 3) * x 0) := by
    change x 0 * (x 1 * x 1) - x 0 * x 0 * x 1 +
      (x 1 * (x 2 * x 2) - x 1 * x 1 * x 2 +
      (x 2 * (x 3 * x 3) - x 2 * x 2 * x 3 +
      (x 3 * (x 0 * x 0) - x 3 * x 3 * x 0 + 0))) = _
    omega
  have hFac : (x 0 - x 2) * (x 3 - x 1) * (x 0 - x 1 + x 2 - x 3) = skew3 x 1 := by
    rw [hS]
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
    have c10 : x 1 * x 0 = x 0 * x 1 := Int.mul_comm _ _
    have c20 : x 2 * x 0 = x 0 * x 2 := Int.mul_comm _ _
    have c21 : x 2 * x 1 = x 1 * x 2 := Int.mul_comm _ _
    have c30 : x 3 * x 0 = x 0 * x 3 := Int.mul_comm _ _
    have c31 : x 3 * x 1 = x 1 * x 3 := Int.mul_comm _ _
    have c32 : x 3 * x 2 = x 2 * x 3 := Int.mul_comm _ _
    have t01 : x 0 * x 3 * x 0 = x 3 * (x 0 * x 0) := by rw [Int.mul_assoc, c30, ← Int.mul_assoc, Int.mul_comm (x 0 * x 0) (x 3)]
    have t02 : x 0 * x 1 * x 0 = x 0 * x 0 * x 1 := by rw [Int.mul_assoc, c10, ← Int.mul_assoc]
    have t03 : x 0 * x 3 * x 1 = x 0 * (x 1 * x 3) := by rw [Int.mul_assoc, c31]
    have t04 : x 0 * x 1 * x 1 = x 0 * (x 1 * x 1) := Int.mul_assoc _ _ _
    have t05 : x 0 * x 3 * x 2 = x 0 * (x 2 * x 3) := by rw [Int.mul_assoc, c32]
    have t06 : x 0 * x 1 * x 2 = x 0 * (x 1 * x 2) := Int.mul_assoc _ _ _
    have t07 : x 0 * x 3 * x 3 = x 0 * (x 3 * x 3) := Int.mul_assoc _ _ _
    have t08 : x 0 * x 1 * x 3 = x 0 * (x 1 * x 3) := Int.mul_assoc _ _ _
    have t09 : x 2 * x 3 * x 0 = x 0 * (x 2 * x 3) := by rw [Int.mul_assoc, c30, ← Int.mul_assoc, c20, Int.mul_assoc]
    have t10 : x 2 * x 1 * x 0 = x 0 * (x 1 * x 2) := by rw [Int.mul_assoc, c10, ← Int.mul_assoc, c20, Int.mul_assoc, c21]
    have t11 : x 2 * x 3 * x 1 = x 1 * (x 2 * x 3) := by rw [Int.mul_assoc, c31, ← Int.mul_assoc, c21, Int.mul_assoc]
    have t12 : x 2 * x 1 * x 1 = x 1 * x 1 * x 2 := by rw [Int.mul_assoc, Int.mul_comm (x 2) (x 1 * x 1)]
    have t13 : x 2 * x 3 * x 2 = x 2 * x 2 * x 3 := by rw [Int.mul_assoc, c32, ← Int.mul_assoc]
    have t14 : x 2 * x 1 * x 2 = x 1 * (x 2 * x 2) := by rw [c21, Int.mul_assoc]
    have t15 : x 2 * x 3 * x 3 = x 2 * (x 3 * x 3) := Int.mul_assoc _ _ _
    have t16 : x 2 * x 1 * x 3 = x 1 * (x 2 * x 3) := by rw [c21, Int.mul_assoc]
    have t17 : x 3 * x 3 * x 0 = x 0 * (x 3 * x 3) := Int.mul_comm _ _
    rw [t01, t02, t03, t04, t05, t06, t07, t08, t09, t10, t11, t12, t13, t14, t15, t16, t17]
    omega
  rw [hL, hFac]

/-- 36. Minimal Time-Reversal Phase-Arrow Witness (`N = 4` & `N = 3`):
        `x = (1, 2, 0, 0)` vs `rev(x) = (1, 0, 0, 2)` share IDENTICAL DFT power spectrum `(9, 5, 1, 5)`
        and IDENTICAL 2nd-order autocorrelation `(5, 2, 0, 2)`, yet strictly break symmetry in
        3rd-order Bispectrum (`Im B_x(1,1) = +4 ≠ -4 = Im B_{rev x}(1,1)`) and 3rd-order skewness (`+2 ≠ -2`). -/
theorem time_reversal_phase_arrow_witness :
    let x4 : Fin 4 → Int := fun t => match t.val with | 0 => 1 | 1 => 2 | _ => 0
    let x3 : Fin 3 → Int := fun t => match t.val with | 0 => 1 | 1 => 2 | _ => 0
    (∀ k : Fin 4, power4 x4 k = power4 (cyclicRev x4) k) ∧
      (∀ τ : Fin 4, cyclicAutocorr x4 τ = cyclicAutocorr (cyclicRev x4) τ) ∧
      (bispectrum4 x4 1 1).im = 4 ∧
      (bispectrum4 (cyclicRev x4) 1 1).im = -4 ∧
      (bispectrum4 x4 1 1).im ≠ (bispectrum4 (cyclicRev x4) 1 1).im ∧
      skew3 x4 1 = 2 ∧
      skew3 (cyclicRev x4) 1 = -2 ∧
      (¬ ∃ s : Fin 4, ∀ t : Fin 4, cyclicRev x4 t = cyclicShift s x4 t) ∧
      (∀ τ : Fin 3, cyclicAutocorr x3 τ = cyclicAutocorr (cyclicRev x3) τ) ∧
      skew3 x3 1 = 2 ∧
      skew3 (cyclicRev x3) 1 = -2 := by
  intro x4 x3
  have hPow : ∀ k : Fin 4, power4 x4 k = power4 (cyclicRev x4) k := by decide
  have hAut4 : ∀ τ : Fin 4, cyclicAutocorr x4 τ = cyclicAutocorr (cyclicRev x4) τ := by decide
  have hB1 : (bispectrum4 x4 1 1).im = 4 := by decide
  have hB2 : (bispectrum4 (cyclicRev x4) 1 1).im = -4 := by decide
  have hBne : (bispectrum4 x4 1 1).im ≠ (bispectrum4 (cyclicRev x4) 1 1).im := by decide
  have hS1 : skew3 x4 1 = 2 := by decide
  have hS2 : skew3 (cyclicRev x4) 1 = -2 := by decide
  have hNoShift : ¬ ∃ s : Fin 4, ∀ t : Fin 4, cyclicRev x4 t = cyclicShift s x4 t := by
    intro hRev
    have hZero := skew3_zero_of_shift_reversible x4 1 hRev
    omega
  have hAut3 : ∀ τ : Fin 3, cyclicAutocorr x3 τ = cyclicAutocorr (cyclicRev x3) τ := by decide
  have hS3_1 : skew3 x3 1 = 2 := by decide
  have hS3_2 : skew3 (cyclicRev x3) 1 = -2 := by decide
  exact ⟨hPow, hAut4, hB1, hB2, hBne, hS1, hS2, hNoShift, hAut3, hS3_1, hS3_2⟩

/-! ## Bridge F: Arbitrary-Depth Holographic Error-Correction Bulk Dimension (`RT 2^L` Min-Cut Hierarchy) -/

/-- Exact binary boundary mask on a ternary holographic tree of bulk depth `L` (`3^L` boundary leaves). -/
inductive HoloMask : Nat → Type
  | leaf (b : Bool) : HoloMask 0
  | node {L : Nat} (b0 b1 b2 : HoloMask L) : HoloMask (L + 1)

/-- Total boundary leaves `3^L` at holographic depth `L`. -/
def holoLeaves : {L : Nat} → HoloMask L → Nat
  | 0, .leaf _ => 1
  | _ + 1, .node a b c => holoLeaves a + holoLeaves b + holoLeaves c

/-- Number of un-erased (`true`) boundary leaves in mask `t`. -/
def holoKeep : {L : Nat} → HoloMask L → Nat
  | 0, .leaf b => if b then 1 else 0
  | _ + 1, .node a b c => holoKeep a + holoKeep b + holoKeep c

/-- Complementary boundary mask flipping every physical shard. -/
def holoCompl : {L : Nat} → HoloMask L → HoloMask L
  | 0, .leaf b => .leaf (!b)
  | _ + 1, .node a b c => .node (holoCompl a) (holoCompl b) (holoCompl c)

/-- Number of erased (`false`) boundary leaves in mask `t`. -/
def holoErase {L : Nat} (t : HoloMask L) : Nat :=
  holoKeep (holoCompl t)

/-- Bulk entanglement-wedge reconstructibility (`>= 2` of `3` surviving sub-branches recursively). -/
def holoInWedge : {L : Nat} → HoloMask L → Bool
  | 0, .leaf b => b
  | _ + 1, .node a b c =>
    match holoInWedge a, holoInWedge b, holoInWedge c with
    | true, true, _ => true
    | true, _, true => true
    | _, true, true => true
    | _, _, _ => false

/-- Pointwise inclusion partial order `t1 ⊆ t2` on boundary masks of depth `L`. -/
def holoLe : {L : Nat} → HoloMask L → HoloMask L → Prop
  | 0, .leaf b1, .leaf b2 => b1 = true → b2 = true
  | _ + 1, .node a1 b1 c1, .node a2 b2 c2 => holoLe a1 a2 ∧ holoLe b1 b2 ∧ holoLe c1 c2

/-- Completely erased depth-`L` subtree (`0` surviving boundary shards). -/
def holoAllFalse : (L : Nat) → HoloMask L
  | 0 => .leaf false
  | L + 1 => .node (holoAllFalse L) (holoAllFalse L) (holoAllFalse L)

/-- Canonical Ryu-Takayanagi minimum-cut surviving mask of size `2^L` (`2/3` recursion). -/
def rtMinCutMask : (L : Nat) → HoloMask L
  | 0 => .leaf true
  | L + 1 => .node (rtMinCutMask L) (rtMinCutMask L) (holoAllFalse L)

/-- Same-cardinality (`2^L`) boundary mask concentrated in a single sub-branch (`1/3`, outside wedge). -/
def subBranchOnlyMask (L : Nat) : HoloMask (L + 1) :=
  .node (rtMinCutMask L) (holoAllFalse L) (holoAllFalse L)

private theorem holoLeaves_eq_pow3_aux : ∀ {L : Nat} (t : HoloMask L), holoLeaves t = 3 ^ L
  | 0, .leaf _ => rfl
  | L + 1, .node a b c => by
    simp only [holoLeaves]
    rw [holoLeaves_eq_pow3_aux a, holoLeaves_eq_pow3_aux b, holoLeaves_eq_pow3_aux c, Nat.pow_succ 3 L]
    omega

private theorem holoKeep_add_erase_aux :
    ∀ {L : Nat} (t : HoloMask L), holoKeep t + holoErase t = 3 ^ L
  | 0, .leaf b => by
    unfold holoErase
    cases b <;> decide
  | L + 1, .node a b c => by
    unfold holoErase
    simp only [holoCompl, holoKeep]
    have iha := holoKeep_add_erase_aux a
    have ihb := holoKeep_add_erase_aux b
    have ihc := holoKeep_add_erase_aux c
    unfold holoErase at iha ihb ihc
    rw [Nat.pow_succ 3 L]
    omega

/-- 37. Every depth-`L` holographic mask covers exactly `3^L` physical boundary shards (`keep + erase = 3^L`). -/
theorem holo_leaves_eq_pow3 : ∀ {L : Nat} (t : HoloMask L),
    holoLeaves t = 3 ^ L ∧ holoKeep t + holoErase t = 3 ^ L :=
  fun t => ⟨holoLeaves_eq_pow3_aux t, holoKeep_add_erase_aux t⟩

private theorem holoInWedge_compl_aux :
    ∀ {L : Nat} (t : HoloMask L), holoInWedge (holoCompl t) = !holoInWedge t
  | 0, .leaf b => by
    cases b <;> rfl
  | _ + 1, .node a b c => by
    simp only [holoCompl, holoInWedge, holoInWedge_compl_aux a, holoInWedge_compl_aux b,
      holoInWedge_compl_aux c]
    cases holoInWedge a <;> cases holoInWedge b <;> cases holoInWedge c <;> rfl

/-- 38. Exact Entanglement-Wedge Complementarity & No-Cloning: `B` recovers bulk iff `B^c` fails. -/
theorem holo_wedge_self_dual_no_cloning : ∀ {L : Nat} (t : HoloMask L),
    holoInWedge (holoCompl t) = !holoInWedge t ∧
      ¬ (holoInWedge t = true ∧ holoInWedge (holoCompl t) = true) := by
  intro L t
  have hC := holoInWedge_compl_aux t
  refine ⟨hC, ?_⟩
  rw [hC]
  cases holoInWedge t <;> simp

/-- 39. Entanglement-Wedge Subregion Duality Monotonicity: enlarging boundary support preserves bulk recovery. -/
theorem holo_wedge_monotone : ∀ {L : Nat} {t1 t2 : HoloMask L},
    holoLe t1 t2 → holoInWedge t1 = true → holoInWedge t2 = true
  | 0, .leaf b1, .leaf b2, hLe, hIn => hLe hIn
  | _ + 1, .node a1 b1 c1, .node a2 b2 c2, hLe, hIn => by
    simp only [holoLe] at hLe
    rcases hLe with ⟨ha, hb, hc⟩
    simp only [holoInWedge] at hIn ⊢
    cases ha1 : holoInWedge a1 <;> cases hb1 : holoInWedge b1 <;> cases hc1 : holoInWedge c1 <;>
      simp only [ha1, hb1, hc1] at hIn
    · contradiction
    · contradiction
    · contradiction
    · have hb2 := holo_wedge_monotone hb hb1
      have hc2 := holo_wedge_monotone hc hc1
      cases holoInWedge a2 <;> simp [hb2, hc2]
    · contradiction
    · have ha2 := holo_wedge_monotone ha ha1
      have hc2 := holo_wedge_monotone hc hc1
      cases holoInWedge b2 <;> simp [ha2, hc2]
    · have ha2 := holo_wedge_monotone ha ha1
      have hb2 := holo_wedge_monotone hb hb1
      simp [ha2, hb2]
    · have ha2 := holo_wedge_monotone ha ha1
      have hb2 := holo_wedge_monotone hb hb1
      simp [ha2, hb2]

private theorem holoKeep_ge_pow2_aux :
    ∀ {L : Nat} (t : HoloMask L), holoInWedge t = true → 2 ^ L ≤ holoKeep t
  | 0, .leaf b, hIn => by
    cases b
    · contradiction
    · decide
  | L + 1, .node a b c, hIn => by
    simp only [holoKeep]
    simp only [holoInWedge] at hIn
    rw [Nat.pow_succ 2 L]
    cases ha : holoInWedge a <;> cases hb : holoInWedge b <;> cases hc : holoInWedge c <;>
      simp only [ha, hb, hc] at hIn
    · contradiction
    · contradiction
    · contradiction
    · have hbK := holoKeep_ge_pow2_aux b hb
      have hcK := holoKeep_ge_pow2_aux c hc
      omega
    · contradiction
    · have haK := holoKeep_ge_pow2_aux a ha
      have hcK := holoKeep_ge_pow2_aux c hc
      omega
    · have haK := holoKeep_ge_pow2_aux a ha
      have hbK := holoKeep_ge_pow2_aux b hb
      omega
    · have haK := holoKeep_ge_pow2_aux a ha
      have hbK := holoKeep_ge_pow2_aux b hb
      omega

/-- 40. Ryu-Takayanagi Depth Horizon: bulk reconstruction at depth `L` requires `≥ 2^L` surviving shards. -/
theorem holo_depth_horizon_lower_bound : ∀ {L : Nat} (t : HoloMask L),
    (holoInWedge t = true → 2 ^ L ≤ holoKeep t) ∧
      (holoKeep t < 2 ^ L → holoInWedge t = false) := by
  intro L t
  have hGe := holoKeep_ge_pow2_aux t
  refine ⟨hGe, ?_⟩
  intro hLt
  cases hW : holoInWedge t
  · rfl
  · have hK := hGe hW
    omega

/-- 41. Depth-Indexed Erasure Recovery Guarantee: any erasure pattern strictly below `2^L` recovers bulk. -/
theorem holo_depth_erasure_recovery_guarantee {L : Nat} (t : HoloMask L)
    (hEr : holoErase t < 2 ^ L) :
    holoInWedge t = true := by
  cases hW : holoInWedge t
  · have hComp := (holo_wedge_self_dual_no_cloning t).1
    rw [hW] at hComp
    have hGe := (holo_depth_horizon_lower_bound (holoCompl t)).1 hComp
    change 2 ^ L ≤ holoErase t at hGe
    omega
  · rfl

private theorem holoKeep_allFalse (L : Nat) : holoKeep (holoAllFalse L) = 0 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [holoAllFalse, holoKeep, ih]

private theorem holoInWedge_allFalse (L : Nat) : holoInWedge (holoAllFalse L) = false := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [holoAllFalse, holoInWedge, ih]

private theorem holoKeep_rtMinCut (L : Nat) : holoKeep (rtMinCutMask L) = 2 ^ L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [rtMinCutMask, holoKeep, ih, holoKeep_allFalse, Nat.pow_succ 2 L]
    omega

private theorem holoInWedge_rtMinCut (L : Nat) : holoInWedge (rtMinCutMask L) = true := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [rtMinCutMask, holoInWedge, ih, holoInWedge_allFalse]

/-- 42. Exact RT Min-Cut Sharpness (`2^L`) and Depth-Capacity Hierarchy (`L1 < L2 => 2^L1 < 2^L2`),
        contrasting a reconstructible RT-minimal `2^L` set with an equal-size non-reconstructible subset. -/
theorem holo_rt_mincut_sharp_and_depth_separation (L : Nat) :
    holoLeaves (rtMinCutMask L) = 3 ^ L ∧
      holoKeep (rtMinCutMask L) = 2 ^ L ∧
      holoInWedge (rtMinCutMask L) = true ∧
      holoKeep (subBranchOnlyMask L) = 2 ^ L ∧
      holoInWedge (subBranchOnlyMask L) = false ∧
      (∀ L1 L2 : Nat, L1 < L2 → 2 ^ L1 < 2 ^ L2) := by
  refine ⟨(holo_leaves_eq_pow3 (rtMinCutMask L)).1, holoKeep_rtMinCut L, holoInWedge_rtMinCut L, ?_, ?_, ?_⟩
  · simp only [subBranchOnlyMask, holoKeep, holoKeep_rtMinCut, holoKeep_allFalse]
    omega
  · simp only [subBranchOnlyMask, holoInWedge, holoInWedge_rtMinCut, holoInWedge_allFalse]
  · intro L1 L2 hLt
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hLt

end Math.AdditiveSpectrum
