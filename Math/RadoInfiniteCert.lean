/-
  Math.RadoInfiniteCert — Universal Pure-Init Proof Closing `mined-rado3-2-2-1`
  ===============================================================================
  Pure-`Init` Lean 4.36.0 (zero placeholders, zero axioms, zero Mathlib, zero native reduction).
  Certifies universally that `R_3(2x + 2y = z) = infinity` via the explicit 3-coloring
  `radoColor n = Nat.log2 n % 3`, proving that for ALL positive integers `x, y, z >= 1`
  with `2 * x + 2 * y = z`, `{x, y, z}` is never monochromatic.
-/

namespace Math.RadoInfiniteCert

/-- Explicit 3-coloring witnessing `R_3(2x + 2y = z) = infinity`. -/
def radoColor (n : Nat) : Nat := Nat.log2 n % 3

/-- Every integer receives a valid color in `{0, 1, 2}`. -/
theorem radoColor_lt_three (n : Nat) : radoColor n < 3 :=
  Nat.mod_lt _ (by decide)

private theorem pow2_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private theorem log2_add_bounds (m s : Nat) (hm : 1 ≤ m) (hs : 1 ≤ s) (hsm : s ≤ m) :
    Nat.log2 (2 * m + 2 * s) = Nat.log2 m + 1 ∨
    Nat.log2 (2 * m + 2 * s) = Nat.log2 m + 2 := by
  let k := Nat.log2 m
  let z := 2 * m + 2 * s
  let j := Nat.log2 z
  have hm0 : m ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hmk_lo : 2 ^ k ≤ m := Nat.log2_self_le hm0
  have hmk_hi : m < 2 ^ (k + 1) := Nat.lt_log2_self
  have hzj_lo : 2 ^ j ≤ z := Nat.log2_self_le hz0
  have hzj_hi : z < 2 ^ (j + 1) := Nat.lt_log2_self
  have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hpow3 : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by
    rw [Nat.pow_succ, Nat.pow_succ]; omega
  have hz_gt : 2 ^ (k + 1) < z := by omega
  have hz_lt : z < 2 ^ (k + 3) := by omega
  have hj_lo : k + 1 ≤ j := by
    by_cases hlt : k + 1 ≤ j
    · exact hlt
    · have hle : j + 1 ≤ k + 1 := by omega
      have hpow := pow2_mono hle
      omega
  have hj_hi : j ≤ k + 2 := by
    by_cases hlt : j ≤ k + 2
    · exact hlt
    · have hle : k + 3 ≤ j := by omega
      have hpow := pow2_mono hle
      omega
  change j = k + 1 ∨ j = k + 2
  omega

/-- Universal obstruction: for ALL positive `x, y, z >= 1`, `2*x + 2*y = z` cannot be monochromatic. -/
theorem rado221_no_mono (x y z : Nat)
    (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (heq : 2 * x + 2 * y = z) :
    ¬ (radoColor x = radoColor y ∧ radoColor y = radoColor z) := by
  intro ⟨hxy, hyz⟩
  have hz0 : z ≠ 0 := Nat.ne_of_gt hz
  have _ : 0 < z := Nat.pos_of_ne_zero hz0
  by_cases hle : y ≤ x
  · have hb := log2_add_bounds x y hx hy hle
    have hzx : z = 2 * x + 2 * y := heq.symm
    have hxz : radoColor x = radoColor z := hxy.trans hyz
    unfold radoColor at hxz
    rw [hzx] at hxz
    rcases hb with h1 | h2
    · rw [h1] at hxz; omega
    · rw [h2] at hxz; omega
  · have hle' : x ≤ y := by omega
    have hb := log2_add_bounds y x hy hx hle'
    have hzy : z = 2 * y + 2 * x := by omega
    unfold radoColor at hyz
    rw [hzy] at hyz
    rcases hb with h1 | h2
    · rw [h1] at hyz; omega
    · rw [h2] at hyz; omega

/-- Universal closure of `mined-rado3-2-2-1`: `R_3(2x + 2y = z) = infinity`. -/
theorem rado3_2_2_1_infinite :
    ∃ c : Nat → Nat,
      (∀ n : Nat, c n < 3) ∧
      (∀ x y z : Nat, 1 ≤ x → 1 ≤ y → 1 ≤ z → 2 * x + 2 * y = z →
        ¬ (c x = c y ∧ c y = c z)) :=
  ⟨radoColor, radoColor_lt_three, rado221_no_mono⟩

end Math.RadoInfiniteCert
