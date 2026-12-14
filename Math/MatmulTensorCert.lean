/-
  Math.MatmulTensorCert — Pure-Init Lean 4.36.0 Matrix Multiplication Tensor Certificates
  =======================================================================================
  Pure-`Init` Lean 4.36.0 (zero placeholders, zero axioms, zero Mathlib, zero native_decide).
  Standalone with zero local `Math.*` imports.

  Certifies exact Z-bilinear tensor decompositions discovered by bit-packed `F_2` flip-graph
  inversion + Adelic Hensel lifting (`F_2 -> Z/2^k Z -> Z`, height `max|c| = 1`):
    1. `<2, 2, 2>` rank 7  (Strassen optimal): all 64 basis tensor entries exact over `Z`.
    2. `<2, 3, 3>` rank 15 (Hopcroft-Kerr optimal): all 324 basis tensor entries exact over `Z`.
    3. `<3, 3, 3>` rank 23 (Laderman Z-frontier): all 729 basis tensor entries exact over `Z`.
-/

namespace Math.MatmulTensorCert

/-! ## Section 0: Fast Verified Power-of-2 Quantifier Combinator -/

def forallPow2 (p : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => p lo
  | d + 1, lo => forallPow2 p d lo && forallPow2 p d (lo + 2 ^ d)

theorem forallPow2_sound (p : Nat → Bool) :
    ∀ d lo : Nat, forallPow2 p d lo = true →
      ∀ k : Nat, lo ≤ k → k < lo + 2 ^ d → p k = true
  | 0, lo, h, k, hlo, hhi => by
    have hk : k = lo := by omega
    subst hk
    exact h
  | d + 1, lo, h, k, hlo, hhi => by
    unfold forallPow2 at h
    rw [Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by
      rw [Nat.pow_succ]; omega
    by_cases hmid : k < lo + 2 ^ d
    · exact forallPow2_sound p d lo h.1 k hlo hmid
    · have hlo2 : lo + 2 ^ d ≤ k := by omega
      have hhi2 : k < lo + 2 ^ d + 2 ^ d := by omega
      exact forallPow2_sound p d (lo + 2 ^ d) h.2 k hlo2 hhi2

/-! ## Section 1: Exact Z-Tensor Specification & Evaluator -/

def matmulTarget (n p a b c : Nat) : Int :=
  if a / n == c / p && a % n == b / p && b % p == c % p then 1 else 0

def evalTensor (us vs ws : List (List Int)) (a b c : Nat) : Int :=
  match us, vs, ws with
  | u :: ur, v :: vr, w :: wr =>
    let ua := u.getD a 0
    let vb := v.getD b 0
    let contrib := if ua == 0 || vb == 0 then 0 else ua * vb * w.getD c 0
    contrib + evalTensor ur vr wr a b c
  | _, _, _ => 0

def allIntBound (bound : Int) (xs : List (List Int)) : Bool :=
  xs.all (fun row => row.all (fun v => decide (-bound ≤ v ∧ v ≤ bound)))

theorem allIntBound_sound (bound : Int) :
    ∀ xs : List (List Int), allIntBound bound xs = true →
      ∀ row ∈ xs, ∀ v ∈ row, -bound ≤ v ∧ v ≤ bound := by
  intro xs h row hrow v hv
  unfold allIntBound at h
  rw [List.all_eq_true] at h
  have hr := h row hrow
  rw [List.all_eq_true] at hr
  exact of_decide_eq_true (hr v hv)

private theorem checkTensor3D_sound
    (m n p d : Nat) (us vs ws : List (List Int))
    (hBound : (m * n) * (n * p) * (m * p) ≤ 2 ^ d)
    (hAll : forallPow2 (fun idx =>
      let nb := n * p
      let nc := m * p
      let a := idx / (nb * nc)
      let rem := idx % (nb * nc)
      let b := rem / nc
      let c := rem % nc
      if idx < (m * n) * (nb * nc) then
        decide (evalTensor us vs ws a b c = matmulTarget n p a b c)
      else true) d 0 = true) :
    ∀ a b c : Nat, a < m * n → b < n * p → c < m * p →
      evalTensor us vs ws a b c = matmulTarget n p a b c := by
  intro a b c ha hb hc
  let nb := n * p
  let nc := m * p
  let idx := a * (nb * nc) + (b * nc + c)
  have hnb_pos : 0 < nb := Nat.zero_lt_of_lt hb
  have hnc_pos : 0 < nc := Nat.zero_lt_of_lt hc
  have hbc_lt : b * nc + c < nb * nc := by
    have h1 : b + 1 ≤ nb := hb
    calc b * nc + c < b * nc + nc := Nat.add_lt_add_left hc (b * nc)
      _ = (b + 1) * nc := by rw [Nat.succ_mul]
      _ ≤ nb * nc := Nat.mul_le_mul_right nc h1
  have hidx_lt : idx < (m * n) * (nb * nc) := by
    have h1 : a + 1 ≤ m * n := ha
    calc a * (nb * nc) + (b * nc + c)
        < a * (nb * nc) + nb * nc := Nat.add_lt_add_left hbc_lt (a * (nb * nc))
      _ = (a + 1) * (nb * nc) := by rw [Nat.succ_mul]
      _ ≤ (m * n) * (nb * nc) := Nat.mul_le_mul_right (nb * nc) h1
  have hidx_pow : idx < 0 + 2 ^ d := by
    have hmul : (m * n) * (nb * nc) = (m * n) * (n * p) * (m * p) := by
      dsimp [nb, nc]; rw [← Nat.mul_assoc]
    omega
  have hp := forallPow2_sound _ d 0 hAll idx (Nat.zero_le idx) hidx_pow
  dsimp only at hp
  have hcond : (idx < m * n * (n * p * (m * p))) := hidx_lt
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hp
  have ha_eq : idx / (nb * nc) = a := by
    dsimp [idx]
    rw [Nat.add_comm, Nat.mul_comm a (nb * nc)]
    rw [Nat.add_mul_div_left _ _ (Nat.mul_pos hnb_pos hnc_pos)]
    rw [Nat.div_eq_of_lt hbc_lt, Nat.zero_add]
  have hrem_eq : idx % (nb * nc) = b * nc + c := by
    dsimp [idx]
    rw [Nat.add_comm, Nat.mul_comm a (nb * nc)]
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hbc_lt
  have hb_eq : (idx % (nb * nc)) / nc = b := by
    rw [hrem_eq, Nat.add_comm, Nat.mul_comm b nc]
    rw [Nat.add_mul_div_left _ _ hnc_pos]
    rw [Nat.div_eq_of_lt hc, Nat.zero_add]
  have hc_eq : (idx % (nb * nc)) % nc = c := by
    rw [hrem_eq, Nat.add_comm, Nat.mul_comm b nc]
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hc
  rw [ha_eq, hb_eq, hc_eq] at hp
  exact of_decide_eq_true hp

/-! ## Section 2: `<2, 2, 2>` Rank-7 Z-Lifted Strassen Witness -/

def u222 : List (List Int) := [
  [0, 0, 0, -1],
  [1, 0, 0, 0],
  [0, 1, 0, 0],
  [0, 0, 1, -1],
  [-1, 1, 1, -1],
  [1, 0, -1, 1],
  [-1, 0, 1, 0]
]
def v222 : List (List Int) := [
  [1, 0, 1, 0],
  [0, 1, 0, 0],
  [0, 0, 0, 1],
  [1, 0, 0, 0],
  [0, 0, 1, 1],
  [1, 0, 1, 1],
  [1, 1, 1, 1]
]
def w222 : List (List Int) := [
  [0, 0, -1, 1],
  [0, 1, 0, 1],
  [-1, 1, 0, 0],
  [1, 0, 1, 0],
  [1, 0, 0, 0],
  [1, 0, 0, 1],
  [0, 0, 0, 1]
]

theorem matmul_2x2x2_r7_len :
    u222.length = 7 ∧ v222.length = 7 ∧ w222.length = 7 := by decide

theorem matmul_2x2x2_r7_height_one :
    (∀ row ∈ u222, ∀ x ∈ row, -1 ≤ x ∧ x ≤ 1) ∧
    (∀ row ∈ v222, ∀ x ∈ row, -1 ≤ x ∧ x ≤ 1) ∧
    (∀ row ∈ w222, ∀ x ∈ row, -1 ≤ x ∧ x ≤ 1) :=
  ⟨allIntBound_sound 1 u222 (by decide),
   allIntBound_sound 1 v222 (by decide),
   allIntBound_sound 1 w222 (by decide)⟩

theorem matmul_2x2x2_r7_exact :
    ∀ a b c : Nat, a < 4 → b < 4 → c < 4 →
      evalTensor u222 v222 w222 a b c = matmulTarget 2 2 a b c :=
  checkTensor3D_sound 2 2 2 6 u222 v222 w222 (by decide) (by decide)

/-! ## Section 3: `<2, 3, 3>` Rank-15 Z-Lifted Hopcroft-Kerr Witness -/

def u233 : List (List Int) := [
  [-1, 1, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, 1],
  [-1, 0, 1, 1, 0, -1],
  [-1, 1, 0, 1, -1, 0],
  [0, 0, 0, 1, 0, 0],
  [0, 1, 0, 0, -1, 0],
  [0, 0, -1, -1, 0, 1],
  [1, -1, 0, -1, 0, 1],
  [0, 0, 1, 0, 0, -1],
  [0, 0, 0, -1, 0, 1],
  [1, -1, 0, 0, 1, 0],
  [0, -1, 1, 0, 0, 0],
  [0, 0, 0, 0, 1, 0],
  [0, 0, -1, 0, 0, 0]
]
def v233 : List (List Int) := [
  [0, 0, 0, 1, 0, 0, 0, 1, 0],
  [1, 0, 0, 1, 0, 0, 0, 1, 0],
  [0, 0, 0, -1, 0, 1, 0, 0, 0],
  [1, 0, -1, 1, 0, -1, 0, 1, 0],
  [0, 1, 0, 1, 0, -1, 0, 1, 0],
  [0, -1, 1, -1, 0, 1, 0, -1, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 0],
  [-1, 0, 1, -1, 0, 1, 0, -1, 1],
  [0, 0, 0, 1, 0, -1, 0, 1, 0],
  [-1, 0, 1, -1, 0, 1, -1, 0, 1],
  [0, 0, 0, -1, 0, 1, 0, -1, 1],
  [0, 1, 0, 1, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, -1, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, -1, 1, 0]
]
def w233 : List (List Int) := [
  [1, 1, 1, 1, 1, 1],
  [1, 0, 1, 0, 0, 0],
  [0, 0, 0, 1, 1, 0],
  [0, 0, 1, 0, 0, 0],
  [0, 0, 0, 1, 1, 1],
  [0, 0, 0, 1, 0, 1],
  [0, 1, 0, 0, 0, 0],
  [0, 0, -1, 1, 0, 0],
  [0, 0, 1, 1, 1, 1],
  [0, 0, 0, 1, 0, 0],
  [0, 0, 1, 0, 0, 1],
  [0, 1, 0, 1, 1, 1],
  [1, 1, 0, 0, 0, 0],
  [0, 1, 0, 0, 1, 0],
  [1, 0, 0, 1, 0, 0]
]

theorem matmul_2x3x3_r15_len :
    u233.length = 15 ∧ v233.length = 15 ∧ w233.length = 15 := by decide

theorem matmul_2x3x3_r15_height_one :
    (∀ row ∈ u233, ∀ x ∈ row, -1 ≤ x ∧ x ≤ 1) ∧
    (∀ row ∈ v233, ∀ x ∈ row, -1 ≤ x ∧ x ≤ 1) ∧
    (∀ row ∈ w233, ∀ x ∈ row, -1 ≤ x ∧ x ≤ 1) :=
  ⟨allIntBound_sound 1 u233 (by decide),
   allIntBound_sound 1 v233 (by decide),
   allIntBound_sound 1 w233 (by decide)⟩

theorem matmul_2x3x3_r15_exact :
    ∀ a b c : Nat, a < 6 → b < 9 → c < 6 →
      evalTensor u233 v233 w233 a b c = matmulTarget 3 3 a b c :=
  checkTensor3D_sound 2 3 3 9 u233 v233 w233 (by decide) (by decide)

/-! ## Section 4: `<3, 3, 3>` Rank-23 Z-Lifted Laderman Witness -/

def u333 : List (List Int) := [
  [0, 1, 0, 0, 1, 0, 0, 0, 0],
  [0, -1, 0, 0, -1, 0, 0, 1, 0],
  [0, 1, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 1, -1, 1, -1, 1],
  [0, 0, 0, 0, 1, 0, 0, -1, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, -1, 1, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, -1, 1, 0, 0, 0],
  [1, -1, 1, 1, -1, 1, -1, 1, -1],
  [0, 1, -1, 1, 1, -1, 0, -1, 1],
  [0, -1, 1, 0, -1, 1, -1, 1, -1],
  [1, -1, 1, 1, -1, 1, -1, 1, -1],
  [0, -1, 0, -1, -1, -1, 0, 1, 0],
  [0, 0, 0, 1, -1, 0, -1, 1, 0],
  [0, 1, 0, 0, 1, 0, 1, -1, 0],
  [0, -1, 0, -1, 0, -1, 0, 0, 0],
  [0, -1, 0, -1, -1, 0, 0, 1, 0],
  [-1, 1, 0, -1, 1, 0, 1, -1, 0],
  [0, 1, 0, 0, 1, 0, 0, -1, 0],
  [0, 0, 0, 1, -1, 1, 0, 0, 0],
  [0, -1, 0, 0, -1, 0, -1, 1, -1],
  [-1, 0, 0, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 1, 0, 0, 0, 0]
]
def v333 : List (List Int) := [
  [0, 0, 0, -1, 1, 1, 0, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 0, 0],
  [1, 1, 0, 0, 0, 1, -1, -1, 1],
  [0, 0, 0, 0, 0, 0, 0, 1, 0],
  [1, 1, 0, 0, 1, 1, -1, 0, 1],
  [0, 0, 1, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, -1, 1],
  [0, 0, 0, -1, 0, 1, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 1, 0, 0],
  [1, 0, -1, 0, 0, 0, -1, 0, 1],
  [1, 0, -1, 0, 0, 0, -1, 1, 0],
  [-1, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 1, -1, 0, 1],
  [-1, -1, 0, 0, 0, 0, 1, 1, 0],
  [0, -1, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, -1, 0, 1, 0, -1, 1],
  [1, 0, 0, 0, 0, 1, -1, 0, 1],
  [-1, 0, 0, 0, 0, 0, 1, 0, 0],
  [-1, 1, 0, -1, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, -1, 1, 0],
  [-1, -1, 1, 0, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 1]
]
def w333 : List (List Int) := [
  [0, 0, 0, 0, 1, 0, 0, 1, 0],
  [-1, -1, 0, 1, 1, 0, 1, 1, 0],
  [1, -1, 1, 0, 1, 0, 1, 0, 1],
  [1, 1, 1, 0, 0, 0, 1, 1, 1],
  [0, -1, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 1, 0, 0, 1],
  [0, 0, 1, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 1, 1, 0, 1, 1, 0],
  [1, 1, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 1, 1, 0, 0, 0, 0, 0, 1],
  [0, 1, 1, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 1, 0, 0, 0, 0, 0],
  [1, 0, 1, 0, 0, 0, 1, 0, 1],
  [1, 0, 1, 0, 0, 0, 1, -1, 1],
  [1, 0, 0, 0, 1, 0, 1, 1, 0],
  [1, -1, 0, -1, 1, 0, 0, 0, 1],
  [1, 0, 1, 0, 0, 0, 0, 0, 0],
  [-1, 0, 0, 1, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 1],
  [1, 0, 0, 0, 0, 0, 1, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 1, 1, 0, 1]
]

theorem matmul_3x3x3_r23_len :
    u333.length = 23 ∧ v333.length = 23 ∧ w333.length = 23 := by decide

theorem matmul_3x3x3_r23_height_one :
    (∀ row ∈ u333, ∀ x ∈ row, -1 ≤ x ∧ x ≤ 1) ∧
    (∀ row ∈ v333, ∀ x ∈ row, -1 ≤ x ∧ x ≤ 1) ∧
    (∀ row ∈ w333, ∀ x ∈ row, -1 ≤ x ∧ x ≤ 1) :=
  ⟨allIntBound_sound 1 u333 (by decide),
   allIntBound_sound 1 v333 (by decide),
   allIntBound_sound 1 w333 (by decide)⟩

theorem matmul_3x3x3_r23_exact :
    ∀ a b c : Nat, a < 9 → b < 9 → c < 9 →
      evalTensor u333 v333 w333 a b c = matmulTarget 3 3 a b c :=
  checkTensor3D_sound 3 3 3 10 u333 v333 w333 (by decide) (by decide)

end Math.MatmulTensorCert
