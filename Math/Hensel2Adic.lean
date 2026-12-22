/-!
  Math.Hensel2Adic
  ================
  Pure-`Init` formalization of MATH's 2-adic Newton/Hensel inverse over `BitVec 16`,
  odd-inverse uniqueness mod `2^16`, affine-16 parameter recovery, and 2-adic
  XOR-mask lifting (matching `src/math_hensel_ring0.c`: `math_hensel_inv16`,
  `math_probe_affine16_words`, `math_verify_affine16_words`, and
  `math_synthesize_xor_mask_2adic`).
-/

namespace Math.Hensel2Adic

/-- Local `n`-fold function iteration helper. -/
def iterateN {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterateN f n (f x)

/-- One Newton/Hensel refinement step for computing the multiplicative inverse of `x`
    modulo `2^16`: `inv ↦ inv * (2 - x * inv)`. -/
def henselStep16 (x inv : BitVec 16) : BitVec 16 :=
  inv * (2#16 - x * inv)

/-- 4-step 2-adic Newton/Hensel inverse matching `math_hensel_inv16` in `src/math_hensel_ring0.c`. -/
def henselInv16 (x : BitVec 16) : BitVec 16 :=
  let i1 := henselStep16 x x
  let i2 := henselStep16 x i1
  let i3 := henselStep16 x i2
  henselStep16 x i3

/-- Equivalence between `henselInv16` and iterating `henselStep16 x` exactly 4 times. -/
theorem henselInv16_eq_iterate (x : BitVec 16) :
    henselInv16 x = iterateN (henselStep16 x) 4 x := by
  rfl

private theorem step_mod65536 (p : Nat) (hp : p < 65536) :
    (65536 - (p * ((65536 - p + 2) % 65536)) % 65536 + 1) % 65536 =
      (((65536 - p + 1) % 65536) * ((65536 - p + 1) % 65536)) % 65536 := by
  have hz : (1 - (p : Int) * (2 - (p : Int))) = (1 - (p : Int)) * (1 - (p : Int)) := by
    rw [Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_one]
    omega
  have h1 : (((65536 - p + 2) % 65536 : Nat) : Int) = (2 - (p : Int)) % 65536 := by omega
  have h2 : (((p * ((65536 - p + 2) % 65536)) % 65536 : Nat) : Int) =
      ((p : Int) * (2 - (p : Int))) % 65536 := by
    calc
      (((p * ((65536 - p + 2) % 65536)) % 65536 : Nat) : Int)
          = ((p : Int) * (((65536 - p + 2) % 65536 : Nat) : Int)) % 65536 := by
              rw [Int.natCast_emod, Int.natCast_mul]
              rfl
      _ = ((p : Int) * ((2 - (p : Int)) % 65536)) % 65536 := by rw [h1]
      _ = (((p : Int) % 65536) * (((2 - (p : Int)) % 65536) % 65536)) % 65536 := by
              rw [Int.mul_emod]
      _ = (((p : Int) % 65536) * ((2 - (p : Int)) % 65536)) % 65536 := by
              rw [Int.emod_emod]
      _ = ((p : Int) * (2 - (p : Int))) % 65536 := by rw [← Int.mul_emod]
  have hl : (((65536 - (p * ((65536 - p + 2) % 65536)) % 65536 + 1) % 65536 : Nat) : Int) =
      (1 - (p : Int) * (2 - (p : Int))) % 65536 := by
    have hsub : (((65536 - (p * ((65536 - p + 2) % 65536)) % 65536 + 1) % 65536 : Nat) : Int) =
        (1 - (((p * ((65536 - p + 2) % 65536)) % 65536 : Nat) : Int)) % 65536 := by
      omega
    rw [hsub, h2, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
  have h3 : (((65536 - p + 1) % 65536 : Nat) : Int) = (1 - (p : Int)) % 65536 := by omega
  have hr : (((((65536 - p + 1) % 65536) * ((65536 - p + 1) % 65536)) % 65536 : Nat) : Int) =
      ((1 - (p : Int)) * (1 - (p : Int))) % 65536 := by
    calc
      (((((65536 - p + 1) % 65536) * ((65536 - p + 1) % 65536)) % 65536 : Nat) : Int)
          = ((((65536 - p + 1) % 65536 : Nat) : Int) *
              (((65536 - p + 1) % 65536 : Nat) : Int)) % 65536 := by
              rw [Int.natCast_emod, Int.natCast_mul]
              rfl
      _ = (((1 - (p : Int)) % 65536) * ((1 - (p : Int)) % 65536)) % 65536 := by rw [h3]
      _ = ((1 - (p : Int)) * (1 - (p : Int))) % 65536 := by rw [← Int.mul_emod]
  exact Int.ofNat.inj (hl.trans ((congrArg (· % 65536) hz).trans hr.symm))

/-- Exact quadratic-residual identity in `BitVec 16`:
    `1 - x * (inv * (2 - x * inv)) = (1 - x * inv)^2`. -/
theorem henselStep16_residual_sq (x inv : BitVec 16) :
    1#16 - x * henselStep16 x inv = (1#16 - x * inv) * (1#16 - x * inv) := by
  unfold henselStep16
  rw [← BitVec.mul_assoc]
  generalize x * inv = p
  have hp : p.toNat < 65536 := p.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
  exact step_mod65536 p.toNat hp

private theorem odd_of_and_one (x : BitVec 16) (hodd : x &&& 1#16 = 1#16) :
    x.toNat % 2 = 1 := by
  have h := congrArg BitVec.toNat hodd
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at h
  change x.toNat &&& 1 = 1 at h
  rw [Nat.and_one_is_mod] at h
  exact h

private theorem two_dvd_one_sub_sq (x : BitVec 16) (hodd : x &&& 1#16 = 1#16) :
    ((2 : Nat) : Int) ∣ (1 - (x * x).toNat) := by
  have hx := odd_of_and_one x hodd
  have hmul : (x * x).toNat = (x.toNat * x.toNat) % 65536 := by
    simp [BitVec.toNat_mul]
  rw [hmul]
  have hmod2 : ((x.toNat * x.toNat) % 65536) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (show 2 ∣ 65536 by decide), Nat.mul_mod, hx]
  omega

private theorem dvd_step_sq (m : Nat) (x inv : BitVec 16)
    (hdvd : (m : Int) ∣ (1 - (x * inv).toNat))
    (hdiv : m * m ∣ 65536) :
    ((m * m : Nat) : Int) ∣ (1 - (x * henselStep16 x inv).toNat) := by
  have hres := congrArg BitVec.toNat (henselStep16_residual_sq x inv)
  have h1lt : (x * inv).toNat < 65536 := (x * inv).isLt
  have h2lt : (x * henselStep16 x inv).toNat < 65536 := (x * henselStep16 x inv).isLt
  have hr_val : ((1#16 - x * inv).toNat : Int) = (1 - (x * inv).toNat : Int) % 65536 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hm_dvd_65 : (m : Int) ∣ 65536 := by
    rcases hdiv with ⟨q, hq⟩
    have hmul : m * (m * q) = 65536 := by rw [← Nat.mul_assoc, hq]
    refine ⟨((m * q : Nat) : Int), ?_⟩
    have hc := congrArg (Nat.cast (R := Int)) hmul
    simpa [Int.natCast_mul] using hc.symm
  have hr_mod : (m : Int) ∣ ((1#16 - x * inv).toNat : Int) := by
    rw [hr_val]
    rcases hdvd with ⟨k, hk⟩
    rcases hm_dvd_65 with ⟨c, hc⟩
    refine ⟨k - c * ((1 - (x * inv).toNat : Int) / 65536), ?_⟩
    calc
      (1 - (x * inv).toNat : Int) % 65536
          = (1 - (x * inv).toNat : Int) - 65536 * ((1 - (x * inv).toNat : Int) / 65536) := by
              omega
      _ = (m : Int) * k - ((m : Int) * c) * ((1 - (x * inv).toNat : Int) / 65536) := by
              rw [hk, hc]
      _ = (m : Int) * (k - c * ((1 - (x * inv).toNat : Int) / 65536)) := by
              rw [Int.mul_sub, Int.mul_assoc]
  have h65_mm : ((m * m : Nat) : Int) ∣ (65536 : Int) := by
    rcases hdiv with ⟨q, hq⟩
    refine ⟨(q : Int), ?_⟩
    have hc := congrArg (Nat.cast (R := Int)) hq
    simpa using hc
  have hs_dvd : ((m * m : Nat) : Int) ∣ ((1#16 - x * henselStep16 x inv).toNat : Int) := by
    rw [hres, BitVec.toNat_mul]
    rcases hr_mod with ⟨k, hk⟩
    have hprod : ((m * m : Nat) : Int) ∣
        (((1#16 - x * inv).toNat * (1#16 - x * inv).toNat : Nat) : Int) := by
      refine ⟨k * k, ?_⟩
      rw [Int.natCast_mul, hk]
      simp [Int.natCast_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rcases hprod with ⟨a, ha⟩
    rcases h65_mm with ⟨b, hb⟩
    refine ⟨a - b * ((((1#16 - x * inv).toNat * (1#16 - x * inv).toNat) / 65536 : Nat) : Int), ?_⟩
    have hpow : (2 : Nat) ^ 16 = 65536 := by decide
    rw [hpow]
    calc
      ((((1#16 - x * inv).toNat * (1#16 - x * inv).toNat) % 65536 : Nat) : Int)
          = (((1#16 - x * inv).toNat * (1#16 - x * inv).toNat : Nat) : Int) -
              65536 * ((((1#16 - x * inv).toNat * (1#16 - x * inv).toNat) / 65536 : Nat) : Int) := by
              omega
      _ = ((m * m : Nat) : Int) * a -
            (((m * m : Nat) : Int) * b) *
              ((((1#16 - x * inv).toNat * (1#16 - x * inv).toNat) / 65536 : Nat) : Int) := by
              rw [ha, hb]
      _ = ((m * m : Nat) : Int) *
            (a - b * ((((1#16 - x * inv).toNat * (1#16 - x * inv).toNat) / 65536 : Nat) : Int)) := by
              rw [Int.mul_sub, Int.mul_assoc]
  have hs_val : ((1#16 - x * henselStep16 x inv).toNat : Int) =
      (1 - (x * henselStep16 x inv).toNat : Int) % 65536 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [hs_val] at hs_dvd
  rcases hs_dvd with ⟨a, ha⟩
  rcases h65_mm with ⟨b, hb⟩
  refine ⟨a + b * ((1 - (x * henselStep16 x inv).toNat : Int) / 65536), ?_⟩
  calc
    (1 - (x * henselStep16 x inv).toNat : Int)
        = (1 - (x * henselStep16 x inv).toNat : Int) % 65536 +
            65536 * ((1 - (x * henselStep16 x inv).toNat : Int) / 65536) := by
            omega
    _ = ((m * m : Nat) : Int) * a +
          (((m * m : Nat) : Int) * b) * ((1 - (x * henselStep16 x inv).toNat : Int) / 65536) := by
            rw [ha, hb]
    _ = ((m * m : Nat) : Int) *
          (a + b * ((1 - (x * henselStep16 x inv).toNat : Int) / 65536)) := by
            rw [Int.mul_add, Int.mul_assoc]

/-- Core theorem: for every odd 16-bit integer `x`, 4 Newton/Hensel steps yield an exact
    right inverse modulo `2^16`. -/
theorem henselInv16_mul_right (x : BitVec 16) (hodd : x &&& 1#16 = 1#16) :
    x * henselInv16 x = 1#16 := by
  have h0 : ((2 : Nat) : Int) ∣ (1 - (x * x).toNat) := two_dvd_one_sub_sq x hodd
  have h1 : ((4 : Nat) : Int) ∣ (1 - (x * henselStep16 x x).toNat) := by
    simpa using dvd_step_sq 2 x x h0 (by decide)
  have h2 : ((16 : Nat) : Int) ∣ (1 - (x * henselStep16 x (henselStep16 x x)).toNat) := by
    simpa using dvd_step_sq 4 x (henselStep16 x x) h1 (by decide)
  have h3 : ((256 : Nat) : Int) ∣
      (1 - (x * henselStep16 x (henselStep16 x (henselStep16 x x))).toNat) := by
    simpa using dvd_step_sq 16 x (henselStep16 x (henselStep16 x x)) h2 (by decide)
  have h4 : ((65536 : Nat) : Int) ∣ (1 - (x * henselInv16 x).toNat) := by
    unfold henselInv16
    simpa using dvd_step_sq 256 x (henselStep16 x (henselStep16 x (henselStep16 x x))) h3 (by decide)
  apply BitVec.eq_of_toNat_eq
  have hlt : (x * henselInv16 x).toNat < 65536 := (x * henselInv16 x).isLt
  simp only [BitVec.toNat_ofNat]
  omega

/-- Left inverse corollary by commutativity of `BitVec 16` multiplication. -/
theorem henselInv16_mul_left (x : BitVec 16) (hodd : x &&& 1#16 = 1#16) :
    henselInv16 x * x = 1#16 := by
  rw [BitVec.mul_comm]
  exact henselInv16_mul_right x hodd

/-- The 2-adic inverse of an odd 16-bit integer is itself odd. -/
theorem henselInv16_is_odd (x : BitVec 16) (hodd : x &&& 1#16 = 1#16) :
    henselInv16 x &&& 1#16 = 1#16 := by
  have hm := congrArg BitVec.toNat (henselInv16_mul_right x hodd)
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat] at hm
  have hmod2 : (x.toNat * (henselInv16 x).toNat) % 2 = 1 := by
    have h1 := congrArg (· % 2) hm
    rw [Nat.mod_mod_of_dvd _ (show 2 ∣ 2 ^ 16 by decide)] at h1
    exact h1
  have hx := odd_of_and_one x hodd
  rw [Nat.mul_mod, hx] at hmod2
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.and_one_is_mod]
  omega

/-- Uniqueness of multiplicative inverses in `BitVec 16` (mod `2^16`). -/
theorem inv16_unique (x y z : BitVec 16) (hy : x * y = 1#16) (hz : x * z = 1#16) :
    y = z := by
  calc
    y = y * 1#16 := by rw [BitVec.mul_one]
    _ = y * (x * z) := by rw [hz]
    _ = (y * x) * z := by rw [BitVec.mul_assoc]
    _ = (x * y) * z := by rw [BitVec.mul_comm y x]
    _ = 1#16 * z := by rw [hy]
    _ = z := by rw [BitVec.one_mul]

/-- Any multiplicative inverse of an odd `x : BitVec 16` equals `henselInv16 x`. -/
theorem henselInv16_unique (x y : BitVec 16) (hodd : x &&& 1#16 = 1#16)
    (hy : x * y = 1#16) :
    y = henselInv16 x :=
  inv16_unique x y (henselInv16 x) hy (henselInv16_mul_right x hodd)

/-- `henselInv16` is an involution on odd 16-bit integers. -/
theorem henselInv16_involutive (x : BitVec 16) (hodd : x &&& 1#16 = 1#16) :
    henselInv16 (henselInv16 x) = x := by
  symm
  exact henselInv16_unique (henselInv16 x) x (henselInv16_is_odd x hodd)
    (henselInv16_mul_left x hodd)

/-- Exact 3-word affine-16 probe matching `math_probe_affine16_words` in `src/math_hensel_ring0.c`. -/
def probeAffine16 (w0 w1 w2 : BitVec 16) : Option (BitVec 16 × BitVec 16) :=
  let d0 := w1 - w0
  let d1 := w2 - w1
  if d0 &&& 1#16 == 1#16 then
    let a := d1 * henselInv16 d0
    let c := w1 - a * w0
    some (a, c)
  else
    none

private theorem bv16_add_sub_cancel_left (u v : BitVec 16) : u + (v - u) = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  have hu := u.isLt
  have hv := v.isLt
  omega

private theorem bv16_add_sub_add_right (u v w : BitVec 16) : (u + w) - (v + w) = u - v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  have hu := u.isLt
  have hv := v.isLt
  have hw := w.isLt
  omega

private theorem bv16_add_sub_cancel_right (u v : BitVec 16) : (u + v) - u = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  have hu := u.isLt
  have hv := v.isLt
  omega

/-- Soundness of `probeAffine16`: whenever it succeeds, `(a, c)` reproduces both `w1` and `w2`. -/
theorem probeAffine16_sound (w0 w1 w2 a c : BitVec 16)
    (h : probeAffine16 w0 w1 w2 = some (a, c)) :
    a * w0 + c = w1 ∧ a * w1 + c = w2 := by
  unfold probeAffine16 at h
  dsimp only at h
  split at h
  · rename_i hodd_b
    have hodd : (w1 - w0) &&& 1#16 = 1#16 := eq_of_beq hodd_b
    injection h with hpair
    injection hpair with ha hc
    subst ha
    subst hc
    have h1 : (w2 - w1) * henselInv16 (w1 - w0) * w0 +
        (w1 - (w2 - w1) * henselInv16 (w1 - w0) * w0) = w1 :=
      bv16_add_sub_cancel_left _ _
    have hdiff : (w2 - w1) * henselInv16 (w1 - w0) * (w1 - w0) = w2 - w1 := by
      rw [BitVec.mul_assoc, henselInv16_mul_left (w1 - w0) hodd, BitVec.mul_one]
    refine ⟨h1, ?_⟩
    have h2 : (w2 - w1) * henselInv16 (w1 - w0) * w1 +
        (w1 - (w2 - w1) * henselInv16 (w1 - w0) * w0) =
        (w2 - w1) * henselInv16 (w1 - w0) * (w1 - w0) + w1 := by
      rw [BitVec.mul_sub]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub]
      have hm0 := ((w2 - w1) * henselInv16 (w1 - w0) * w0).isLt
      have hm1 := ((w2 - w1) * henselInv16 (w1 - w0) * w1).isLt
      have hw1 := w1.isLt
      omega
    rw [h2, hdiff, BitVec.add_comm, bv16_add_sub_cancel_left]
  · cases h

/-- Uniqueness of `probeAffine16`: if `w1 - w0` is odd, any `(a, c)` matching the first two
    transitions is the exact pair returned by `probeAffine16`. -/
theorem probeAffine16_unique (w0 w1 w2 a c : BitVec 16)
    (hodd : (w1 - w0) &&& 1#16 = 1#16)
    (h1 : a * w0 + c = w1)
    (h2 : a * w1 + c = w2) :
    probeAffine16 w0 w1 w2 = some (a, c) := by
  unfold probeAffine16
  have hb : ((w1 - w0) &&& 1#16 == 1#16) = true := beq_iff_eq.mpr hodd
  simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
  have hd : a * (w1 - w0) = w2 - w1 := by
    rw [BitVec.mul_sub, ← h2, ← h1, bv16_add_sub_add_right]
  have ha : (w2 - w1) * henselInv16 (w1 - w0) = a := by
    rw [← hd, BitVec.mul_assoc, henselInv16_mul_right (w1 - w0) hodd, BitVec.mul_one]
  refine ⟨ha, ?_⟩
  rw [ha, ← h1, bv16_add_sub_cancel_right]

/-- Predicate matching the modular transition check at bit width `bits` inside
    `math_synthesize_xor_mask_2adic`. -/
def twistedStepMod (a c u0 u1 : BitVec 16) (bits : Nat) : Prop :=
  (a.toNat * u0.toNat + c.toNat) % (2 ^ bits) = u1.toNat % (2 ^ bits)

/-- Truncation monotonicity: if a mask passes the twisted affine transition modulo `2^(k+1)`,
    it also passes modulo `2^k` (justifies bit-by-bit 2-adic lifting). -/
theorem twistedStepMod_mono (a c w0 w1 m : BitVec 16) (k : Nat)
    (h : twistedStepMod a c (w0 ^^^ m) (w1 ^^^ m) (k + 1)) :
    twistedStepMod a c (w0 ^^^ m) (w1 ^^^ m) k := by
  unfold twistedStepMod at h ⊢
  have hdvd : 2 ^ k ∣ 2 ^ (k + 1) := ⟨2, by rw [Nat.pow_succ]⟩
  calc
    (a.toNat * (w0 ^^^ m).toNat + c.toNat) % 2 ^ k
        = ((a.toNat * (w0 ^^^ m).toNat + c.toNat) % 2 ^ (k + 1)) % 2 ^ k := by
            rw [Nat.mod_mod_of_dvd _ hdvd]
    _ = ((w1 ^^^ m).toNat % 2 ^ (k + 1)) % 2 ^ k := by rw [h]
    _ = (w1 ^^^ m).toNat % 2 ^ k := by rw [Nat.mod_mod_of_dvd _ hdvd]

/-- Only the low `bits` of `m` affect `twistedStepMod` at width `bits` (frontier lifting
    soundness: extending bit `k` cannot alter congruences modulo `2^k`). -/
theorem twistedStepMod_congr_mask (a c w0 w1 m1 m2 : BitVec 16) (bits : Nat)
    (hm : m1.toNat % (2 ^ bits) = m2.toNat % (2 ^ bits))
    (h : twistedStepMod a c (w0 ^^^ m1) (w1 ^^^ m1) bits) :
    twistedStepMod a c (w0 ^^^ m2) (w1 ^^^ m2) bits := by
  have hxor_eq : ∀ w : BitVec 16, (w ^^^ m1).toNat % 2 ^ bits = (w ^^^ m2).toNat % 2 ^ bits := by
    intro w
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_mod_two_pow, BitVec.toNat_xor, Nat.testBit_xor]
    by_cases hi : i < bits
    · have hmi := congrArg (fun n => n.testBit i) hm
      simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and] at hmi
      simp [hi, hmi]
    · simp [hi]
  unfold twistedStepMod at h ⊢
  rw [← hxor_eq w1, ← h]
  rw [Nat.add_mod, Nat.mul_mod, ← hxor_eq w0, ← Nat.mul_mod, ← Nat.add_mod]

/-- Exact equivalence between the final 16-bit 2-adic stage (`bits = 16`) and the full
    `BitVec 16` affine recurrence on untwisted words. -/
theorem twistedStepMod_16_iff (a c w0 w1 m : BitVec 16) :
    twistedStepMod a c (w0 ^^^ m) (w1 ^^^ m) 16 ↔
      a * (w0 ^^^ m) + c = w1 ^^^ m := by
  unfold twistedStepMod
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul]
    have hlt := (w1 ^^^ m).isLt
    have hpow : (2 : Nat) ^ 16 = 65536 := by decide
    rw [hpow] at h
    omega
  · intro h
    have ht := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_mul] at ht
    have hlt := (w1 ^^^ m).isLt
    have hpow : (2 : Nat) ^ 16 = 65536 := by decide
    rw [hpow]
    omega

/-- Completeness of the 2-adic frontier: any true XOR mask `m` passes every stage `bits ≤ 16`
    and is therefore never pruned during bit-by-bit synthesis. -/
theorem xorMask_frontier_complete (a c w0 w1 m : BitVec 16) (bits : Nat) (hbits : bits ≤ 16)
    (htrue : a * (w0 ^^^ m) + c = w1 ^^^ m) :
    twistedStepMod a c (w0 ^^^ m) (w1 ^^^ m) bits := by
  have h16 : twistedStepMod a c (w0 ^^^ m) (w1 ^^^ m) 16 :=
    (twistedStepMod_16_iff a c w0 w1 m).mpr htrue
  unfold twistedStepMod at h16 ⊢
  have hdvd : 2 ^ bits ∣ 2 ^ 16 := Nat.pow_dvd_pow 2 hbits
  calc
    (a.toNat * (w0 ^^^ m).toNat + c.toNat) % 2 ^ bits
        = ((a.toNat * (w0 ^^^ m).toNat + c.toNat) % 2 ^ 16) % 2 ^ bits := by
            rw [Nat.mod_mod_of_dvd _ hdvd]
    _ = ((w1 ^^^ m).toNat % 2 ^ 16) % 2 ^ bits := by rw [h16]
    _ = (w1 ^^^ m).toNat % 2 ^ bits := by rw [Nat.mod_mod_of_dvd _ hdvd]

private theorem nat_xor_msb_lt (r : Nat) (hr : r < 32768) : r ^^^ 32768 = r + 32768 := by
  have hpow15 : (32768 : Nat) = 2 ^ 15 := by decide
  have hpow16 : (65536 : Nat) = 2 ^ 16 := by decide
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases h15 : i = 15
  · subst h15
    have hl : r.testBit 15 = false := by
      simp [Nat.testBit_eq_decide_div_mod_eq, ← hpow15, Nat.div_eq_of_lt hr]
    have hm : (32768 : Nat).testBit 15 = true := by
      rw [hpow15, Nat.testBit_two_pow]
      simp
    have hr' : (r + 32768).testBit 15 = true := by
      simp only [Nat.testBit_eq_decide_div_mod_eq, ← hpow15, decide_eq_true_eq]
      omega
    rw [hl, hm, hr']
    rfl
  · by_cases hlt : i < 15
    · have hm : (32768 : Nat).testBit i = false := by
        rw [hpow15, Nat.testBit_two_pow]
        simp [Ne.symm h15]
      rw [hm, Bool.xor_false]
      simp only [Nat.testBit_eq_decide_div_mod_eq]
      have hdvd : 2 * 2 ^ i ∣ 32768 := by
        rw [hpow15, ← Nat.pow_succ']
        exact Nat.pow_dvd_pow 2 (by omega)
      rcases hdvd with ⟨q, hq⟩
      have hdiv : (r + 32768) / 2 ^ i = r / 2 ^ i + 2 * q := by
        have hmul : (32768 : Nat) = 2 * q * 2 ^ i := by
          rw [hq, Nat.mul_right_comm]
        rw [hmul, Nat.add_mul_div_right r (2 * q) (Nat.two_pow_pos i)]
      rw [hdiv, Nat.mul_comm 2 q, Nat.add_mul_mod_self_right]
    · have hgt : 15 < i := by omega
      have h1 : r < 2 ^ i :=
        Nat.lt_of_lt_of_le hr (by
          rw [hpow15]
          exact Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : 32768 < 2 ^ i := by
        rw [hpow15]
        exact Nat.pow_lt_pow_right (by omega) hgt
      have h3 : r + 32768 < 2 ^ i :=
        Nat.lt_of_lt_of_le (show r + 32768 < 65536 by omega) (by
          rw [hpow16]
          exact Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2, Nat.testBit_lt_two_pow h3]
      rfl

private theorem bv16_xor_msb_eq_add (u : BitVec 16) : u ^^^ 0x8000#16 = u + 0x8000#16 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_xor, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hu := u.isLt
  by_cases hlt : u.toNat < 32768
  · rw [nat_xor_msb_lt u.toNat hlt]
    omega
  · have hr : u.toNat - 32768 < 32768 := by omega
    have hu_eq : u.toNat = (u.toNat - 32768) + 32768 := by omega
    have hxor : u.toNat ^^^ 32768 = u.toNat - 32768 := by
      calc
        u.toNat ^^^ 32768 = ((u.toNat - 32768) + 32768) ^^^ 32768 := by rw [← hu_eq]
        _ = ((u.toNat - 32768) ^^^ 32768) ^^^ 32768 := by rw [nat_xor_msb_lt _ hr]
        _ = u.toNat - 32768 := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [hxor]
    omega

private theorem odd_mul_msb (a : BitVec 16) (ha : a.toNat % 2 = 1) :
    a * 0x8000#16 = 0x8000#16 := by
  have hdecomp : a.toNat = 2 * (a.toNat / 2) + 1 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
  have hmul : a.toNat * 32768 = 32768 + (a.toNat / 2) * 65536 := by
    rw [hdecomp, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  have hpow : (2 : Nat) ^ 16 = 65536 := by decide
  have hlt32 : (32768 : Nat) < 65536 := by omega
  rw [hpow, Nat.mod_eq_of_lt hlt32, hmul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt32]

/-- MSB gauge symmetry: for odd multiplier `a`, flipping bit 15 (`0x8000`) of the XOR mask
    preserves every affine-16 transition, explaining why anchoring to `prev_clean_word` is
    necessary for uniqueness. -/
theorem xorMask_msb_symmetry (a c w0 w1 m : BitVec 16) (hodd : a &&& 1#16 = 1#16)
    (h : a * (w0 ^^^ m) + c = w1 ^^^ m) :
    a * (w0 ^^^ (m ^^^ 0x8000#16)) + c = w1 ^^^ (m ^^^ 0x8000#16) := by
  rw [← BitVec.xor_assoc, ← BitVec.xor_assoc,
    bv16_xor_msb_eq_add (w0 ^^^ m), bv16_xor_msb_eq_add (w1 ^^^ m)]
  rw [BitVec.mul_add, odd_mul_msb a (odd_of_and_one a hodd),
    BitVec.add_assoc, BitVec.add_comm 0x8000#16 c, ← BitVec.add_assoc, h]

/-- Anchor uniqueness: matching `w0 ^^^ m = a * prevClean + c` uniquely pins `m`
    (no two distinct masks can satisfy the anchor equation in `math_synthesize_xor_mask_2adic`). -/
theorem xorMask_anchor_unique (a c prevClean w0 m1 m2 : BitVec 16)
    (h1 : w0 ^^^ m1 = a * prevClean + c)
    (h2 : w0 ^^^ m2 = a * prevClean + c) :
    m1 = m2 := by
  have heq : w0 ^^^ m1 = w0 ^^^ m2 := h1.trans h2.symm
  have := congrArg (fun v => w0 ^^^ v) heq
  simpa [← BitVec.xor_assoc] using this

/-- End-to-end affine-16 XOR-mask lifting soundness & roundtrip: if `m` passes the
    final 2-adic stage over window `n` and the `prevClean` anchor, then `m` equals
    `w 0 ^^^ (a * prevClean + c)`, untwisting satisfies the exact affine-16 recurrence
    on the window, and re-twisting by `m` restores every word bit-exactly. -/
theorem xorMask_lift_sound_roundtrip (w : Nat → BitVec 16) (n : Nat)
    (prevClean a c m : BitVec 16)
    (hwin : ∀ t, t + 1 < n → twistedStepMod a c (w t ^^^ m) (w (t + 1) ^^^ m) 16)
    (hanc : w 0 ^^^ m = a * prevClean + c) :
    m = w 0 ^^^ (a * prevClean + c) ∧
    (∀ t, t + 1 < n → a * (w t ^^^ m) + c = w (t + 1) ^^^ m) ∧
    (∀ t, (w t ^^^ m) ^^^ m = w t) := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (fun v => w 0 ^^^ v) hanc
    simpa [← BitVec.xor_assoc] using this
  · intro t ht
    exact (twistedStepMod_16_iff a c (w t) (w (t + 1)) m).mp (hwin t ht)
  · intro t
    simp [BitVec.xor_assoc]

end Math.Hensel2Adic
