/-
  Math.ExtremalWitnesses — Layer 4h: Pillar 17 (Extremal Combinatorics Witness Certificates)
  =========================================================================================
  Pure-`Init` Lean 4.36.0 (`0 sorry`, `0 axiom`, zero Mathlib, zero `native_decide`, zero `set_option`).
  Certifies:
    1. `F_3^7` Cap-Set witness of size `225 > 224` (formal zero-3AP proof).
    2. Exact Schur witnesses `S(4) >= 44` and `S(5) >= 160` (`4`- and `5`-colorings with zero monochromatic `x+y=z`).
    3. Exact Ramsey witness graphs `R(4,4) > 17`, `R(4,5) > 24`, and `R(5,5) > 41`.
    4. Exact Van der Waerden witnesses `W(2;4,4) > 34`, `W(2;3,6) > 31`, and `W(3;3,3,3) > 26`.
-/

namespace Math.ExtremalWitnesses

/-! ## Section 0: Fast Verified Tree & Bitmask Combinators -/

def forallPow2 (p : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => p lo
  | d + 1, lo => forallPow2 p d lo && forallPow2 p d (lo + 2 ^ d)

/-- 1. Soundness of divide-and-conquer `forallPow2` quantifier over `[lo, lo + 2^d)`. -/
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

private theorem testBit_pow2_sub_one :
    ∀ L s : Nat, s < L → (2 ^ L - 1).testBit s = true
  | 0, _, hs => by omega
  | L + 1, 0, _ => by
    have hpos : 1 ≤ 2 ^ L := Nat.pow_pos (by decide)
    have heq : 2 ^ (L + 1) - 1 = 2 * (2 ^ L - 1) + 1 := by
      rw [Nat.pow_succ]; omega
    rw [Nat.testBit_eq_decide_div_mod_eq, heq, Nat.pow_zero, Nat.div_one]
    simp
  | L + 1, s + 1, hs => by
    have hpos : 1 ≤ 2 ^ L := Nat.pow_pos (by decide)
    have heq : 2 ^ (L + 1) - 1 = 2 * (2 ^ L - 1) + 1 := by
      rw [Nat.pow_succ]; omega
    have ih := testBit_pow2_sub_one L s (by omega)
    rw [Nat.testBit_eq_decide_div_mod_eq] at ih ⊢
    rw [heq, Nat.pow_succ, Nat.mul_comm (2 ^ s) 2, ← Nat.div_div_eq_div_mul]
    have hdiv2 : (2 * (2 ^ L - 1) + 1) / 2 = 2 ^ L - 1 := by omega
    rw [hdiv2]
    exact ih

private theorem testBit_eq_one_iff (x k : Nat) :
    (((x >>> k) &&& 1) == 1) = x.testBit k := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
  rfl

def forallMaskSet (p : Nat → Bool) (mask : Nat) : Nat → Nat → Bool
  | 0, lo => if ((mask >>> lo) &&& 1) == 1 then p lo else true
  | d + 1, lo =>
    let half := 2 ^ d
    let slice := (mask >>> lo) &&& (2 ^ (2 * half) - 1)
    if slice == 0 then true
    else forallMaskSet p mask d lo && forallMaskSet p mask d (lo + half)

/-- 2. Soundness of bitmask-pruned `forallMaskSet` quantifier over set bits in `[lo, lo + 2^d)`. -/
theorem forallMaskSet_sound (p : Nat → Bool) (mask : Nat) :
    ∀ d lo : Nat, forallMaskSet p mask d lo = true →
      ∀ k : Nat, lo ≤ k → k < lo + 2 ^ d →
        mask.testBit k = true → p k = true
  | 0, lo, h, k, hlo, hhi, hbit => by
    have hk : k = lo := by omega
    subst hk
    unfold forallMaskSet at h
    rw [testBit_eq_one_iff, hbit] at h
    simpa using h
  | d + 1, lo, h, k, hlo, hhi, hbit => by
    unfold forallMaskSet at h
    dsimp only at h
    by_cases hzero : (mask >>> lo) &&& (2 ^ (2 * 2 ^ d) - 1) = 0
    · exfalso
      have hs_lt : k - lo < 2 * 2 ^ d := by
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have htb_zero : ((mask >>> lo) &&& (2 ^ (2 * 2 ^ d) - 1)).testBit (k - lo) = false := by
        rw [hzero]; simp
      have htb_ones : (2 ^ (2 * 2 ^ d) - 1).testBit (k - lo) = true :=
        testBit_pow2_sub_one (2 * 2 ^ d) (k - lo) hs_lt
      have htb_slice : ((mask >>> lo) &&& (2 ^ (2 * 2 ^ d) - 1)).testBit (k - lo) = mask.testBit k := by
        rw [Nat.testBit_and, Nat.testBit_shiftRight, htb_ones, Bool.and_true]
        have heq : lo + (k - lo) = k := by omega
        rw [heq]
      rw [htb_slice, hbit] at htb_zero
      contradiction
    · have hne : (((mask >>> lo) &&& (2 ^ (2 * 2 ^ d) - 1)) == 0) = false := beq_false_of_ne hzero
      rw [hne] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      by_cases hmid : k < lo + 2 ^ d
      · exact forallMaskSet_sound p mask d lo h.1 k hlo hmid hbit
      · have hlo2 : lo + 2 ^ d ≤ k := by omega
        have hhi2 : k < lo + 2 ^ d + 2 ^ d := by omega
        exact forallMaskSet_sound p mask d (lo + 2 ^ d) h.2 k hlo2 hhi2 hbit


/-! ## Section 1: F_3^7 Cap-Set Witness (`|A| = 225 > 224`) -/

def coord3 (x i : Nat) : Nat := (x / 3 ^ i) % 3

def isThreeAPMod3 (n x y z : Nat) : Prop :=
  ∀ i : Fin n, (coord3 x i.val + coord3 y i.val + coord3 z i.val) % 3 = 0

def isCapSet (n : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ (∀ x ∈ A, x < 3 ^ n) ∧
    ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, isThreeAPMod3 n x y z → x = y ∧ y = z

def isStrictlyIncNat : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && isStrictlyIncNat (y :: rest)

def negSum3Aux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | n + 1, x, y, pow3, acc =>
    let d := (6 - (x % 3 + y % 3)) % 3
    negSum3Aux n (x / 3) (y / 3) (pow3 * 3) (acc + d * pow3)

def negSum3 (n x y : Nat) : Nat := negSum3Aux n x y 1 0

def listToMask : List Nat → Nat
  | [] => 0
  | x :: xs => (1 <<< x) + listToMask xs

private theorem one_shiftLeft_eq (x : Nat) : 1 <<< x = 2 ^ x := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

def checkPairMask (n mask x y : Nat) : Bool :=
  !(((mask >>> negSum3 n x y) &&& 1) == 1)

def checkPairsBit (n mask : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y => checkPairMask n mask x y) && checkPairsBit n mask xs

def checkBlockCross (n mask : Nat) (xs ys : List Nat) : Bool :=
  xs.all (fun x => ys.all (fun y => checkPairMask n mask x y))

def checkBlocksAll (n mask : Nat) : List (List Nat) → Bool
  | [] => true
  | b :: bs =>
    checkPairsBit n mask b &&
    bs.all (fun b2 => checkBlockCross n mask b b2) &&
    checkBlocksAll n mask bs

private theorem checkBlockCross_append_right (n mask : Nat) (xs ys zs : List Nat) :
    checkBlockCross n mask xs (ys ++ zs) =
      (checkBlockCross n mask xs ys && checkBlockCross n mask xs zs) := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkBlockCross, Bool.and_eq_true, List.all_eq_true, List.mem_append]
  constructor
  · intro h
    exact ⟨fun x hx y hy => h x hx y (Or.inl hy), fun x hx y hy => h x hx y (Or.inr hy)⟩
  · rintro ⟨h1, h2⟩ x hx y (hy | hy)
    · exact h1 x hx y hy
    · exact h2 x hx y hy

private theorem checkPairsBit_append (n mask : Nat) :
    ∀ xs ys : List Nat,
      checkPairsBit n mask (xs ++ ys) =
        (checkPairsBit n mask xs && checkBlockCross n mask xs ys && checkPairsBit n mask ys)
  | [], ys => by simp [checkPairsBit, checkBlockCross]
  | x :: xs, ys => by
    have ih := checkPairsBit_append n mask xs ys
    apply Bool.eq_iff_iff.mpr
    simp only [List.cons_append, checkPairsBit, checkBlockCross, Bool.and_eq_true,
      List.all_eq_true, List.mem_append, List.mem_cons] at ih ⊢
    rw [ih]
    simp only [Bool.and_eq_true, List.all_eq_true]
    constructor
    · rintro ⟨hxy, ⟨⟨hxs, hcross⟩, hys⟩⟩
      exact ⟨⟨⟨fun y hy => hxy y (Or.inl hy), hxs⟩,
        fun a ha y hy => by
          rcases ha with rfl | ha'
          · exact hxy y (Or.inr hy)
          · exact hcross a ha' y hy⟩, hys⟩
    · rintro ⟨⟨⟨hx1, hxs⟩, hcross⟩, hys⟩
      refine ⟨fun y hy => ?_, ⟨⟨hxs, fun a ha y hy => hcross a (Or.inr ha) y hy⟩, hys⟩⟩
      rcases hy with hy | hy
      · exact hx1 y hy
      · exact hcross x (Or.inl rfl) y hy

private theorem checkBlockCross_flatten (n mask : Nat) (b : List Nat) :
    ∀ bs : List (List Nat),
      checkBlockCross n mask b bs.flatten = bs.all (fun b2 => checkBlockCross n mask b b2)
  | [] => by simp [checkBlockCross]
  | b2 :: bs => by
    have ih := checkBlockCross_flatten n mask b bs
    simp only [List.flatten_cons, List.all_cons, checkBlockCross_append_right, ih]

/-- 3. Block-partitioned pairwise check implies flat `checkPairsBit`. -/
theorem checkPairsBit_of_blocks (n mask : Nat) :
    ∀ bs : List (List Nat),
      checkBlocksAll n mask bs = true → checkPairsBit n mask bs.flatten = true
  | [], _ => rfl
  | b :: bs, h => by
    unfold checkBlocksAll at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨hb, hcross⟩, hrest⟩
    rw [List.flatten_cons, checkPairsBit_append, hb, checkBlockCross_flatten n mask b bs,
        hcross, checkPairsBit_of_blocks n mask bs hrest]
    rfl

private theorem two_pow_pos (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (by decide)

private theorem strictlyIncNat_tail {x : Nat} {xs : List Nat} (h : isStrictlyIncNat (x :: xs) = true) :
    isStrictlyIncNat xs = true := by
  cases xs with
  | nil => rfl
  | cons _ _ =>
    simp only [isStrictlyIncNat, Bool.and_eq_true] at h
    exact h.2

private theorem strictlyIncNat_head_lt_mem :
    ∀ (x : Nat) (xs : List Nat), isStrictlyIncNat (x :: xs) = true → ∀ y ∈ xs, x < y
  | _, [], _, _, hy => by cases hy
  | x, z :: zs, hinc, y, hy => by
    simp only [isStrictlyIncNat, Bool.and_eq_true, decide_eq_true_eq] at hinc
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hinc.1
    · have := strictlyIncNat_head_lt_mem z zs hinc.2 y hy'; omega

private theorem strictlyIncNat_nodup : ∀ L : List Nat, isStrictlyIncNat L = true → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hinc => by
    have hnot : x ∉ xs := fun hmem => by
      have := strictlyIncNat_head_lt_mem x xs hinc x hmem; omega
    exact List.nodup_cons.mpr ⟨hnot, strictlyIncNat_nodup xs (strictlyIncNat_tail hinc)⟩

private theorem strictlyIncNat_pair_order :
    ∀ (L : List Nat), isStrictlyIncNat L = true → ∀ x ∈ L, ∀ y ∈ L, x < y →
      ∃ xs ys, L = xs ++ x :: ys ∧ y ∈ ys
  | [], _, _, hx, _, _, _ => by cases hx
  | a :: rest, hinc, x, hx, y, hy, hxy => by
    rcases List.mem_cons.mp hx with rfl | hx_tail
    · rcases List.mem_cons.mp hy with rfl | hy_tail
      · omega
      · exact ⟨[], rest, rfl, hy_tail⟩
    · rcases List.mem_cons.mp hy with rfl | hy_tail
      · have := strictlyIncNat_head_lt_mem y rest hinc x hx_tail; omega
      · obtain ⟨xs, ys, hEq, hy_ys⟩ :=
          strictlyIncNat_pair_order rest (strictlyIncNat_tail hinc) x hx_tail y hy_tail hxy
        exact ⟨a :: xs, ys, by rw [hEq]; rfl, hy_ys⟩

private theorem dvd_listToMask (k : Nat) :
    ∀ L : List Nat, (∀ y ∈ L, k ≤ y) → 2 ^ k ∣ listToMask L
  | [], _ => Nat.dvd_zero (2 ^ k)
  | y :: ys, hy => by
    unfold listToMask
    rw [one_shiftLeft_eq]
    exact Nat.dvd_add (Nat.pow_dvd_pow 2 (hy y List.mem_cons_self))
      (dvd_listToMask k ys (fun z hz => hy z (List.mem_cons_of_mem y hz)))

private theorem listToMask_bit_of_mem :
    ∀ (L : List Nat), isStrictlyIncNat L = true → ∀ z ∈ L, (listToMask L / 2 ^ z) % 2 = 1
  | [], _, _, hz => by cases hz
  | x :: xs, hinc, z, hz => by
    unfold listToMask
    rw [one_shiftLeft_eq]
    obtain ⟨q, hq⟩ := dvd_listToMask (x + 1) xs (fun y hy => strictlyIncNat_head_lt_mem x xs hinc y hy)
    rw [hq]
    rcases List.mem_cons.mp hz with rfl | hz_tail
    · have hpow : 2 ^ (z + 1) = 2 ^ z * 2 := Nat.pow_succ 2 z
      have hmul : 2 ^ z + 2 ^ (z + 1) * q = 2 ^ z * (1 + 2 * q) := by
        rw [hpow, Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
      rw [hmul, Nat.mul_div_right _ (two_pow_pos z)]; omega
    · have hxz : x + 1 ≤ z := strictlyIncNat_head_lt_mem x xs hinc z hz_tail
      have hsub : 2 ^ z = 2 ^ (x + 1) * 2 ^ (z - (x + 1)) := by
        have hsum : x + 1 + (z - (x + 1)) = z := by omega
        calc 2 ^ z = 2 ^ (x + 1 + (z - (x + 1))) := by rw [hsum]
          _ = 2 ^ (x + 1) * 2 ^ (z - (x + 1)) := Nat.pow_add _ _ _
      have hsplit : (2 ^ x + 2 ^ (x + 1) * q) / 2 ^ (x + 1) = q := by
        have hlt : 2 ^ x < 2 ^ (x + 1) := by rw [Nat.pow_succ]; have := two_pow_pos x; omega
        rw [Nat.add_comm (2 ^ x) (2 ^ (x + 1) * q), Nat.mul_add_div (two_pow_pos (x + 1)),
          Nat.div_eq_of_lt hlt, Nat.add_zero]
      have hdiv_step : (2 ^ x + 2 ^ (x + 1) * q) / 2 ^ z = (2 ^ (x + 1) * q) / 2 ^ z := by
        rw [hsub, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hsplit,
          Nat.mul_div_right _ (two_pow_pos (x + 1))]
      rw [hdiv_step, ← hq]
      exact listToMask_bit_of_mem xs (strictlyIncNat_tail hinc) z hz_tail

private theorem negSum3Aux_eq_sum :
    ∀ (n x y pow3 acc : Nat),
      negSum3Aux n x y pow3 acc = acc + pow3 * negSum3Aux n x y 1 0
  | 0, _, _, _, acc => by simp [negSum3Aux]
  | n + 1, x, y, pow3, acc => by
    unfold negSum3Aux; dsimp only
    rw [negSum3Aux_eq_sum n (x / 3) (y / 3) (pow3 * 3),
      negSum3Aux_eq_sum n (x / 3) (y / 3) (1 * 3)]
    have h1 : 1 * 3 = 3 := Nat.one_mul 3
    rw [h1, Nat.zero_add, Nat.mul_add]
    have ht1 : (6 - (x % 3 + y % 3)) % 3 * pow3 = pow3 * ((6 - (x % 3 + y % 3)) % 3 * 1) := by
      rw [Nat.mul_one, Nat.mul_comm]
    have ht2 : pow3 * 3 * negSum3Aux n (x / 3) (y / 3) 1 0 =
        pow3 * (3 * negSum3Aux n (x / 3) (y / 3) 1 0) := Nat.mul_assoc _ _ _
    omega

private theorem negSum3_lt : ∀ (n x y : Nat), negSum3 n x y < 3 ^ n
  | 0, _, _ => by unfold negSum3 negSum3Aux; decide
  | n + 1, x, y => by
    unfold negSum3 negSum3Aux; dsimp only
    rw [negSum3Aux_eq_sum n (x / 3) (y / 3) (1 * 3)]
    have hrec : negSum3Aux n (x / 3) (y / 3) 1 0 < 3 ^ n := by
      simpa [negSum3] using negSum3_lt n (x / 3) (y / 3)
    have hd : (6 - (x % 3 + y % 3)) % 3 < 3 := Nat.mod_lt _ (by decide)
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]; have h1 : 1 * 3 = 3 := Nat.one_mul 3; rw [h1]; omega

private theorem coord3_negSum3 : ∀ (n x y : Nat) (i : Fin n),
    coord3 (negSum3 n x y) i.val = (6 - (coord3 x i.val + coord3 y i.val)) % 3
  | 0, _, _, i => Fin.elim0 i
  | n + 1, x, y, i => by
    unfold negSum3 negSum3Aux; dsimp only
    rw [negSum3Aux_eq_sum n (x / 3) (y / 3) (1 * 3)]
    have h1 : 1 * 3 = 3 := Nat.one_mul 3; rw [h1]
    let d := (6 - (x % 3 + y % 3)) % 3
    let q := negSum3Aux n (x / 3) (y / 3) 1 0
    change coord3 (0 + d * 1 + 3 * q) i.val = _
    have hsimp : 0 + d * 1 + 3 * q = d + 3 * q := by omega
    rw [hsimp]
    cases hi : i.val with
    | zero =>
      unfold coord3; simp only [Nat.pow_zero, Nat.div_one]
      have hd : d < 3 := Nat.mod_lt _ (by decide)
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    | succ k =>
      have hk : k < n := by have := i.isLt; omega
      have ih := coord3_negSum3 n (x / 3) (y / 3) ⟨k, hk⟩
      have hd : d < 3 := Nat.mod_lt _ (by decide)
      have hdiv3 : (d + 3 * q) / 3 = q := by
        rw [Nat.add_comm, Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt hd, Nat.add_zero]
      have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hc_l : coord3 (d + 3 * q) (k + 1) = coord3 q k := by
        unfold coord3; rw [hpow, ← Nat.div_div_eq_div_mul, hdiv3]
      have hc_x : coord3 x (k + 1) = coord3 (x / 3) k := by
        unfold coord3; rw [hpow, ← Nat.div_div_eq_div_mul]
      have hc_y : coord3 y (k + 1) = coord3 (y / 3) k := by
        unfold coord3; rw [hpow, ← Nat.div_div_eq_div_mul]
      rw [hc_l, hc_x, hc_y]; exact ih

private theorem eq_of_coord3_eq : ∀ (n x y : Nat),
    x < 3 ^ n → y < 3 ^ n → (∀ i : Fin n, coord3 x i.val = coord3 y i.val) → x = y
  | 0, x, y, hx, hy, _ => by have hx0 : x < 1 := hx; have hy0 : y < 1 := hy; omega
  | n + 1, x, y, hx, hy, hcoord => by
    have h0 := hcoord ⟨0, Nat.zero_lt_succ n⟩
    unfold coord3 at h0; simp only [Nat.pow_zero, Nat.div_one] at h0
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow] at hx hy
    have hxd : x / 3 < 3 ^ n := Nat.div_lt_of_lt_mul hx
    have hyd : y / 3 < 3 ^ n := Nat.div_lt_of_lt_mul hy
    have hrec : ∀ i : Fin n, coord3 (x / 3) i.val = coord3 (y / 3) i.val := fun i => by
      have hi := hcoord ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      unfold coord3 at hi ⊢
      have hp : 3 ^ (i.val + 1) = 3 * 3 ^ i.val := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hi; exact hi
    have hdiv_eq := eq_of_coord3_eq n (x / 3) (y / 3) hxd hyd hrec
    have hx_dec := Nat.div_add_mod x 3
    have hy_dec := Nat.div_add_mod y 3
    omega

private theorem negSum3_comm (n x y : Nat) : negSum3 n x y = negSum3 n y x := by
  apply eq_of_coord3_eq n _ _ (negSum3_lt n x y) (negSum3_lt n y x)
  intro i; rw [coord3_negSum3 n x y i, coord3_negSum3 n y x i, Nat.add_comm]

private theorem checkPairsBit_pair (n mask : Nat) :
    ∀ (L : List Nat), checkPairsBit n mask L = true →
      ∀ xs ys x, L = xs ++ x :: ys → ∀ y ∈ ys, (mask / 2 ^ negSum3 n x y) % 2 ≠ 1
  | [], _, xs, _, _, heq, _, _ => by cases xs <;> simp at heq
  | a :: rest, hchk, xs, ys, x, heq, y, hy => by
    simp only [checkPairsBit, Bool.and_eq_true] at hchk
    cases xs with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hbad := List.all_eq_true.mp hchk.1 y hy
      unfold checkPairMask at hbad
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] at hbad
      intro heq1; simp [heq1] at hbad
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      exact checkPairsBit_pair n mask rest hchk.2 bs ys x heq.2 y hy

/-- 4. Soundness theorem certifying zero-3AP Cap-Set from bitmask check. -/
theorem isCapSet_of_maskCert (n : Nat) (A : List Nat) (mask : Nat)
    (hMask : mask = listToMask A)
    (hInc : isStrictlyIncNat A = true)
    (hBound : A.all (fun x => decide (x < 3 ^ n)) = true)
    (hCheck : checkPairsBit n mask A = true) :
    isCapSet n A := by
  subst hMask
  have hlt : ∀ x ∈ A, x < 3 ^ n := fun x hx =>
    of_decide_eq_true (List.all_eq_true.mp hBound x hx)
  refine ⟨strictlyIncNat_nodup A hInc, hlt, ?_⟩
  intro x hx y hy z hz hap
  by_cases hxy : x = y
  · have hzx : z = x := by
      apply eq_of_coord3_eq n z x (hlt z hz) (hlt x hx)
      intro i; have hi := hap i; subst hxy
      have hcx : coord3 x i.val < 3 := Nat.mod_lt _ (by decide)
      have hcz : coord3 z i.val < 3 := Nat.mod_lt _ (by decide)
      omega
    exact ⟨hxy, hxy.symm.trans hzx.symm⟩
  · have hz_neg : z = negSum3 n x y := by
      apply eq_of_coord3_eq n z (negSum3 n x y) (hlt z hz) (negSum3_lt n x y)
      intro i; rw [coord3_negSum3 n x y i]; have hi := hap i
      have hcx : coord3 x i.val < 3 := Nat.mod_lt _ (by decide)
      have hcy : coord3 y i.val < 3 := Nat.mod_lt _ (by decide)
      have hcz : coord3 z i.val < 3 := Nat.mod_lt _ (by decide)
      omega
    have hbit : (listToMask A / 2 ^ z) % 2 = 1 := listToMask_bit_of_mem A hInc z hz
    rcases Nat.lt_trichotomy x y with hlt_xy | heq_xy | hgt_xy
    · obtain ⟨xs, ys, hEq, hy_ys⟩ := strictlyIncNat_pair_order A hInc x hx y hy hlt_xy
      have hne := checkPairsBit_pair n (listToMask A) A hCheck xs ys x hEq y hy_ys
      rw [← hz_neg] at hne; exact absurd hbit hne
    · exact absurd heq_xy hxy
    · obtain ⟨xs, ys, hEq, hx_ys⟩ := strictlyIncNat_pair_order A hInc y hy x hx hgt_xy
      have hne := checkPairsBit_pair n (listToMask A) A hCheck xs ys y hEq x hx_ys
      rw [negSum3_comm, ← hz_neg] at hne; exact absurd hbit hne

def cap7Mask : Nat := 7975191926016389743898660748586083082681453510779820226866275917517653518109515686805955024370250452852020875820430326039971065803775508866634965727336700673673702517581129678014584365702706641412687122319918303117751144737320513969535675146396563872223922534048004710532479546187414923014721894078927512546147220218912139275816367057650879729150063089556208257480325354499126573938185782261842920480667979251958196814402438496538571375776

def c7b0 : List Nat := [5, 7, 10, 16, 20, 23, 30, 34, 46, 47, 52, 59, 60, 64, 65]
def c7b1 : List Nat := [68, 87, 93, 111, 114, 117, 125, 126, 140, 143, 148, 149, 159, 165, 186]
def c7b2 : List Nat := [193, 196, 201, 214, 215, 219, 222, 225, 234, 238, 244, 245, 273, 286, 287]
def c7b3 : List Nat := [292, 295, 297, 299, 315, 321, 323, 346, 350, 354, 357, 360, 368, 369, 387]
def c7b4 : List Nat := [393, 395, 396, 398, 406, 425, 433, 434, 439, 444, 448, 461, 472, 475, 476]
def c7b5 : List Nat := [484, 487, 488, 513, 514, 522, 525, 526, 546, 554, 557, 562, 563, 569, 577]
def c7b6 : List Nat := [595, 608, 616, 617, 620, 622, 623, 626, 644, 645, 661, 665, 684, 685, 693]
def c7b7 : List Nat := [696, 697, 705, 708, 711, 720, 724, 732, 735, 738, 742, 743, 747, 754, 755]
def c7b8 : List Nat := [772, 773, 778, 780, 795, 800, 805, 806, 818, 823, 829, 830, 837, 839, 841]
def c7b9 : List Nat := [856, 865, 866, 867, 887, 895, 901, 902, 917, 919, 920, 924, 934, 945, 946]
def c7b10 : List Nat := [953, 956, 987, 989, 993, 994, 1006, 1018, 1019, 1023, 1035, 1039, 1045, 1047, 1055]
def c7b11 : List Nat := [1056, 1063, 1068, 1080, 1082, 1084, 1099, 1107, 1111, 1117, 1119, 1140, 1147, 1151, 1155]
def c7b12 : List Nat := [1165, 1167, 1186, 1187, 1195, 1198, 1200, 1212, 1230, 1232, 1236, 1237, 1253, 1257, 1260]
def c7b13 : List Nat := [1268, 1274, 1279, 1280, 1281, 1299, 1311, 1318, 1322, 1328, 1335, 1343, 1347, 1353, 1358]
def c7b14 : List Nat := [1363, 1364, 1378, 1383, 1397, 1398, 1404, 1412, 1424, 1428, 1431, 1432, 1439, 1442, 1458]
def cap7Blocks : List (List Nat) := [c7b0, c7b1, c7b2, c7b3, c7b4, c7b5, c7b6, c7b7, c7b8, c7b9, c7b10, c7b11, c7b12, c7b13, c7b14]
def cap7Flat : List Nat := (c7b0 ++ (c7b1 ++ (c7b2 ++ (c7b3 ++ (c7b4 ++ (c7b5 ++ (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))))))))))))))
def cap7Pts : List Nat := cap7Flat

private theorem chk7_self_0 : checkPairsBit 7 cap7Mask c7b0 = true := by decide
private theorem chk7_self_1 : checkPairsBit 7 cap7Mask c7b1 = true := by decide
private theorem chk7_self_2 : checkPairsBit 7 cap7Mask c7b2 = true := by decide
private theorem chk7_self_3 : checkPairsBit 7 cap7Mask c7b3 = true := by decide
private theorem chk7_self_4 : checkPairsBit 7 cap7Mask c7b4 = true := by decide
private theorem chk7_self_5 : checkPairsBit 7 cap7Mask c7b5 = true := by decide
private theorem chk7_self_6 : checkPairsBit 7 cap7Mask c7b6 = true := by decide
private theorem chk7_self_7 : checkPairsBit 7 cap7Mask c7b7 = true := by decide
private theorem chk7_self_8 : checkPairsBit 7 cap7Mask c7b8 = true := by decide
private theorem chk7_self_9 : checkPairsBit 7 cap7Mask c7b9 = true := by decide
private theorem chk7_self_10 : checkPairsBit 7 cap7Mask c7b10 = true := by decide
private theorem chk7_self_11 : checkPairsBit 7 cap7Mask c7b11 = true := by decide
private theorem chk7_self_12 : checkPairsBit 7 cap7Mask c7b12 = true := by decide
private theorem chk7_self_13 : checkPairsBit 7 cap7Mask c7b13 = true := by decide
private theorem chk7_self_14 : checkPairsBit 7 cap7Mask c7b14 = true := by decide
private theorem chk7_cross_0 : ([c7b1, c7b2, c7b3, c7b4, c7b5, c7b6, c7b7, c7b8, c7b9, c7b10, c7b11, c7b12, c7b13, c7b14].all (fun b2 => checkBlockCross 7 cap7Mask c7b0 b2)) = true := by decide
private theorem chk7_cross_1 : ([c7b2, c7b3, c7b4, c7b5, c7b6, c7b7, c7b8, c7b9, c7b10, c7b11, c7b12, c7b13, c7b14].all (fun b2 => checkBlockCross 7 cap7Mask c7b1 b2)) = true := by decide
private theorem chk7_cross_2 : ([c7b3, c7b4, c7b5, c7b6, c7b7, c7b8, c7b9, c7b10, c7b11, c7b12, c7b13, c7b14].all (fun b2 => checkBlockCross 7 cap7Mask c7b2 b2)) = true := by decide
private theorem chk7_cross_3 : ([c7b4, c7b5, c7b6, c7b7, c7b8, c7b9, c7b10, c7b11, c7b12, c7b13, c7b14].all (fun b2 => checkBlockCross 7 cap7Mask c7b3 b2)) = true := by decide
private theorem chk7_cross_4 : ([c7b5, c7b6, c7b7, c7b8, c7b9, c7b10, c7b11, c7b12, c7b13, c7b14].all (fun b2 => checkBlockCross 7 cap7Mask c7b4 b2)) = true := by decide
private theorem chk7_cross_5 : ([c7b6, c7b7, c7b8, c7b9, c7b10, c7b11, c7b12, c7b13, c7b14].all (fun b2 => checkBlockCross 7 cap7Mask c7b5 b2)) = true := by decide
private theorem chk7_cross_6 : ([c7b7, c7b8, c7b9, c7b10, c7b11, c7b12, c7b13, c7b14].all (fun b2 => checkBlockCross 7 cap7Mask c7b6 b2)) = true := by decide
private theorem chk7_cross_7 : ([c7b8, c7b9, c7b10, c7b11, c7b12, c7b13, c7b14].all (fun b2 => checkBlockCross 7 cap7Mask c7b7 b2)) = true := by decide
private theorem chk7_cross_8 : ([c7b9, c7b10, c7b11, c7b12, c7b13, c7b14].all (fun b2 => checkBlockCross 7 cap7Mask c7b8 b2)) = true := by decide
private theorem chk7_cross_9 : ([c7b10, c7b11, c7b12, c7b13, c7b14].all (fun b2 => checkBlockCross 7 cap7Mask c7b9 b2)) = true := by decide
private theorem chk7_cross_10 : ([c7b11, c7b12, c7b13, c7b14].all (fun b2 => checkBlockCross 7 cap7Mask c7b10 b2)) = true := by decide
private theorem chk7_cross_11 : ([c7b12, c7b13, c7b14].all (fun b2 => checkBlockCross 7 cap7Mask c7b11 b2)) = true := by decide
private theorem chk7_cross_12 : ([c7b13, c7b14].all (fun b2 => checkBlockCross 7 cap7Mask c7b12 b2)) = true := by decide
private theorem chk7_cross_13 : ([c7b14].all (fun b2 => checkBlockCross 7 cap7Mask c7b13 b2)) = true := by decide
def m7b0 : Nat := listToMask c7b0
def m7b1 : Nat := listToMask c7b1
def m7b2 : Nat := listToMask c7b2
def m7b3 : Nat := listToMask c7b3
def m7b4 : Nat := listToMask c7b4
def m7b5 : Nat := listToMask c7b5
def m7b6 : Nat := listToMask c7b6
def m7b7 : Nat := listToMask c7b7
def m7b8 : Nat := listToMask c7b8
def m7b9 : Nat := listToMask c7b9
def m7b10 : Nat := listToMask c7b10
def m7b11 : Nat := listToMask c7b11
def m7b12 : Nat := listToMask c7b12
def m7b13 : Nat := listToMask c7b13
def m7b14 : Nat := listToMask c7b14
private theorem len7_b0 : c7b0.length = 15 := by decide
private theorem inc7_b0 : isStrictlyIncNat c7b0 = true := by decide
private theorem bnd7_b0 : c7b0.all (fun x => decide (x < 3 ^ 7)) = true := by decide
private theorem len7_b1 : c7b1.length = 15 := by decide
private theorem inc7_b1 : isStrictlyIncNat c7b1 = true := by decide
private theorem bnd7_b1 : c7b1.all (fun x => decide (x < 3 ^ 7)) = true := by decide
private theorem len7_b2 : c7b2.length = 15 := by decide
private theorem inc7_b2 : isStrictlyIncNat c7b2 = true := by decide
private theorem bnd7_b2 : c7b2.all (fun x => decide (x < 3 ^ 7)) = true := by decide
private theorem len7_b3 : c7b3.length = 15 := by decide
private theorem inc7_b3 : isStrictlyIncNat c7b3 = true := by decide
private theorem bnd7_b3 : c7b3.all (fun x => decide (x < 3 ^ 7)) = true := by decide
private theorem len7_b4 : c7b4.length = 15 := by decide
private theorem inc7_b4 : isStrictlyIncNat c7b4 = true := by decide
private theorem bnd7_b4 : c7b4.all (fun x => decide (x < 3 ^ 7)) = true := by decide
private theorem len7_b5 : c7b5.length = 15 := by decide
private theorem inc7_b5 : isStrictlyIncNat c7b5 = true := by decide
private theorem bnd7_b5 : c7b5.all (fun x => decide (x < 3 ^ 7)) = true := by decide
private theorem len7_b6 : c7b6.length = 15 := by decide
private theorem inc7_b6 : isStrictlyIncNat c7b6 = true := by decide
private theorem bnd7_b6 : c7b6.all (fun x => decide (x < 3 ^ 7)) = true := by decide
private theorem len7_b7 : c7b7.length = 15 := by decide
private theorem inc7_b7 : isStrictlyIncNat c7b7 = true := by decide
private theorem bnd7_b7 : c7b7.all (fun x => decide (x < 3 ^ 7)) = true := by decide
private theorem len7_b8 : c7b8.length = 15 := by decide
private theorem inc7_b8 : isStrictlyIncNat c7b8 = true := by decide
private theorem bnd7_b8 : c7b8.all (fun x => decide (x < 3 ^ 7)) = true := by decide
private theorem len7_b9 : c7b9.length = 15 := by decide
private theorem inc7_b9 : isStrictlyIncNat c7b9 = true := by decide
private theorem bnd7_b9 : c7b9.all (fun x => decide (x < 3 ^ 7)) = true := by decide
private theorem len7_b10 : c7b10.length = 15 := by decide
private theorem inc7_b10 : isStrictlyIncNat c7b10 = true := by decide
private theorem bnd7_b10 : c7b10.all (fun x => decide (x < 3 ^ 7)) = true := by decide
private theorem len7_b11 : c7b11.length = 15 := by decide
private theorem inc7_b11 : isStrictlyIncNat c7b11 = true := by decide
private theorem bnd7_b11 : c7b11.all (fun x => decide (x < 3 ^ 7)) = true := by decide
private theorem len7_b12 : c7b12.length = 15 := by decide
private theorem inc7_b12 : isStrictlyIncNat c7b12 = true := by decide
private theorem bnd7_b12 : c7b12.all (fun x => decide (x < 3 ^ 7)) = true := by decide
private theorem len7_b13 : c7b13.length = 15 := by decide
private theorem inc7_b13 : isStrictlyIncNat c7b13 = true := by decide
private theorem bnd7_b13 : c7b13.all (fun x => decide (x < 3 ^ 7)) = true := by decide
private theorem len7_b14 : c7b14.length = 15 := by decide
private theorem inc7_b14 : isStrictlyIncNat c7b14 = true := by decide
private theorem bnd7_b14 : c7b14.all (fun x => decide (x < 3 ^ 7)) = true := by decide
private theorem cap7_flatten_eq : cap7Blocks.flatten = cap7Pts := by
  unfold cap7Blocks cap7Pts cap7Flat
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]

private theorem listToMask_append : ∀ xs ys : List Nat,
    listToMask (xs ++ ys) = listToMask xs + listToMask ys
  | [], ys => by simp [listToMask]
  | x :: xs, ys => by
    have ih := listToMask_append xs ys
    simp only [List.cons_append, listToMask, ih, Nat.add_assoc]

private theorem isStrictlyIncNat_append_of_bounds :
    ∀ (xs ys : List Nat),
      isStrictlyIncNat xs = true → isStrictlyIncNat ys = true →
      (∀ x ∈ xs, ∀ y ∈ ys, x < y) →
      isStrictlyIncNat (xs ++ ys) = true
  | [], ys, _, hys, _ => hys
  | [x], [], _, _, _ => by simp [isStrictlyIncNat]
  | [x], y :: ys, _, hys, hlt => by
    simp only [List.singleton_append, isStrictlyIncNat, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hlt x List.mem_cons_self y List.mem_cons_self, hys⟩
  | x :: x2 :: xs, ys, hxs, hys, hlt => by
    simp only [isStrictlyIncNat, Bool.and_eq_true, decide_eq_true_eq] at hxs
    simp only [List.cons_append, isStrictlyIncNat, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hxs.1, isStrictlyIncNat_append_of_bounds (x2 :: xs) ys hxs.2 hys ?_⟩
    intro a ha b hb
    exact hlt a (List.mem_cons_of_mem x ha) b hb

private theorem cap7_blocks_inc : isStrictlyIncNat cap7Pts = true := by
  have hb : ∀ (xs ys : List Nat) (hi lo : Nat),
      xs.all (fun x => decide (x ≤ hi)) = true →
      ys.all (fun y => decide (lo ≤ y)) = true →
      hi < lo →
      ∀ x ∈ xs, ∀ y ∈ ys, x < y := by
    intro xs ys hi lo h1 h2 hhl x hx y hy
    have hx' := of_decide_eq_true (List.all_eq_true.mp h1 x hx)
    have hy' := of_decide_eq_true (List.all_eq_true.mp h2 y hy)
    omega
  unfold cap7Pts cap7Flat
  have hmax0 : c7b0.all (fun x => decide (x ≤ 65)) = true := by decide
  have hmin0 : c7b1.all (fun y => decide (68 ≤ y)) = true := by decide
  have hmax1 : c7b1.all (fun x => decide (x ≤ 186)) = true := by decide
  have hmin1 : c7b2.all (fun y => decide (193 ≤ y)) = true := by decide
  have hmax2 : c7b2.all (fun x => decide (x ≤ 287)) = true := by decide
  have hmin2 : c7b3.all (fun y => decide (292 ≤ y)) = true := by decide
  have hmax3 : c7b3.all (fun x => decide (x ≤ 387)) = true := by decide
  have hmin3 : c7b4.all (fun y => decide (393 ≤ y)) = true := by decide
  have hmax4 : c7b4.all (fun x => decide (x ≤ 476)) = true := by decide
  have hmin4 : c7b5.all (fun y => decide (484 ≤ y)) = true := by decide
  have hmax5 : c7b5.all (fun x => decide (x ≤ 577)) = true := by decide
  have hmin5 : c7b6.all (fun y => decide (595 ≤ y)) = true := by decide
  have hmax6 : c7b6.all (fun x => decide (x ≤ 693)) = true := by decide
  have hmin6 : c7b7.all (fun y => decide (696 ≤ y)) = true := by decide
  have hmax7 : c7b7.all (fun x => decide (x ≤ 755)) = true := by decide
  have hmin7 : c7b8.all (fun y => decide (772 ≤ y)) = true := by decide
  have hmax8 : c7b8.all (fun x => decide (x ≤ 841)) = true := by decide
  have hmin8 : c7b9.all (fun y => decide (856 ≤ y)) = true := by decide
  have hmax9 : c7b9.all (fun x => decide (x ≤ 946)) = true := by decide
  have hmin9 : c7b10.all (fun y => decide (953 ≤ y)) = true := by decide
  have hmax10 : c7b10.all (fun x => decide (x ≤ 1055)) = true := by decide
  have hmin10 : c7b11.all (fun y => decide (1056 ≤ y)) = true := by decide
  have hmax11 : c7b11.all (fun x => decide (x ≤ 1155)) = true := by decide
  have hmin11 : c7b12.all (fun y => decide (1165 ≤ y)) = true := by decide
  have hmax12 : c7b12.all (fun x => decide (x ≤ 1260)) = true := by decide
  have hmin12 : c7b13.all (fun y => decide (1268 ≤ y)) = true := by decide
  have hmax13 : c7b13.all (fun x => decide (x ≤ 1358)) = true := by decide
  have hmin13 : c7b14.all (fun y => decide (1363 ≤ y)) = true := by decide
  have hinc13 : isStrictlyIncNat (c7b13 ++ c7b14) = true :=
    isStrictlyIncNat_append_of_bounds c7b13 c7b14 inc7_b13 inc7_b14 (hb _ _ 1358 1363 hmax13 hmin13 (by decide))
  have htail_min12 : (c7b13 ++ c7b14).all (fun y => decide (1268 ≤ y)) = true := by
    rw [List.all_append, Bool.and_eq_true]; exact ⟨hmin12, by decide⟩
  have hinc12 : isStrictlyIncNat (c7b12 ++ (c7b13 ++ c7b14)) = true :=
    isStrictlyIncNat_append_of_bounds c7b12 (c7b13 ++ c7b14) inc7_b12 hinc13 (hb _ _ 1260 1268 hmax12 htail_min12 (by decide))
  have htail_min11 : (c7b12 ++ (c7b13 ++ c7b14)).all (fun y => decide (1165 ≤ y)) = true := by
    rw [List.all_append, Bool.and_eq_true]; exact ⟨hmin11, by have hm : (c7b13 ++ c7b14).all (fun y => decide (1268 ≤ y)) = true := htail_min12; rw [List.all_eq_true] at hm ⊢; intro y hy; have := of_decide_eq_true (hm y hy); exact decide_eq_true (by omega)⟩
  have hinc11 : isStrictlyIncNat (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))) = true :=
    isStrictlyIncNat_append_of_bounds c7b11 (c7b12 ++ (c7b13 ++ c7b14)) inc7_b11 hinc12 (hb _ _ 1155 1165 hmax11 htail_min11 (by decide))
  have htail_min10 : (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))).all (fun y => decide (1056 ≤ y)) = true := by
    rw [List.all_append, Bool.and_eq_true]; exact ⟨hmin10, by have hm : (c7b12 ++ (c7b13 ++ c7b14)).all (fun y => decide (1165 ≤ y)) = true := htail_min11; rw [List.all_eq_true] at hm ⊢; intro y hy; have := of_decide_eq_true (hm y hy); exact decide_eq_true (by omega)⟩
  have hinc10 : isStrictlyIncNat (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14)))) = true :=
    isStrictlyIncNat_append_of_bounds c7b10 (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))) inc7_b10 hinc11 (hb _ _ 1055 1056 hmax10 htail_min10 (by decide))
  have htail_min9 : (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14)))).all (fun y => decide (953 ≤ y)) = true := by
    rw [List.all_append, Bool.and_eq_true]; exact ⟨hmin9, by have hm : (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))).all (fun y => decide (1056 ≤ y)) = true := htail_min10; rw [List.all_eq_true] at hm ⊢; intro y hy; have := of_decide_eq_true (hm y hy); exact decide_eq_true (by omega)⟩
  have hinc9 : isStrictlyIncNat (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))))) = true :=
    isStrictlyIncNat_append_of_bounds c7b9 (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14)))) inc7_b9 hinc10 (hb _ _ 946 953 hmax9 htail_min9 (by decide))
  have htail_min8 : (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))))).all (fun y => decide (856 ≤ y)) = true := by
    rw [List.all_append, Bool.and_eq_true]; exact ⟨hmin8, by have hm : (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14)))).all (fun y => decide (953 ≤ y)) = true := htail_min9; rw [List.all_eq_true] at hm ⊢; intro y hy; have := of_decide_eq_true (hm y hy); exact decide_eq_true (by omega)⟩
  have hinc8 : isStrictlyIncNat (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14)))))) = true :=
    isStrictlyIncNat_append_of_bounds c7b8 (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))))) inc7_b8 hinc9 (hb _ _ 841 856 hmax8 htail_min8 (by decide))
  have htail_min7 : (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14)))))).all (fun y => decide (772 ≤ y)) = true := by
    rw [List.all_append, Bool.and_eq_true]; exact ⟨hmin7, by have hm : (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))))).all (fun y => decide (856 ≤ y)) = true := htail_min8; rw [List.all_eq_true] at hm ⊢; intro y hy; have := of_decide_eq_true (hm y hy); exact decide_eq_true (by omega)⟩
  have hinc7 : isStrictlyIncNat (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))))))) = true :=
    isStrictlyIncNat_append_of_bounds c7b7 (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14)))))) inc7_b7 hinc8 (hb _ _ 755 772 hmax7 htail_min7 (by decide))
  have htail_min6 : (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))))))).all (fun y => decide (696 ≤ y)) = true := by
    rw [List.all_append, Bool.and_eq_true]; exact ⟨hmin6, by have hm : (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14)))))).all (fun y => decide (772 ≤ y)) = true := htail_min7; rw [List.all_eq_true] at hm ⊢; intro y hy; have := of_decide_eq_true (hm y hy); exact decide_eq_true (by omega)⟩
  have hinc6 : isStrictlyIncNat (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14)))))))) = true :=
    isStrictlyIncNat_append_of_bounds c7b6 (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))))))) inc7_b6 hinc7 (hb _ _ 693 696 hmax6 htail_min6 (by decide))
  have htail_min5 : (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14)))))))).all (fun y => decide (595 ≤ y)) = true := by
    rw [List.all_append, Bool.and_eq_true]; exact ⟨hmin5, by have hm : (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))))))).all (fun y => decide (696 ≤ y)) = true := htail_min6; rw [List.all_eq_true] at hm ⊢; intro y hy; have := of_decide_eq_true (hm y hy); exact decide_eq_true (by omega)⟩
  have hinc5 : isStrictlyIncNat (c7b5 ++ (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))))))))) = true :=
    isStrictlyIncNat_append_of_bounds c7b5 (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14)))))))) inc7_b5 hinc6 (hb _ _ 577 595 hmax5 htail_min5 (by decide))
  have htail_min4 : (c7b5 ++ (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))))))))).all (fun y => decide (484 ≤ y)) = true := by
    rw [List.all_append, Bool.and_eq_true]; exact ⟨hmin4, by have hm : (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14)))))))).all (fun y => decide (595 ≤ y)) = true := htail_min5; rw [List.all_eq_true] at hm ⊢; intro y hy; have := of_decide_eq_true (hm y hy); exact decide_eq_true (by omega)⟩
  have hinc4 : isStrictlyIncNat (c7b4 ++ (c7b5 ++ (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14)))))))))) = true :=
    isStrictlyIncNat_append_of_bounds c7b4 (c7b5 ++ (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))))))))) inc7_b4 hinc5 (hb _ _ 476 484 hmax4 htail_min4 (by decide))
  have htail_min3 : (c7b4 ++ (c7b5 ++ (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14)))))))))).all (fun y => decide (393 ≤ y)) = true := by
    rw [List.all_append, Bool.and_eq_true]; exact ⟨hmin3, by have hm : (c7b5 ++ (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))))))))).all (fun y => decide (484 ≤ y)) = true := htail_min4; rw [List.all_eq_true] at hm ⊢; intro y hy; have := of_decide_eq_true (hm y hy); exact decide_eq_true (by omega)⟩
  have hinc3 : isStrictlyIncNat (c7b3 ++ (c7b4 ++ (c7b5 ++ (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))))))))))) = true :=
    isStrictlyIncNat_append_of_bounds c7b3 (c7b4 ++ (c7b5 ++ (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14)))))))))) inc7_b3 hinc4 (hb _ _ 387 393 hmax3 htail_min3 (by decide))
  have htail_min2 : (c7b3 ++ (c7b4 ++ (c7b5 ++ (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))))))))))).all (fun y => decide (292 ≤ y)) = true := by
    rw [List.all_append, Bool.and_eq_true]; exact ⟨hmin2, by have hm : (c7b4 ++ (c7b5 ++ (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14)))))))))).all (fun y => decide (393 ≤ y)) = true := htail_min3; rw [List.all_eq_true] at hm ⊢; intro y hy; have := of_decide_eq_true (hm y hy); exact decide_eq_true (by omega)⟩
  have hinc2 : isStrictlyIncNat (c7b2 ++ (c7b3 ++ (c7b4 ++ (c7b5 ++ (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14)))))))))))) = true :=
    isStrictlyIncNat_append_of_bounds c7b2 (c7b3 ++ (c7b4 ++ (c7b5 ++ (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))))))))))) inc7_b2 hinc3 (hb _ _ 287 292 hmax2 htail_min2 (by decide))
  have htail_min1 : (c7b2 ++ (c7b3 ++ (c7b4 ++ (c7b5 ++ (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14)))))))))))).all (fun y => decide (193 ≤ y)) = true := by
    rw [List.all_append, Bool.and_eq_true]; exact ⟨hmin1, by have hm : (c7b3 ++ (c7b4 ++ (c7b5 ++ (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))))))))))).all (fun y => decide (292 ≤ y)) = true := htail_min2; rw [List.all_eq_true] at hm ⊢; intro y hy; have := of_decide_eq_true (hm y hy); exact decide_eq_true (by omega)⟩
  have hinc1 : isStrictlyIncNat (c7b1 ++ (c7b2 ++ (c7b3 ++ (c7b4 ++ (c7b5 ++ (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))))))))))))) = true :=
    isStrictlyIncNat_append_of_bounds c7b1 (c7b2 ++ (c7b3 ++ (c7b4 ++ (c7b5 ++ (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14)))))))))))) inc7_b1 hinc2 (hb _ _ 186 193 hmax1 htail_min1 (by decide))
  have htail_min0 : (c7b1 ++ (c7b2 ++ (c7b3 ++ (c7b4 ++ (c7b5 ++ (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))))))))))))).all (fun y => decide (68 ≤ y)) = true := by
    rw [List.all_append, Bool.and_eq_true]; exact ⟨hmin0, by have hm : (c7b2 ++ (c7b3 ++ (c7b4 ++ (c7b5 ++ (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14)))))))))))).all (fun y => decide (193 ≤ y)) = true := htail_min1; rw [List.all_eq_true] at hm ⊢; intro y hy; have := of_decide_eq_true (hm y hy); exact decide_eq_true (by omega)⟩
  have hinc0 : isStrictlyIncNat (c7b0 ++ (c7b1 ++ (c7b2 ++ (c7b3 ++ (c7b4 ++ (c7b5 ++ (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14)))))))))))))) = true :=
    isStrictlyIncNat_append_of_bounds c7b0 (c7b1 ++ (c7b2 ++ (c7b3 ++ (c7b4 ++ (c7b5 ++ (c7b6 ++ (c7b7 ++ (c7b8 ++ (c7b9 ++ (c7b10 ++ (c7b11 ++ (c7b12 ++ (c7b13 ++ c7b14))))))))))))) inc7_b0 hinc1 (hb _ _ 65 68 hmax0 htail_min0 (by decide))
  exact hinc0

private theorem listToMask_blocks_sum :
    listToMask cap7Pts = m7b0 + m7b1 + m7b2 + m7b3 + m7b4 + m7b5 + m7b6 + m7b7 + m7b8 + m7b9 + m7b10 + m7b11 + m7b12 + m7b13 + m7b14 := by
  unfold cap7Pts cap7Flat
  simp only [listToMask_append, Nat.add_assoc]
  rfl

private theorem cap7_mask_eq : cap7Mask = listToMask cap7Pts := by
  rw [listToMask_blocks_sum]
  decide

private theorem cap7_all_blocks_ok : checkBlocksAll 7 cap7Mask cap7Blocks = true := by
  unfold cap7Blocks
  unfold checkBlocksAll; rw [chk7_self_0, chk7_cross_0]; simp only [Bool.and_self, Bool.true_and]
  unfold checkBlocksAll; rw [chk7_self_1, chk7_cross_1]; simp only [Bool.and_self, Bool.true_and]
  unfold checkBlocksAll; rw [chk7_self_2, chk7_cross_2]; simp only [Bool.and_self, Bool.true_and]
  unfold checkBlocksAll; rw [chk7_self_3, chk7_cross_3]; simp only [Bool.and_self, Bool.true_and]
  unfold checkBlocksAll; rw [chk7_self_4, chk7_cross_4]; simp only [Bool.and_self, Bool.true_and]
  unfold checkBlocksAll; rw [chk7_self_5, chk7_cross_5]; simp only [Bool.and_self, Bool.true_and]
  unfold checkBlocksAll; rw [chk7_self_6, chk7_cross_6]; simp only [Bool.and_self, Bool.true_and]
  unfold checkBlocksAll; rw [chk7_self_7, chk7_cross_7]; simp only [Bool.and_self, Bool.true_and]
  unfold checkBlocksAll; rw [chk7_self_8, chk7_cross_8]; simp only [Bool.and_self, Bool.true_and]
  unfold checkBlocksAll; rw [chk7_self_9, chk7_cross_9]; simp only [Bool.and_self, Bool.true_and]
  unfold checkBlocksAll; rw [chk7_self_10, chk7_cross_10]; simp only [Bool.and_self, Bool.true_and]
  unfold checkBlocksAll; rw [chk7_self_11, chk7_cross_11]; simp only [Bool.and_self, Bool.true_and]
  unfold checkBlocksAll; rw [chk7_self_12, chk7_cross_12]; simp only [Bool.and_self, Bool.true_and]
  unfold checkBlocksAll; rw [chk7_self_13, chk7_cross_13]; simp only [Bool.and_self, Bool.true_and]
  unfold checkBlocksAll; rw [chk7_self_14]; rfl

private theorem cap7_len_ok : cap7Pts.length = 225 := by
  unfold cap7Pts cap7Flat
  simp only [List.length_append,
    len7_b0, len7_b1, len7_b2, len7_b3, len7_b4, len7_b5, len7_b6, len7_b7,
    len7_b8, len7_b9, len7_b10, len7_b11, len7_b12, len7_b13, len7_b14]

private theorem cap7_bnd_ok : cap7Pts.all (fun x => decide (x < 3 ^ 7)) = true := by
  unfold cap7Pts cap7Flat
  simp only [List.all_append,
    bnd7_b0, bnd7_b1, bnd7_b2, bnd7_b3, bnd7_b4, bnd7_b5, bnd7_b6, bnd7_b7,
    bnd7_b8, bnd7_b9, bnd7_b10, bnd7_b11, bnd7_b12, bnd7_b13, bnd7_b14, Bool.and_self]

/-- 5. Certified `F_3^7` Cap-Set of size `225 > 224` (breaking 2-slice bound `2*112 = 224`). -/
theorem cap7_witness_225 : cap7Pts.length = 225 ∧ isCapSet 7 cap7Pts := by
  have hCheck : checkPairsBit 7 cap7Mask cap7Pts = true := by
    rw [← cap7_flatten_eq]
    exact checkPairsBit_of_blocks 7 cap7Mask cap7Blocks cap7_all_blocks_ok
  exact ⟨cap7_len_ok, isCapSet_of_maskCert 7 cap7Pts cap7Mask cap7_mask_eq cap7_blocks_inc cap7_bnd_ok hCheck⟩


/-! ## Section 2: Exact Schur Number Witnesses (`S(4) = 44`, `S(5) = 160`) -/

def IsSumFreeColoring (k bound : Nat) (col : Nat → Nat) : Prop :=
  (∀ x : Nat, 1 ≤ x → x ≤ bound → col x < k) ∧
  ∀ x y z : Nat, 1 ≤ x → 1 ≤ y → x + y = z → z ≤ bound →
    ¬ (col x = col y ∧ col y = col z)

private theorem isSumFree_of_pow2 (k bound d : Nat) (col : Nat → Nat)
    (hBound : bound < 2 ^ d)
    (hCol : forallPow2 (fun x => if 1 ≤ x && x ≤ bound then decide (col x < k) else true) d 0 = true)
    (hTri : forallPow2 (fun x =>
      if 1 ≤ x && x ≤ bound then
        forallPow2 (fun y =>
          if 1 ≤ y && x + y ≤ bound then !(col x == col y && col y == col (x + y))
          else true) d 0
      else true) d 0 = true) :
    IsSumFreeColoring k bound col := by
  refine ⟨?_, ?_⟩
  · intro x hx1 hx2
    have h := forallPow2_sound _ d 0 hCol x (Nat.zero_le x) (by omega)
    rw [decide_eq_true hx1, decide_eq_true hx2] at h
    simp only [Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h
    exact h
  · intro x y z hx hy hsum hz ⟨h1, h2⟩
    subst hsum
    have hxlt : x < 0 + 2 ^ d := by omega
    have hylt : y < 0 + 2 ^ d := by omega
    have hrow := forallPow2_sound _ d 0 hTri x (Nat.zero_le x) hxlt
    have hxle : x ≤ bound := by omega
    rw [decide_eq_true hx, decide_eq_true hxle] at hrow
    simp only [Bool.and_self, ↓reduceIte] at hrow
    have hcell := forallPow2_sound _ d 0 hrow y (Nat.zero_le y) hylt
    rw [decide_eq_true hy, decide_eq_true hz] at hcell
    simp only [Bool.and_self, ↓reduceIte, h1, h2, beq_self_eq_true, Bool.not_true] at hcell
    contradiction

def schur4Mask : Nat := 291450047608750301760279792
def schur4Col (n : Nat) : Nat := (schur4Mask >>> (2 * n)) &&& 3

/-- 6. Certified Schur witness `S(4) >= 44` (`4`-coloring of `{1..44}` with zero monochromatic `x+y=z`). -/
theorem schur4_witness_44 : IsSumFreeColoring 4 44 schur4Col := by
  refine isSumFree_of_pow2 4 44 6 schur4Col (by decide) (by decide) (by decide)

def schur5Mask : Nat := 4068726824517822343189652137244617532098395527259360462748538292325486320777133695690511518743265961864511728928523426703664488514318888520988296
def schur5Col (n : Nat) : Nat := (schur5Mask >>> (3 * n)) &&& 7

/-- 7. Certified landmark Schur witness `S(5) >= 160` (`5`-coloring of `{1..160}` with zero monochromatic `x+y=z`). -/
theorem schur5_witness_160 : IsSumFreeColoring 5 160 schur5Col := by
  refine isSumFree_of_pow2 5 160 8 schur5Col (by decide) (by decide) (by decide)


/-! ## Section 3: Exact Ramsey Witness Graphs (`R(4,4) > 17`, `R(4,5) > 24`, `R(5,5) > 41`) -/

def IsSymSimpleGraph (n : Nat) (adj : Nat → Nat → Bool) : Prop :=
  (∀ u : Nat, u < n → adj u u = false) ∧
  (∀ u v : Nat, u < n → v < n → adj u v = adj v u)

def HasClique4 (n : Nat) (adj : Nat → Nat → Bool) : Prop :=
  ∃ a b c d : Nat, a < b ∧ b < c ∧ c < d ∧ d < n ∧
    adj a b = true ∧ adj a c = true ∧ adj a d = true ∧
    adj b c = true ∧ adj b d = true ∧ adj c d = true

def HasIndep4 (n : Nat) (adj : Nat → Nat → Bool) : Prop :=
  ∃ a b c d : Nat, a < b ∧ b < c ∧ c < d ∧ d < n ∧
    adj a b = false ∧ adj a c = false ∧ adj a d = false ∧
    adj b c = false ∧ adj b d = false ∧ adj c d = false

def HasClique5 (n : Nat) (adj : Nat → Nat → Bool) : Prop :=
  ∃ a b c d e : Nat, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < n ∧
    adj a b = true ∧ adj a c = true ∧ adj a d = true ∧ adj a e = true ∧
    adj b c = true ∧ adj b d = true ∧ adj b e = true ∧
    adj c d = true ∧ adj c e = true ∧ adj d e = true

def HasIndep5 (n : Nat) (adj : Nat → Nat → Bool) : Prop :=
  ∃ a b c d e : Nat, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < n ∧
    adj a b = false ∧ adj a c = false ∧ adj a d = false ∧ adj a e = false ∧
    adj b c = false ∧ adj b d = false ∧ adj b e = false ∧
    adj c d = false ∧ adj c e = false ∧ adj d e = false

def maskAdj (rows : List Nat) (u v : Nat) : Bool :=
  (rows.getD u 0).testBit v

private theorem symSimple_of_pow2 (n d : Nat) (rows : List Nat)
    (hBound : n ≤ 2 ^ d)
    (hIrref : forallPow2 (fun u => if u < n then !maskAdj rows u u else true) d 0 = true)
    (hSym : forallPow2 (fun u =>
      if u < n then
        forallPow2 (fun v => if v < n then maskAdj rows u v == maskAdj rows v u else true) d 0
      else true) d 0 = true) :
    IsSymSimpleGraph n (maskAdj rows) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    have h := forallPow2_sound _ d 0 hIrref u (Nat.zero_le u) (by omega)
    simp only [hu, ↓reduceIte, Bool.not_eq_true'] at h
    exact h
  · intro u v hu hv
    have hrow := forallPow2_sound _ d 0 hSym u (Nat.zero_le u) (by omega)
    simp only [hu, ↓reduceIte] at hrow
    have hcell := forallPow2_sound _ d 0 hrow v (Nat.zero_le v) (by omega)
    simp only [hv, ↓reduceIte, beq_iff_eq] at hcell
    exact hcell

def checkNo4At (d : Nat) (rows : List Nat) (a : Nat) : Bool :=
  let ma := (rows.getD a 0) >>> (a + 1) <<< (a + 1)
  forallMaskSet (fun b =>
    let mab := (ma &&& rows.getD b 0) >>> (b + 1) <<< (b + 1)
    forallMaskSet (fun c =>
      ((mab &&& rows.getD c 0) >>> (c + 1)) == 0) mab d 0) ma d 0

def checkNo5At (d : Nat) (rows : List Nat) (a : Nat) : Bool :=
  let ma := (rows.getD a 0) >>> (a + 1) <<< (a + 1)
  forallMaskSet (fun b =>
    let mab := (ma &&& rows.getD b 0) >>> (b + 1) <<< (b + 1)
    forallMaskSet (fun c =>
      let mabc := (mab &&& rows.getD c 0) >>> (c + 1) <<< (c + 1)
      forallMaskSet (fun dd =>
        ((mabc &&& rows.getD dd 0) >>> (dd + 1)) == 0) mabc d 0) mab d 0) ma d 0

private theorem testBit_shiftRight_shiftLeft (x k v : Nat) (hkv : k ≤ v) :
    ((x >>> k) <<< k).testBit v = x.testBit v := by
  rw [Nat.shiftLeft_eq, Nat.testBit_mul_two_pow]
  simp only [hkv, decide_true, Bool.true_and]
  rw [Nat.testBit_shiftRight]
  have heq : k + (v - k) = v := by omega
  rw [heq]

private theorem shiftRight_eq_zero_testBit {m k v : Nat} (hz : m >>> k = 0) (hkv : k ≤ v) :
    m.testBit v = false := by
  have h := congrArg (fun t => t.testBit (v - k)) hz
  rw [Nat.testBit_shiftRight, Nat.zero_testBit] at h
  have heq : k + (v - k) = v := by omega
  rwa [heq] at h

private theorem noClique4_of_check (n d : Nat) (rows : List Nat)
    (hn : n ≤ 2 ^ d)
    (hall : (List.range n).all (checkNo4At d rows) = true) :
    ¬ HasClique4 n (maskAdj rows) := by
  rintro ⟨a, b, c, dd, hab, hbc, hcd, hd, eab, eac, ead, ebc, ebd, ecd⟩
  have ha := List.all_eq_true.mp hall a (List.mem_range.mpr (by omega))
  unfold checkNo4At at ha
  dsimp only at ha
  let ma := (rows.getD a 0) >>> (a + 1) <<< (a + 1)
  have hma_b : ma.testBit b = true := by
    show ((rows.getD a 0) >>> (a + 1) <<< (a + 1)).testBit b = true
    rw [testBit_shiftRight_shiftLeft _ _ _ (by omega)]; exact eab
  have hb := forallMaskSet_sound _ ma d 0 ha b (Nat.zero_le b) (by omega) hma_b
  try dsimp only at hb
  let mab := (ma &&& rows.getD b 0) >>> (b + 1) <<< (b + 1)
  have hmab_c : mab.testBit c = true := by
    show (((rows.getD a 0) >>> (a + 1) <<< (a + 1) &&& rows.getD b 0) >>> (b + 1) <<< (b + 1)).testBit c = true
    rw [testBit_shiftRight_shiftLeft _ _ _ (by omega), Nat.testBit_and,
        testBit_shiftRight_shiftLeft _ _ _ (by omega)]
    exact Bool.and_eq_true_iff.mpr ⟨eac, ebc⟩
  have hc := forallMaskSet_sound _ mab d 0 hb c (Nat.zero_le c) (by omega) hmab_c
  try dsimp only at hc
  rw [beq_iff_eq] at hc
  have hfalse := shiftRight_eq_zero_testBit hc (by omega : c + 1 ≤ dd)
  rw [Nat.testBit_and, testBit_shiftRight_shiftLeft _ _ _ (by omega), Nat.testBit_and,
      testBit_shiftRight_shiftLeft _ _ _ (by omega)] at hfalse
  have htrue : (((rows.getD a 0).testBit dd && (rows.getD b 0).testBit dd) && (rows.getD c 0).testBit dd) = true := by
    change ((maskAdj rows a dd && maskAdj rows b dd) && maskAdj rows c dd) = true
    simp [ead, ebd, ecd]
  rw [htrue] at hfalse; contradiction

private theorem noClique5_of_check (n d : Nat) (rows : List Nat)
    (hn : n ≤ 2 ^ d)
    (hall : (List.range n).all (checkNo5At d rows) = true) :
    ¬ HasClique5 n (maskAdj rows) := by
  rintro ⟨a, b, c, dd, e, hab, hbc, hcd, hde, he,
          eab, eac, ead, eae, ebc, ebd, ebe, ecd, ece, ede⟩
  have ha := List.all_eq_true.mp hall a (List.mem_range.mpr (by omega))
  unfold checkNo5At at ha; dsimp only at ha
  let ma := (rows.getD a 0) >>> (a + 1) <<< (a + 1)
  have hma_b : ma.testBit b = true := by
    show ((rows.getD a 0) >>> (a + 1) <<< (a + 1)).testBit b = true
    rw [testBit_shiftRight_shiftLeft _ _ _ (by omega)]; exact eab
  have hb := forallMaskSet_sound _ ma d 0 ha b (Nat.zero_le b) (by omega) hma_b
  try dsimp only at hb
  let mab := (ma &&& rows.getD b 0) >>> (b + 1) <<< (b + 1)
  have hmab_c : mab.testBit c = true := by
    show (((rows.getD a 0) >>> (a + 1) <<< (a + 1) &&& rows.getD b 0) >>> (b + 1) <<< (b + 1)).testBit c = true
    rw [testBit_shiftRight_shiftLeft _ _ _ (by omega), Nat.testBit_and,
        testBit_shiftRight_shiftLeft _ _ _ (by omega)]
    exact Bool.and_eq_true_iff.mpr ⟨eac, ebc⟩
  have hc := forallMaskSet_sound _ mab d 0 hb c (Nat.zero_le c) (by omega) hmab_c
  try dsimp only at hc
  let mabc := (mab &&& rows.getD c 0) >>> (c + 1) <<< (c + 1)
  have hmabc_d : mabc.testBit dd = true := by
    show (((((rows.getD a 0) >>> (a + 1) <<< (a + 1) &&& rows.getD b 0) >>> (b + 1) <<< (b + 1)) &&& rows.getD c 0) >>> (c + 1) <<< (c + 1)).testBit dd = true
    rw [testBit_shiftRight_shiftLeft _ _ _ (by omega), Nat.testBit_and,
        testBit_shiftRight_shiftLeft _ _ _ (by omega), Nat.testBit_and,
        testBit_shiftRight_shiftLeft _ _ _ (by omega)]
    simp only [Bool.and_eq_true]
    exact ⟨⟨ead, ebd⟩, ecd⟩
  have hdd := forallMaskSet_sound _ mabc d 0 hc dd (Nat.zero_le dd) (by omega) hmabc_d
  try dsimp only at hdd
  rw [beq_iff_eq] at hdd
  have hfalse := shiftRight_eq_zero_testBit hdd (by omega : dd + 1 ≤ e)
  rw [Nat.testBit_and, testBit_shiftRight_shiftLeft _ _ _ (by omega), Nat.testBit_and,
      testBit_shiftRight_shiftLeft _ _ _ (by omega), Nat.testBit_and,
      testBit_shiftRight_shiftLeft _ _ _ (by omega)] at hfalse
  have htrue : ((((rows.getD a 0).testBit e && (rows.getD b 0).testBit e) &&
                (rows.getD c 0).testBit e) && (rows.getD dd 0).testBit e) = true := by
    change (((maskAdj rows a e && maskAdj rows b e) && maskAdj rows c e) && maskAdj rows dd e) = true
    simp [eae, ebe, ece, ede]
  rw [htrue] at hfalse; contradiction

private theorem noIndep4_of_comp (n : Nat) (rows nrows : List Nat)
    (hComp : ∀ u v : Nat, u < n → v < n → u < v → (maskAdj rows u v = false → maskAdj nrows u v = true))
    (hNoK4 : ¬ HasClique4 n (maskAdj nrows)) :
    ¬ HasIndep4 n (maskAdj rows) := by
  rintro ⟨a, b, c, dd, hab, hbc, hcd, hd, eab, eac, ead, ebc, ebd, ecd⟩
  exact hNoK4 ⟨a, b, c, dd, hab, hbc, hcd, hd,
    hComp a b (by omega) (by omega) hab eab,
    hComp a c (by omega) (by omega) (by omega) eac,
    hComp a dd (by omega) (by omega) (by omega) ead,
    hComp b c (by omega) (by omega) hbc ebc,
    hComp b dd (by omega) (by omega) (by omega) ebd,
    hComp c dd (by omega) (by omega) hcd ecd⟩

private theorem noIndep5_of_comp (n : Nat) (rows nrows : List Nat)
    (hComp : ∀ u v : Nat, u < n → v < n → u < v → (maskAdj rows u v = false → maskAdj nrows u v = true))
    (hNoK5 : ¬ HasClique5 n (maskAdj nrows)) :
    ¬ HasIndep5 n (maskAdj rows) := by
  rintro ⟨a, b, c, dd, e, hab, hbc, hcd, hde, he,
          eab, eac, ead, eae, ebc, ebd, ebe, ecd, ece, ede⟩
  exact hNoK5 ⟨a, b, c, dd, e, hab, hbc, hcd, hde, he,
    hComp a b (by omega) (by omega) hab eab,
    hComp a c (by omega) (by omega) (by omega) eac,
    hComp a dd (by omega) (by omega) (by omega) ead,
    hComp a e (by omega) (by omega) (by omega) eae,
    hComp b c (by omega) (by omega) hbc ebc,
    hComp b dd (by omega) (by omega) (by omega) ebd,
    hComp b e (by omega) (by omega) (by omega) ebe,
    hComp c dd (by omega) (by omega) hcd ecd,
    hComp c e (by omega) (by omega) (by omega) ece,
    hComp dd e (by omega) (by omega) hde ede⟩

private theorem comp_of_pow2 (n d : Nat) (rows nrows : List Nat)
    (hn : n ≤ 2 ^ d)
    (hchk : forallPow2 (fun u =>
      if u < n then
        forallPow2 (fun v =>
          if u < v && v < n then (!maskAdj rows u v == maskAdj nrows u v) else true) d 0
      else true) d 0 = true) :
    ∀ u v : Nat, u < n → v < n → u < v → (maskAdj rows u v = false → maskAdj nrows u v = true) := by
  intro u v hu hv huv hfalse
  have hrow := forallPow2_sound _ d 0 hchk u (Nat.zero_le u) (by omega)
  simp only [hu, ↓reduceIte] at hrow
  have hcell := forallPow2_sound _ d 0 hrow v (Nat.zero_le v) (by omega)
  simp only [huv, hv, decide_true, Bool.and_self, ↓reduceIte, hfalse] at hcell
  cases hm : maskAdj nrows u v <;> simp [hm] at hcell
  rfl

def r17Rows : List Nat := [107286, 83501, 35931, 71862, 12653, 25306, 50612, 101224, 71377, 11683, 23366, 46732, 93464, 55857, 111714, 92357, 53643]
def nr17Rows : List Nat := [23784, 47568, 95136, 59201, 118402, 105733, 80395, 29719, 59438, 118876, 106681, 82291, 33511, 67022, 2973, 5946, 11892]
def r17Adj : Nat → Nat → Bool := maskAdj r17Rows

/-- 8. Certified Ramsey witness `R(4,4) > 17`: 17-vertex Paley graph with zero `K_4` and zero `\overline{K_4}`. -/
theorem ramsey_4_4_gt_17 :
    IsSymSimpleGraph 17 r17Adj ∧ ¬ HasClique4 17 r17Adj ∧ ¬ HasIndep4 17 r17Adj := by
  have hSym := symSimple_of_pow2 17 5 r17Rows (by decide) (by decide) (by decide)
  have hK4 := noClique4_of_check 17 5 r17Rows (by decide) (by decide)
  have hComp := comp_of_pow2 17 5 r17Rows nr17Rows (by decide) (by decide)
  have hNK4 := noClique4_of_check 17 5 nr17Rows (by decide) (by decide)
  exact ⟨hSym, hK4, noIndep4_of_comp 17 r17Rows nr17Rows hComp hNK4⟩

def r24Rows : List Nat := [9377852, 60140, 3745875, 5327283, 283981, 8139787, 4949142, 8595274, 7219864, 5594498, 1348336, 3314447, 12594737, 11030950, 14459418, 15092802, 15991501, 10258881, 2344753, 5398885, 9129516, 12953892, 2741096, 3403905]
def nr24Rows : List Nat := [7399362, 16717073, 13031336, 11449924, 16493218, 8637396, 11828009, 8181813, 9557095, 11182205, 15427855, 13460720, 4178382, 5738073, 2301413, 1651645, 720178, 6387262, 14170318, 10854042, 6599123, 1726171, 9841815, 4984702]
def r24Adj : Nat → Nat → Bool := maskAdj r24Rows

private theorem r24_k4_ok : (List.range 24).all (checkNo4At 5 r24Rows) = true := by decide
private theorem r24_i5_0 : (List.range 12).all (checkNo5At 5 nr24Rows) = true := by decide
private theorem r24_i5_1 : ((List.range 12).map (· + 12)).all (checkNo5At 5 nr24Rows) = true := by decide

private theorem r24_i5_ok : (List.range 24).all (checkNo5At 5 nr24Rows) = true := by
  rw [List.all_eq_true]; intro a ha; rw [List.mem_range] at ha
  by_cases h12 : a < 12
  · exact List.all_eq_true.mp r24_i5_0 a (List.mem_range.mpr h12)
  · have hm : a ∈ (List.range 12).map (· + 12) :=
      List.mem_map.mpr ⟨a - 12, List.mem_range.mpr (by omega), by omega⟩
    exact List.all_eq_true.mp r24_i5_1 a hm

/-- 9. Certified Ramsey witness `R(4,5) > 24`: 24-vertex simple graph with zero `K_4` and zero `\overline{K_5}`. -/
theorem ramsey_4_5_gt_24 :
    IsSymSimpleGraph 24 r24Adj ∧ ¬ HasClique4 24 r24Adj ∧ ¬ HasIndep5 24 r24Adj := by
  have hSym := symSimple_of_pow2 24 5 r24Rows (by decide) (by decide) (by decide)
  have hK4 := noClique4_of_check 24 5 r24Rows (by decide) r24_k4_ok
  have hComp := comp_of_pow2 24 5 r24Rows nr24Rows (by decide) (by decide)
  have hNK5 := noClique5_of_check 24 5 nr24Rows (by decide) r24_i5_ok
  exact ⟨hSym, hK4, noIndep5_of_comp 24 r24Rows nr24Rows hComp hNK5⟩

def r41Rows : List Nat := [2012578292910, 1826133330269, 1453243404987, 707463554423, 1414927108846, 630830962141, 1261661924282, 324300593013, 648601186026, 1297202372052, 395381488553, 790762977106, 1581525954212, 964028652873, 1928057305746, 1657091355941, 1115159456331, 31295657111, 62591314222, 125182628444, 250365256888, 500730513776, 1001461027552, 2002922055104, 1806820854657, 1414618453763, 630213651975, 1260427303950, 321831352349, 643662704698, 1287325409396, 375627563241, 751255126482, 1502510252964, 805997250377, 1611994500754, 1024965745957, 2049931491914, 1900839728277, 1602656201003, 1006289146455]
def nr41Rows : List Nat := [186444962640, 372889925280, 745779850560, 1491559701120, 784096146689, 1568192293378, 937361331205, 1874722662410, 1550422069269, 901820882987, 1803641765974, 1408260276397, 617497297243, 1234994594486, 270965933421, 541931866842, 1083863733684, 2167727467368, 2136431679185, 2073840102819, 1948656950087, 1698290644623, 1197558033695, 196092811839, 392185623678, 784371247356, 1568742494712, 938461733873, 1876923467746, 1554823679941, 910624104331, 1821248208662, 1443473161773, 687923067995, 1375846135990, 552669016429, 1105338032858, 11652810165, 23305620330, 46611240660, 93222481320]
def r41Adj : Nat → Nat → Bool := maskAdj r41Rows

private theorem r41_k5_0 : ((List.range 8).map (· + 0)).all (checkNo5At 6 r41Rows) = true := by decide
private theorem r41_i5_0 : ((List.range 8).map (· + 0)).all (checkNo5At 6 nr41Rows) = true := by decide
private theorem r41_k5_8 : ((List.range 8).map (· + 8)).all (checkNo5At 6 r41Rows) = true := by decide
private theorem r41_i5_8 : ((List.range 8).map (· + 8)).all (checkNo5At 6 nr41Rows) = true := by decide
private theorem r41_k5_16 : ((List.range 8).map (· + 16)).all (checkNo5At 6 r41Rows) = true := by decide
private theorem r41_i5_16 : ((List.range 8).map (· + 16)).all (checkNo5At 6 nr41Rows) = true := by decide
private theorem r41_k5_24 : ((List.range 8).map (· + 24)).all (checkNo5At 6 r41Rows) = true := by decide
private theorem r41_i5_24 : ((List.range 8).map (· + 24)).all (checkNo5At 6 nr41Rows) = true := by decide
private theorem r41_k5_32 : ((List.range 9).map (· + 32)).all (checkNo5At 6 r41Rows) = true := by decide
private theorem r41_i5_32 : ((List.range 9).map (· + 32)).all (checkNo5At 6 nr41Rows) = true := by decide
private theorem r41_all_from_chunks (p : Nat → Bool)
    (h0 : ((List.range 8).map (· + 0)).all p = true)
    (h1 : ((List.range 8).map (· + 8)).all p = true)
    (h2 : ((List.range 8).map (· + 16)).all p = true)
    (h3 : ((List.range 8).map (· + 24)).all p = true)
    (h4 : ((List.range 9).map (· + 32)).all p = true) :
    (List.range 41).all p = true := by
  rw [List.all_eq_true]; intro a ha; rw [List.mem_range] at ha
  by_cases c0 : a < 8
  · exact List.all_eq_true.mp h0 a (List.mem_map.mpr ⟨a, List.mem_range.mpr c0, by omega⟩)
  · by_cases c1 : a < 16
    · exact List.all_eq_true.mp h1 a (List.mem_map.mpr ⟨a - 8, List.mem_range.mpr (by omega), by omega⟩)
    · by_cases c2 : a < 24
      · exact List.all_eq_true.mp h2 a (List.mem_map.mpr ⟨a - 16, List.mem_range.mpr (by omega), by omega⟩)
      · by_cases c3 : a < 32
        · exact List.all_eq_true.mp h3 a (List.mem_map.mpr ⟨a - 24, List.mem_range.mpr (by omega), by omega⟩)
        · exact List.all_eq_true.mp h4 a (List.mem_map.mpr ⟨a - 32, List.mem_range.mpr (by omega), by omega⟩)

/-- 10. Certified Ramsey witness `R(5,5) > 41`: 41-vertex simple graph with zero `K_5` and zero `\overline{K_5}`. -/
theorem ramsey_5_5_gt_41 :
    IsSymSimpleGraph 41 r41Adj ∧ ¬ HasClique5 41 r41Adj ∧ ¬ HasIndep5 41 r41Adj := by
  have hSym := symSimple_of_pow2 41 6 r41Rows (by decide) (by decide) (by decide)
  have hK5 := noClique5_of_check 41 6 r41Rows (by decide)
    (r41_all_from_chunks _ r41_k5_0 r41_k5_8 r41_k5_16 r41_k5_24 r41_k5_32)
  have hComp := comp_of_pow2 41 6 r41Rows nr41Rows (by decide) (by decide)
  have hNK5 := noClique5_of_check 41 6 nr41Rows (by decide)
    (r41_all_from_chunks _ r41_i5_0 r41_i5_8 r41_i5_16 r41_i5_24 r41_i5_32)
  exact ⟨hSym, hK5, noIndep5_of_comp 41 r41Rows nr41Rows hComp hNK5⟩


/-! ## Section 4: Van der Waerden Witnesses (`W(2;4,4) > 34`, `W(2;3,6) > 31`, `W(3;3,3,3) > 26`) -/

def HasMonoAP (bound c L : Nat) (col : Nat → Nat) : Prop :=
  ∃ a d : Nat, 1 ≤ a ∧ 1 ≤ d ∧ a + (L - 1) * d ≤ bound ∧
    ∀ j : Nat, j < L → col (a + j * d) = c

private theorem noMonoAP_of_pow2 (bound c L dim : Nat) (col : Nat → Nat)
    (hL : 2 ≤ L) (hBound : bound < 2 ^ dim)
    (hChk : forallPow2 (fun a =>
      if 1 ≤ a && a ≤ bound then
        forallPow2 (fun d =>
          if 1 ≤ d && a + (L - 1) * d ≤ bound then
            !((List.range L).all (fun j => col (a + j * d) == c))
          else true) dim 0
      else true) dim 0 = true) :
    ¬ HasMonoAP bound c L col := by
  rintro ⟨a, d, ha, hd, hmax, hmono⟩
  have hale : a ≤ bound := by
    have : 0 ≤ (L - 1) * d := Nat.zero_le _
    omega
  have hrow := forallPow2_sound _ dim 0 hChk a (Nat.zero_le a) (by omega)
  rw [decide_eq_true ha, decide_eq_true hale] at hrow
  simp only [Bool.and_self, ↓reduceIte] at hrow
  have hdle : d ≤ (L - 1) * d := Nat.le_mul_of_pos_left d (by omega)
  have hcell := forallPow2_sound _ dim 0 hrow d (Nat.zero_le d) (by omega)
  rw [decide_eq_true hd, decide_eq_true hmax] at hcell
  simp only [Bool.and_self, ↓reduceIte, Bool.not_eq_true'] at hcell
  have hall : (List.range L).all (fun j => col (a + j * d) == c) = true := by
    rw [List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    exact beq_iff_eq.mpr (hmono j hj)
  rw [hall] at hcell
  contradiction

def vdw44Mask : Nat := 21972100212
def vdw44Col (n : Nat) : Nat := (vdw44Mask >>> n) &&& 1

/-- 11. Certified Van der Waerden witness `W(2;4,4) > 34`. -/
theorem vdw_2_4_4_gt_34 :
    (∀ x, 1 ≤ x → x ≤ 34 → vdw44Col x < 2) ∧
    ¬ HasMonoAP 34 0 4 vdw44Col ∧ ¬ HasMonoAP 34 1 4 vdw44Col := by
  refine ⟨fun x hx1 hx2 => by
    have h := forallPow2_sound _ 6 0 (by decide : forallPow2 (fun x => if 1 ≤ x && x ≤ 34 then decide (vdw44Col x < 2) else true) 6 0 = true) x (Nat.zero_le x) (by omega)
    rw [decide_eq_true hx1, decide_eq_true hx2] at h
    simp only [Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h
    exact h, ?_, ?_⟩
  · exact noMonoAP_of_pow2 34 0 4 6 vdw44Col (by decide) (by decide) (by decide)
  · exact noMonoAP_of_pow2 34 1 4 6 vdw44Col (by decide) (by decide) (by decide)

def vdw36Mask : Nat := 2096840056
def vdw36Col (n : Nat) : Nat := (vdw36Mask >>> n) &&& 1

/-- 12. Certified Van der Waerden witness `W(2;3,6) > 31`. -/
theorem vdw_2_3_6_gt_31 :
    (∀ x, 1 ≤ x → x ≤ 31 → vdw36Col x < 2) ∧
    ¬ HasMonoAP 31 0 3 vdw36Col ∧ ¬ HasMonoAP 31 1 6 vdw36Col := by
  refine ⟨fun x hx1 hx2 => by
    have h := forallPow2_sound _ 5 0 (by decide : forallPow2 (fun x => if 1 ≤ x && x ≤ 31 then decide (vdw36Col x < 2) else true) 5 0 = true) x (Nat.zero_le x) (by omega)
    rw [decide_eq_true hx1, decide_eq_true hx2] at h
    simp only [Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h
    exact h, ?_, ?_⟩
  · exact noMonoAP_of_pow2 31 0 3 5 vdw36Col (by decide) (by decide) (by decide)
  · exact noMonoAP_of_pow2 31 1 6 5 vdw36Col (by decide) (by decide) (by decide)

def vdw333Mask : Nat := 10785805414531712
def vdw333Col (n : Nat) : Nat := (vdw333Mask >>> (2 * n)) &&& 3

/-- 13. Certified Van der Waerden witness `W(3;3,3,3) > 26`. -/
theorem vdw_3_3_3_3_gt_26 :
    (∀ x, 1 ≤ x → x ≤ 26 → vdw333Col x < 3) ∧
    ¬ HasMonoAP 26 0 3 vdw333Col ∧ ¬ HasMonoAP 26 1 3 vdw333Col ∧ ¬ HasMonoAP 26 2 3 vdw333Col := by
  refine ⟨fun x hx1 hx2 => by
    have h := forallPow2_sound _ 5 0 (by decide : forallPow2 (fun x => if 1 ≤ x && x ≤ 26 then decide (vdw333Col x < 3) else true) 5 0 = true) x (Nat.zero_le x) (by omega)
    rw [decide_eq_true hx1, decide_eq_true hx2] at h
    simp only [Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h
    exact h, ?_, ?_, ?_⟩
  · exact noMonoAP_of_pow2 26 0 3 5 vdw333Col (by decide) (by decide) (by decide)
  · exact noMonoAP_of_pow2 26 1 3 5 vdw333Col (by decide) (by decide) (by decide)
  · exact noMonoAP_of_pow2 26 2 3 5 vdw333Col (by decide) (by decide) (by decide)

/-- 14. Standalone pure-`Init` Schur `S(5) >= 160` certificate (for isolated Challenge replay). -/
theorem schur_S5_ge_160_init :
    ∃ col : Nat → Nat,
      (∀ x : Nat, 1 ≤ x → x ≤ 160 → col x < 5) ∧
      (∀ x y z : Nat, 1 ≤ x → 1 ≤ y → x + y = z → z ≤ 160 →
        ¬ (col x = col y ∧ col y = col z)) :=
  ⟨schur5Col, schur5_witness_160⟩

def IsRado221Coloring (k bound : Nat) (col : Nat → Nat) : Prop :=
  (∀ x : Nat, 1 ≤ x → x ≤ bound → col x < k) ∧
  ∀ x y z : Nat, 1 ≤ x → 1 ≤ y → 2 * x + 2 * y = z → z ≤ bound →
    ¬ (col x = col y ∧ col y = col z)

private theorem isRado221_of_pow2 (k bound dCol dTri : Nat) (col : Nat → Nat)
    (hBCol : bound < 2 ^ dCol)
    (hBTri : bound ≤ 2 * (2 ^ dTri) + 1)
    (hCol : forallPow2 (fun x => if 1 ≤ x && x ≤ bound then decide (col x < k) else true) dCol 0 = true)
    (hTri : forallPow2 (fun x =>
      if 1 ≤ x && 2 * x + 2 ≤ bound then
        forallPow2 (fun y =>
          if 1 ≤ y && 2 * x + 2 * y ≤ bound then !(col x == col y && col y == col (2 * x + 2 * y))
          else true) dTri 0
      else true) dTri 0 = true) :
    IsRado221Coloring k bound col := by
  refine ⟨?_, ?_⟩
  · intro x hx1 hx2
    have h := forallPow2_sound _ dCol 0 hCol x (Nat.zero_le x) (by omega)
    rw [decide_eq_true hx1, decide_eq_true hx2] at h
    simp only [Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h
    exact h
  · intro x y z hx hy hsum hz ⟨h1, h2⟩
    subst hsum
    have hxlt : x < 0 + 2 ^ dTri := by omega
    have hylt : y < 0 + 2 ^ dTri := by omega
    have hrow := forallPow2_sound _ dTri 0 hTri x (Nat.zero_le x) hxlt
    have hxle : 2 * x + 2 ≤ bound := by omega
    rw [decide_eq_true hx, decide_eq_true hxle] at hrow
    simp only [Bool.and_self, ↓reduceIte] at hrow
    have hcell := forallPow2_sound _ dTri 0 hrow y (Nat.zero_le y) hylt
    rw [decide_eq_true hy, decide_eq_true hz] at hcell
    simp only [Bool.and_self, ↓reduceIte, h1, h2, beq_self_eq_true, Bool.not_true] at hcell
    contradiction

def rado128Mask : Nat := 0x101555555555555555555555555555555666aaaaaaaaaaaa22222222211111100
def rado128Col (n : Nat) : Nat := (rado128Mask >>> (2 * n)) &&& 3

/-- 15. Certified Pure-`Init` Rado `R_3(2x + 2y = z) > 128` 3-coloring witness slice. -/
theorem rado3_2_2_1_gt_128 : IsRado221Coloring 3 128 rado128Col := by
  refine isRado221_of_pow2 3 128 8 6 rado128Col (by decide) (by decide) (by decide) (by decide)

end Math.ExtremalWitnesses
