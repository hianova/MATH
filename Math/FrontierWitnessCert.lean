/-
  Math.FrontierWitnessCert — Pure-Init Lean 4.36.0 Frontier Witness Certificates
  ================================================================================
  Pure-`Init` Lean 4.36.0 (zero placeholders, zero axioms, zero Mathlib, zero native reduction).
  Certifies:
    1. `ws4_witness_66`: Weak Schur `WS(4) >= 66` (`4`-coloring of `{1..66}` avoiding
       monochromatic `x + y = z` with `x < y`).
    2. `ramsey_3_3_4_gt_29`: Multicolor Ramsey `R(3, 3, 4) > 29` (`3`-coloring of `K_29`
       avoiding monochromatic `K_3` in color 0, `K_3` in color 1, and `K_4` in color 2).
-/

namespace Math.FrontierWitnessCert

/-! ## Section 0: Fast Verified Tree & Bitmask Combinators -/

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


/-! ## Section 1: Weak Schur Witness `WS(4) >= 66` -/

def IsWeakSumFreeColoring (k bound : Nat) (col : Nat → Nat) : Prop :=
  (∀ x : Nat, 1 ≤ x → x ≤ bound → col x < k) ∧
  ∀ x y z : Nat, 1 ≤ x → 1 ≤ y → x < y → x + y = z → z ≤ bound →
    ¬ (col x = col y ∧ col y = col z)

private theorem isWeakSumFree_of_pow2 (k bound d : Nat) (col : Nat → Nat)
    (hBound : bound < 2 ^ d)
    (hCol : forallPow2 (fun x => if 1 ≤ x && x ≤ bound then decide (col x < k) else true) d 0 = true)
    (hTri : forallPow2 (fun x =>
      if 1 ≤ x && x ≤ bound then
        forallPow2 (fun y =>
          if x < y && x + y ≤ bound then !(col x == col y && col y == col (x + y))
          else true) d 0
      else true) d 0 = true) :
    IsWeakSumFreeColoring k bound col := by
  refine ⟨?_, ?_⟩
  · intro x hx1 hx2
    have h := forallPow2_sound _ d 0 hCol x (Nat.zero_le x) (by omega)
    rw [decide_eq_true hx1, decide_eq_true hx2] at h
    simp only [Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h
    exact h
  · intro x y z hx hy hxy hsum hz ⟨h1, h2⟩
    subst hsum
    have hxlt : x < 0 + 2 ^ d := by omega
    have hylt : y < 0 + 2 ^ d := by omega
    have hrow := forallPow2_sound _ d 0 hTri x (Nat.zero_le x) hxlt
    have hxle : x ≤ bound := by omega
    rw [decide_eq_true hx, decide_eq_true hxle] at hrow
    simp only [Bool.and_self, ↓reduceIte] at hrow
    have hcell := forallPow2_sound _ d 0 hrow y (Nat.zero_le y) hylt
    rw [decide_eq_true hxy, decide_eq_true hz] at hcell
    simp only [Bool.and_self, ↓reduceIte, h1, h2, beq_self_eq_true, Bool.not_true] at hcell
    contradiction

def ws4Mask : Nat := 0x2a1555528fffffff3ffff389955514a880
def ws4Col (n : Nat) : Nat := (ws4Mask >>> (2 * n)) &&& 3

/-- Certified Pure-`Init` Weak Schur `WS(4) >= 66` 4-coloring witness. -/
theorem ws4_witness_66 : IsWeakSumFreeColoring 4 66 ws4Col := by
  refine isWeakSumFree_of_pow2 4 66 7 ws4Col (by decide) (by decide) (by decide)

theorem ws4_gt_65_init :
    ∃ col : Nat → Nat, IsWeakSumFreeColoring 4 66 col :=
  ⟨ws4Col, ws4_witness_66⟩


/-! ## Section 2: Multicolor Ramsey Witness `R(3, 3, 4) > 29` -/

def HasMonoK3 (n : Nat) (col : Nat → Nat → Nat) (c : Nat) : Prop :=
  ∃ u v w : Nat, u < v ∧ v < w ∧ w < n ∧
    col u v = c ∧ col u w = c ∧ col v w = c

def HasMonoK4 (n : Nat) (col : Nat → Nat → Nat) (c : Nat) : Prop :=
  ∃ a b e f : Nat, a < b ∧ b < e ∧ e < f ∧ f < n ∧
    col a b = c ∧ col a e = c ∧ col a f = c ∧
    col b e = c ∧ col b f = c ∧ col e f = c

def IsValidEdgeColoring (n k : Nat) (col : Nat → Nat → Nat) : Prop :=
  (∀ u v : Nat, u < n → v < n → u ≠ v → col u v < k) ∧
  (∀ u v : Nat, u < n → v < n → col u v = col v u)

def r29DiffMask : Nat := 0x2254a68

def r29Col (u v : Nat) : Nat :=
  if u == v then 0
  else
    let d := if u ≤ v then v - u else u - v
    let cd := min d (29 - d)
    (r29DiffMask >>> (2 * cd)) &&& 3

def r29Rows0 : List Nat :=
  [8775744, 17551488, 35102976, 70205952, 140411904, 280823808, 24776705, 49553410,
   99106820, 198213640, 396427280, 255983649, 511967298, 487063685, 437256459,
   337642007, 138413103, 276826206, 16781501, 33563002, 67126004, 134252008,
   268504016, 137121, 274242, 548484, 1096968, 2193936, 4387872]

def r29Rows1 : List Nat :=
  [74449800, 148899600, 297799200, 58727489, 117454978, 234909956, 469819912,
   402768913, 268666915, 462919, 925838, 1851676, 3703352, 7406704, 14813408,
   29626816, 59253632, 118507264, 237014528, 474029056, 411187201, 285503491,
   34136071, 68272142, 136544284, 273088568, 9306225, 18612450, 37224900]

def r29Rows2 : List Nat :=
  [453645366, 370419821, 203968731, 407937462, 279004013, 21137115, 42274230,
   84548460, 169096920, 338193840, 139516769, 279033538, 21196165, 42392330,
   84784660, 169569320, 339138640, 141406369, 282812738, 28754565, 57509130,
   115018260, 230036520, 460073040, 383275169, 229679427, 459358854, 381846797,
   226822683]

def maskAdj (rows : List Nat) (u v : Nat) : Bool :=
  (rows.getD u 0).testBit v

private def checkNo3At (d : Nat) (rows : List Nat) (a : Nat) : Bool :=
  let ma := rows.getD a 0
  forallMaskSet (fun b =>
    if a < b then
      let mab := ma &&& rows.getD b 0
      forallMaskSet (fun c => !(b < c)) mab d 0
    else true) ma d 0

private def checkNo4At (d : Nat) (rows : List Nat) (a : Nat) : Bool :=
  let ma := rows.getD a 0
  forallMaskSet (fun b =>
    if a < b then
      let mab := ma &&& rows.getD b 0
      forallMaskSet (fun e =>
        if b < e then
          let mabe := mab &&& rows.getD e 0
          forallMaskSet (fun f => !(e < f)) mabe d 0
        else true) mab d 0
    else true) ma d 0

private theorem noK3_of_mask (n d : Nat) (rows : List Nat) (col : Nat → Nat → Nat) (c : Nat)
    (hn : n ≤ 2 ^ d)
    (hMatch : forallPow2 (fun u =>
      if u < n then
        forallPow2 (fun v =>
          if u < v && v < n then (decide (col u v = c) == maskAdj rows u v) else true) d 0
      else true) d 0 = true)
    (hCheck : (List.range n).all (checkNo3At d rows) = true) :
    ¬ HasMonoK3 n col c := by
  rintro ⟨a, b, e, hab, hbe, he, cab, cae, cbe⟩
  have ha : a < n := by omega
  have hb : b < n := by omega
  have hEdge : ∀ u v : Nat, u < v → v < n → col u v = c → (rows.getD u 0).testBit v = true := by
    intro u v huv hv hcol
    have hrow := forallPow2_sound _ d 0 hMatch u (Nat.zero_le u) (by omega)
    simp only [show u < n by omega, ↓reduceIte] at hrow
    have hcell := forallPow2_sound _ d 0 hrow v (Nat.zero_le v) (by omega)
    rw [decide_eq_true huv, decide_eq_true hv] at hcell
    simp only [Bool.and_self, ↓reduceIte, hcol, decide_true, beq_iff_eq] at hcell
    exact hcell.symm
  have hAt := List.all_eq_true.mp hCheck a (List.mem_range.mpr ha)
  unfold checkNo3At at hAt
  dsimp only at hAt
  have hB := forallMaskSet_sound _ (rows.getD a 0) d 0 hAt b (Nat.zero_le b) (by omega)
    (hEdge a b hab hb cab)
  simp only [hab, ↓reduceIte] at hB
  have hEbit : ((rows.getD a 0) &&& (rows.getD b 0)).testBit e = true := by
    rw [Nat.testBit_and, hEdge a e (by omega) he cae, hEdge b e hbe he cbe, Bool.and_self]
  have hE := forallMaskSet_sound _ ((rows.getD a 0) &&& (rows.getD b 0)) d 0 hB e (Nat.zero_le e) (by omega) hEbit
  simp [hbe] at hE

private theorem noK4_of_mask (n d : Nat) (rows : List Nat) (col : Nat → Nat → Nat) (c : Nat)
    (hn : n ≤ 2 ^ d)
    (hMatch : forallPow2 (fun u =>
      if u < n then
        forallPow2 (fun v =>
          if u < v && v < n then (decide (col u v = c) == maskAdj rows u v) else true) d 0
      else true) d 0 = true)
    (hCheck : (List.range n).all (checkNo4At d rows) = true) :
    ¬ HasMonoK4 n col c := by
  rintro ⟨a, b, e, f, hab, hbe, hef, hf, cab, cae, caf, cbe, cbf, cef⟩
  have ha : a < n := by omega
  have hb : b < n := by omega
  have he : e < n := by omega
  have hEdge : ∀ u v : Nat, u < v → v < n → col u v = c → (rows.getD u 0).testBit v = true := by
    intro u v huv hv hcol
    have hrow := forallPow2_sound _ d 0 hMatch u (Nat.zero_le u) (by omega)
    simp only [show u < n by omega, ↓reduceIte] at hrow
    have hcell := forallPow2_sound _ d 0 hrow v (Nat.zero_le v) (by omega)
    rw [decide_eq_true huv, decide_eq_true hv] at hcell
    simp only [Bool.and_self, ↓reduceIte, hcol, decide_true, beq_iff_eq] at hcell
    exact hcell.symm
  have hAt := List.all_eq_true.mp hCheck a (List.mem_range.mpr ha)
  unfold checkNo4At at hAt
  dsimp only at hAt
  have hB := forallMaskSet_sound _ (rows.getD a 0) d 0 hAt b (Nat.zero_le b) (by omega)
    (hEdge a b hab hb cab)
  simp only [hab, ↓reduceIte] at hB
  have hEbit : ((rows.getD a 0) &&& (rows.getD b 0)).testBit e = true := by
    rw [Nat.testBit_and, hEdge a e (by omega) he cae, hEdge b e hbe he cbe, Bool.and_self]
  have hE := forallMaskSet_sound _ ((rows.getD a 0) &&& (rows.getD b 0)) d 0 hB e (Nat.zero_le e) (by omega) hEbit
  simp only [hbe, ↓reduceIte] at hE
  have hFbit : (((rows.getD a 0) &&& (rows.getD b 0)) &&& (rows.getD e 0)).testBit f = true := by
    rw [Nat.testBit_and, Nat.testBit_and, hEdge a f (by omega) hf caf, hEdge b f (by omega) hf cbf,
        hEdge e f hef hf cef]
    rfl
  have hF := forallMaskSet_sound _ (((rows.getD a 0) &&& (rows.getD b 0)) &&& (rows.getD e 0)) d 0 hE f
    (Nat.zero_le f) (by omega) hFbit
  simp [hef] at hF

private theorem validEdge_of_pow2 (n k d : Nat) (col : Nat → Nat → Nat)
    (hn : n ≤ 2 ^ d)
    (hCol : forallPow2 (fun u =>
      if u < n then
        forallPow2 (fun v =>
          if v < n then decide (col u v < k) && (col u v == col v u) else true) d 0
      else true) d 0 = true) :
    IsValidEdgeColoring n k col := by
  refine ⟨?_, ?_⟩
  · intro u v hu hv _
    have hrow := forallPow2_sound _ d 0 hCol u (Nat.zero_le u) (by omega)
    simp only [hu, ↓reduceIte] at hrow
    have hcell := forallPow2_sound _ d 0 hrow v (Nat.zero_le v) (by omega)
    simp only [hv, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcell
    exact hcell.1
  · intro u v hu hv
    have hrow := forallPow2_sound _ d 0 hCol u (Nat.zero_le u) (by omega)
    simp only [hu, ↓reduceIte] at hrow
    have hcell := forallPow2_sound _ d 0 hrow v (Nat.zero_le v) (by omega)
    simp only [hv, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hcell
    exact hcell.2

private theorem r29_valid : IsValidEdgeColoring 29 3 r29Col :=
  validEdge_of_pow2 29 3 5 r29Col (by decide) (by decide)

private theorem r29_no_k3_0 : ¬ HasMonoK3 29 r29Col 0 :=
  noK3_of_mask 29 5 r29Rows0 r29Col 0 (by decide) (by decide) (by decide)

private theorem r29_no_k3_1 : ¬ HasMonoK3 29 r29Col 1 :=
  noK3_of_mask 29 5 r29Rows1 r29Col 1 (by decide) (by decide) (by decide)

private theorem r29_no_k4_2 : ¬ HasMonoK4 29 r29Col 2 :=
  noK4_of_mask 29 5 r29Rows2 r29Col 2 (by decide) (by decide) (by decide)

/-- Certified Pure-`Init` Multicolor Ramsey witness `R(3, 3, 4) > 29`. -/
theorem ramsey_3_3_4_gt_29 :
    ∃ col : Nat → Nat → Nat,
      IsValidEdgeColoring 29 3 col ∧
      ¬ HasMonoK3 29 col 0 ∧
      ¬ HasMonoK3 29 col 1 ∧
      ¬ HasMonoK4 29 col 2 :=
  ⟨r29Col, r29_valid, r29_no_k3_0, r29_no_k3_1, r29_no_k4_2⟩

end Math.FrontierWitnessCert
