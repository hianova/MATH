/-
  Math.SpectralRamseyCert — Pure-Init Lean 4.36.0 Spectral Ramsey/Additive Certificates
  =====================================================================================
  Pure-`Init` Lean 4.36.0 (zero sorry, zero axioms, zero Mathlib, zero native_decide).
  Standalone module (zero local `Math.*` imports).
  Certifies witnesses discovered by `MATH/tools/spectral_ramsey_inv.c`:
    1. `ramsey_5_5_gt_42`: `R(5, 5) > 42` (`42`-vertex graph, zero `K_5` and zero `I_5`,
       strictly advancing `ExtremalWitnesses.ramsey_5_5_gt_41`).
    2. `ramsey_3_3_3_4_gt_79`: `R(3, 3, 3, 4) > 79` (`Z_79` circulant `4`-coloring, zero
       `K_3` in colors `0..2` and zero `K_4` in color `3`, strictly beyond `R(3,3,3,3) >= 51`).
    3. `ws5_witness_176`: `WS(5) >= 176` (`5`-coloring of `{1..176}` with zero monochromatic
       weak Schur triples `x + y = z` (`x < y`), strictly advancing `FrontierWitnessCert.ws4_witness_66`).
    4. `vdw_4_3_gt_73`: `W(3, 3, 3, 3) > 73` (`4`-coloring of `{1..73}` with zero
       monochromatic 3-term arithmetic progressions `x + z = 2y`, strictly advancing 3-color `W(3,3,3)>26`).
    5. `ramsey_4_5_gt_24`: `R(4, 5) > 24` (`Z_24` circulant witness).
    6. `ramsey_3_3_4_gt_29`: `R(3, 3, 4) > 29` (`Z_29` circulant witness).
    7. `ramsey_4_6_gt_33`: `R(4, 6) > 33` (`Z_33` circulant witness).
-/

namespace Math.SpectralRamseyCert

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
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    by_cases hmid : k < lo + 2 ^ d
    · exact forallPow2_sound p d lo h.1 k hlo hmid
    · exact forallPow2_sound p d (lo + 2 ^ d) h.2 k (by omega) (by omega)

private theorem testBit_pow2_sub_one :
    ∀ L s : Nat, s < L → (2 ^ L - 1).testBit s = true
  | 0, _, hs => by omega
  | L + 1, 0, _ => by
    have hpos : 1 ≤ 2 ^ L := Nat.pow_pos (by decide)
    have heq : 2 ^ (L + 1) - 1 = 2 * (2 ^ L - 1) + 1 := by rw [Nat.pow_succ]; omega
    rw [Nat.testBit_eq_decide_div_mod_eq, heq, Nat.pow_zero, Nat.div_one]
    simp
  | L + 1, s + 1, hs => by
    have hpos : 1 ≤ 2 ^ L := Nat.pow_pos (by decide)
    have heq : 2 ^ (L + 1) - 1 = 2 * (2 ^ L - 1) + 1 := by rw [Nat.pow_succ]; omega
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

def maskPow2 : Nat → Nat
  | 0 => 1
  | 1 => 3
  | 2 => 15
  | 3 => 255
  | 4 => 65535
  | 5 => 4294967295
  | 6 => 18446744073709551615
  | 7 => 340282366920938463463374607431768211455
  | d + 8 => 2 ^ (2 ^ (d + 8)) - 1

private theorem maskPow2_eq (d : Nat) : maskPow2 d = 2 ^ (2 ^ d) - 1 := by
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | d
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · rfl

def forallMaskSet (p : Nat → Bool) (mask : Nat) : Nat → Nat → Bool
  | 0, lo => if ((mask >>> lo) &&& 1) == 1 then p lo else true
  | d + 1, lo =>
    let slice := (mask >>> lo) &&& maskPow2 (d + 1)
    if slice == 0 then true
    else forallMaskSet p mask d lo && forallMaskSet p mask d (lo + 2 ^ d)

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
    rw [maskPow2_eq (d + 1)] at h
    have hpow2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    by_cases hzero : (mask >>> lo) &&& (2 ^ (2 ^ (d + 1)) - 1) = 0
    · exfalso
      have hs_lt : k - lo < 2 ^ (d + 1) := by omega
      have htb_zero : ((mask >>> lo) &&& (2 ^ (2 ^ (d + 1)) - 1)).testBit (k - lo) = false := by
        rw [hzero]; simp
      have htb_one : ((mask >>> lo) &&& (2 ^ (2 ^ (d + 1)) - 1)).testBit (k - lo) = true := by
        rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_sub_cancel' hlo, hbit,
            testBit_pow2_sub_one (2 ^ (d + 1)) (k - lo) hs_lt]
        rfl
      rw [htb_zero] at htb_one
      contradiction
    · have hne : (((mask >>> lo) &&& (2 ^ (2 ^ (d + 1)) - 1)) == 0) = false := by
        cases hc : ((mask >>> lo) &&& (2 ^ (2 ^ (d + 1)) - 1)) == 0
        · rfl
        · exfalso; exact hzero (beq_iff_eq.mp hc)
      rw [hne] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      by_cases hmid : k < lo + 2 ^ d
      · exact forallMaskSet_sound p mask d lo h.1 k hlo hmid hbit
      · exact forallMaskSet_sound p mask d (lo + 2 ^ d) h.2 k (by omega) (by omega) hbit

/-! ## Section 1: Graph & Multicolor Ramsey Definitions and Clique Checkers -/

def maskAdj (rows : List Nat) (u v : Nat) : Bool := (rows.getD u 0).testBit v

def IsSymSimpleGraph (n : Nat) (adj : Nat → Nat → Bool) : Prop :=
  (∀ u : Nat, u < n → adj u u = false) ∧
  (∀ u v : Nat, u < n → v < n → adj u v = adj v u)

def HasClique4 (n : Nat) (adj : Nat → Nat → Bool) : Prop :=
  ∃ a b c d : Nat, a < b ∧ b < c ∧ c < d ∧ d < n ∧
    adj a b = true ∧ adj a c = true ∧ adj a d = true ∧
    adj b c = true ∧ adj b d = true ∧ adj c d = true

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

def HasIndep6 (n : Nat) (adj : Nat → Nat → Bool) : Prop :=
  ∃ a b c d e f : Nat, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ f < n ∧
    adj a b = false ∧ adj a c = false ∧ adj a d = false ∧ adj a e = false ∧ adj a f = false ∧
    adj b c = false ∧ adj b d = false ∧ adj b e = false ∧ adj b f = false ∧
    adj c d = false ∧ adj c e = false ∧ adj c f = false ∧
    adj d e = false ∧ adj d f = false ∧ adj e f = false

def IsValidEdgeColoring (n k : Nat) (col : Nat → Nat → Nat) : Prop :=
  (∀ u v : Nat, u < n → v < n → u ≠ v → col u v < k) ∧
  (∀ u v : Nat, u < n → v < n → col u v = col v u)

def HasMonoK3 (n : Nat) (col : Nat → Nat → Nat) (c : Nat) : Prop :=
  ∃ a b d : Nat, a < b ∧ b < d ∧ d < n ∧
    col a b = c ∧ col a d = c ∧ col b d = c

def HasMonoK4 (n : Nat) (col : Nat → Nat → Nat) (c : Nat) : Prop :=
  ∃ a b d e : Nat, a < b ∧ b < d ∧ d < e ∧ e < n ∧
    col a b = c ∧ col a d = c ∧ col a e = c ∧
    col b d = c ∧ col b e = c ∧ col d e = c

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

private def checkNo5At (d : Nat) (rows : List Nat) (a : Nat) : Bool :=
  let ma := rows.getD a 0
  forallMaskSet (fun b =>
    if a < b then
      let mab := ma &&& rows.getD b 0
      forallMaskSet (fun c =>
        if b < c then
          let mabc := mab &&& rows.getD c 0
          forallMaskSet (fun e =>
            if c < e then
              let mabce := mabc &&& rows.getD e 0
              forallMaskSet (fun f => !(e < f)) mabce d 0
            else true) mabc d 0
        else true) mab d 0
    else true) ma d 0

private def checkNo6At (d : Nat) (rows : List Nat) (a : Nat) : Bool :=
  let ma := rows.getD a 0
  forallMaskSet (fun b =>
    if a < b then
      let mab := ma &&& rows.getD b 0
      forallMaskSet (fun c =>
        if b < c then
          let mabc := mab &&& rows.getD c 0
          forallMaskSet (fun e =>
            if c < e then
              let mabce := mabc &&& rows.getD e 0
              forallMaskSet (fun f =>
                if e < f then
                  let mabcef := mabce &&& rows.getD f 0
                  forallMaskSet (fun g => !(f < g)) mabcef d 0
                else true) mabce d 0
            else true) mabc d 0
        else true) mab d 0
    else true) ma d 0

private theorem noClique3_at_of_check (n d : Nat) (rows : List Nat) (hn : n ≤ 2 ^ d)
    (a : Nat) (hCheck : checkNo3At d rows a = true) :
    ¬ (∃ b c : Nat, a < b ∧ b < c ∧ c < n ∧
        maskAdj rows a b = true ∧ maskAdj rows a c = true ∧ maskAdj rows b c = true) := by
  rintro ⟨b, c, hab, hbc, hc, eab, eac, ebc⟩
  unfold maskAdj at eab eac ebc
  unfold checkNo3At at hCheck
  dsimp only at hCheck
  have hB := forallMaskSet_sound _ (rows.getD a 0) d 0 hCheck b (Nat.zero_le b) (by omega) eab
  simp only [hab, ↓reduceIte] at hB
  have hCbit : ((rows.getD a 0) &&& (rows.getD b 0)).testBit c = true := by
    rw [Nat.testBit_and, eac, ebc, Bool.and_self]
  have hC := forallMaskSet_sound _ ((rows.getD a 0) &&& (rows.getD b 0)) d 0 hB c (Nat.zero_le c) (by omega) hCbit
  simp [hbc] at hC

private theorem noClique4_at_of_check (n d : Nat) (rows : List Nat) (hn : n ≤ 2 ^ d)
    (a : Nat) (hCheck : checkNo4At d rows a = true) :
    ¬ (∃ b c e : Nat, a < b ∧ b < c ∧ c < e ∧ e < n ∧
        maskAdj rows a b = true ∧ maskAdj rows a c = true ∧ maskAdj rows a e = true ∧
        maskAdj rows b c = true ∧ maskAdj rows b e = true ∧ maskAdj rows c e = true) := by
  rintro ⟨b, c, e, hab, hbc, hce, he, eab, eac, eae, ebc, ebe, ece⟩
  unfold maskAdj at eab eac eae ebc ebe ece
  unfold checkNo4At at hCheck
  dsimp only at hCheck
  have hB := forallMaskSet_sound _ (rows.getD a 0) d 0 hCheck b (Nat.zero_le b) (by omega) eab
  simp only [hab, ↓reduceIte] at hB
  have hCbit : ((rows.getD a 0) &&& (rows.getD b 0)).testBit c = true := by
    rw [Nat.testBit_and, eac, ebc, Bool.and_self]
  have hC := forallMaskSet_sound _ ((rows.getD a 0) &&& (rows.getD b 0)) d 0 hB c (Nat.zero_le c) (by omega) hCbit
  simp only [hbc, ↓reduceIte] at hC
  have hEbit : (((rows.getD a 0) &&& (rows.getD b 0)) &&& (rows.getD c 0)).testBit e = true := by
    rw [Nat.testBit_and, Nat.testBit_and, eae, ebe, ece]; rfl
  have hE := forallMaskSet_sound _ (((rows.getD a 0) &&& (rows.getD b 0)) &&& (rows.getD c 0)) d 0 hC e (Nat.zero_le e) (by omega) hEbit
  simp [hce] at hE

private theorem noClique5_of_check (n d : Nat) (rows : List Nat)
    (hn : n ≤ 2 ^ d) (hCheck : (List.range n).all (checkNo5At d rows) = true) :
    ¬ HasClique5 n (maskAdj rows) := by
  rintro ⟨a, b, c, e, f, hab, hbc, hce, hef, hf, eab, eac, eae, eaf, ebc, ebe, ebf, ece, ecf, eef⟩
  unfold maskAdj at eab eac eae eaf ebc ebe ebf ece ecf eef
  have ha : a < n := by omega
  have hAt := List.all_eq_true.mp hCheck a (List.mem_range.mpr ha)
  unfold checkNo5At at hAt
  dsimp only at hAt
  have hB := forallMaskSet_sound _ (rows.getD a 0) d 0 hAt b (Nat.zero_le b) (by omega) eab
  simp only [hab, ↓reduceIte] at hB
  have hCbit : ((rows.getD a 0) &&& (rows.getD b 0)).testBit c = true := by
    rw [Nat.testBit_and, eac, ebc, Bool.and_self]
  have hC := forallMaskSet_sound _ ((rows.getD a 0) &&& (rows.getD b 0)) d 0 hB c (Nat.zero_le c) (by omega) hCbit
  simp only [hbc, ↓reduceIte] at hC
  have hEbit : (((rows.getD a 0) &&& (rows.getD b 0)) &&& (rows.getD c 0)).testBit e = true := by
    rw [Nat.testBit_and, Nat.testBit_and, eae, ebe, ece]; rfl
  have hE := forallMaskSet_sound _ (((rows.getD a 0) &&& (rows.getD b 0)) &&& (rows.getD c 0)) d 0 hC e (Nat.zero_le e) (by omega) hEbit
  simp only [hce, ↓reduceIte] at hE
  have hFbit : ((((rows.getD a 0) &&& (rows.getD b 0)) &&& (rows.getD c 0)) &&& (rows.getD e 0)).testBit f = true := by
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, eaf, ebf, ecf, eef]; rfl
  have hF := forallMaskSet_sound _ ((((rows.getD a 0) &&& (rows.getD b 0)) &&& (rows.getD c 0)) &&& (rows.getD e 0)) d 0 hE f (Nat.zero_le f) (by omega) hFbit
  simp [hef] at hF

private theorem noClique6_at_of_check (n d : Nat) (rows : List Nat) (hn : n ≤ 2 ^ d)
    (a : Nat) (hCheck : checkNo6At d rows a = true) :
    ¬ (∃ b c e f g : Nat, a < b ∧ b < c ∧ c < e ∧ e < f ∧ f < g ∧ g < n ∧
        maskAdj rows a b = true ∧ maskAdj rows a c = true ∧ maskAdj rows a e = true ∧ maskAdj rows a f = true ∧ maskAdj rows a g = true ∧
        maskAdj rows b c = true ∧ maskAdj rows b e = true ∧ maskAdj rows b f = true ∧ maskAdj rows b g = true ∧
        maskAdj rows c e = true ∧ maskAdj rows c f = true ∧ maskAdj rows c g = true ∧
        maskAdj rows e f = true ∧ maskAdj rows e g = true ∧ maskAdj rows f g = true) := by
  rintro ⟨b, c, e, f, g, hab, hbc, hce, hef, hfg, hg,
          eab, eac, eae, eaf, eag, ebc, ebe, ebf, ebg, ece, ecf, ecg, eef, eeg, efg⟩
  unfold maskAdj at eab eac eae eaf eag ebc ebe ebf ebg ece ecf ecg eef eeg efg
  unfold checkNo6At at hCheck
  dsimp only at hCheck
  have hB := forallMaskSet_sound _ (rows.getD a 0) d 0 hCheck b (Nat.zero_le b) (by omega) eab
  simp only [hab, ↓reduceIte] at hB
  have hCbit : ((rows.getD a 0) &&& (rows.getD b 0)).testBit c = true := by
    rw [Nat.testBit_and, eac, ebc, Bool.and_self]
  have hC := forallMaskSet_sound _ ((rows.getD a 0) &&& (rows.getD b 0)) d 0 hB c (Nat.zero_le c) (by omega) hCbit
  simp only [hbc, ↓reduceIte] at hC
  have hEbit : (((rows.getD a 0) &&& (rows.getD b 0)) &&& (rows.getD c 0)).testBit e = true := by
    rw [Nat.testBit_and, Nat.testBit_and, eae, ebe, ece]; rfl
  have hE := forallMaskSet_sound _ (((rows.getD a 0) &&& (rows.getD b 0)) &&& (rows.getD c 0)) d 0 hC e (Nat.zero_le e) (by omega) hEbit
  simp only [hce, ↓reduceIte] at hE
  have hFbit : ((((rows.getD a 0) &&& (rows.getD b 0)) &&& (rows.getD c 0)) &&& (rows.getD e 0)).testBit f = true := by
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, eaf, ebf, ecf, eef]; rfl
  have hF := forallMaskSet_sound _ ((((rows.getD a 0) &&& (rows.getD b 0)) &&& (rows.getD c 0)) &&& (rows.getD e 0)) d 0 hE f (Nat.zero_le f) (by omega) hFbit
  simp only [hef, ↓reduceIte] at hF
  have hGbit : (((((rows.getD a 0) &&& (rows.getD b 0)) &&& (rows.getD c 0)) &&& (rows.getD e 0)) &&& (rows.getD f 0)).testBit g = true := by
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, eag, ebg, ecg, eeg, efg]; rfl
  have hG := forallMaskSet_sound _ (((((rows.getD a 0) &&& (rows.getD b 0)) &&& (rows.getD c 0)) &&& (rows.getD e 0)) &&& (rows.getD f 0)) d 0 hF g (Nat.zero_le g) (by omega) hGbit
  simp [hfg] at hG

private theorem noIndep5_of_comp (n : Nat) (rows nrows : List Nat)
    (hComp : ∀ u v : Nat, u < n → v < n → u < v → (maskAdj rows u v = false → maskAdj nrows u v = true))
    (hNoK5 : ¬ HasClique5 n (maskAdj nrows)) :
    ¬ HasIndep5 n (maskAdj rows) := by
  rintro ⟨a, b, c, d, e, hab, hbc, hcd, hde, he,
            eab, eac, ead, eae, ebc, ebd, ebe, ecd, ece, ede⟩
  exact hNoK5 ⟨a, b, c, d, e, hab, hbc, hcd, hde, he,
    hComp a b (by omega) (by omega) hab eab,
    hComp a c (by omega) (by omega) (by omega) eac,
    hComp a d (by omega) (by omega) (by omega) ead,
    hComp a e (by omega) (by omega) (by omega) eae,
    hComp b c (by omega) (by omega) hbc ebc,
    hComp b d (by omega) (by omega) (by omega) ebd,
    hComp b e (by omega) (by omega) (by omega) ebe,
    hComp c d (by omega) (by omega) hcd ecd,
    hComp c e (by omega) (by omega) (by omega) ece,
    hComp d e (by omega) (by omega) hde ede⟩

/-! ## Section 2: `R(5,5) > 42` Frontier Witness (Strictly Beyond `N=41`) -/

def r42Rows : List Nat := [572155212494, 1704052665193, 2156547967921, 2670263600227, 4227895688644, 4075394452238, 1141738615579, 3036839902741, 3878414641270, 1125873736935, 2596548600472, 2440014816182, 3692376122065, 568594243027, 1653054775216, 2172637291333, 2624604352137, 2504195632517, 2225257700174, 1359975900761, 242359954491, 501924907122, 3198191974118, 1663999898048, 1662025909123, 3732742190865, 2591756586053, 2438529977356, 475250661581, 668233921081, 1898605240434, 1581511136362, 3144696435145, 4056555131780, 485770536751, 3167342861402, 4157196508212, 3362329823276, 127077160092, 2316627403191, 218028888950, 803398426040]
def nr42Rows : List Nat := [3825891298608, 2693993845908, 2241498543178, 1727782910868, 170150822443, 322652058833, 3256307895460, 1361206608234, 519631869577, 3272172773656, 1801497909607, 1958031692873, 705670384942, 3829452259884, 2744991719503, 2225409187002, 1773442093430, 1893850747514, 2172788548785, 3038070086054, 4155685508036, 3896119506829, 1199850342681, 2734038224447, 2736003824764, 665270765806, 1806222816186, 1959382316019, 3922527414066, 3729275719110, 2498367528845, 2814387891093, 1249055108662, 332901444731, 3895096105168, 1196343911333, 172130526155, 898277734355, 3996091444067, 1531663294024, 3080505994377, 1395624829511]
def r42Adj : Nat → Nat → Bool := maskAdj r42Rows

private theorem r42_k5_0  : ((List.range 7).map (· + 0)).all  (checkNo5At 6 r42Rows)  = true := by decide
private theorem r42_k5_7  : ((List.range 7).map (· + 7)).all  (checkNo5At 6 r42Rows)  = true := by decide
private theorem r42_k5_14 : ((List.range 7).map (· + 14)).all (checkNo5At 6 r42Rows)  = true := by decide
private theorem r42_k5_21 : ((List.range 7).map (· + 21)).all (checkNo5At 6 r42Rows)  = true := by decide
private theorem r42_k5_28 : ((List.range 7).map (· + 28)).all (checkNo5At 6 r42Rows)  = true := by decide
private theorem r42_k5_35 : ((List.range 7).map (· + 35)).all (checkNo5At 6 r42Rows)  = true := by decide

private theorem r42_i5_0  : ((List.range 7).map (· + 0)).all  (checkNo5At 6 nr42Rows) = true := by decide
private theorem r42_i5_7  : ((List.range 7).map (· + 7)).all  (checkNo5At 6 nr42Rows) = true := by decide
private theorem r42_i5_14 : ((List.range 7).map (· + 14)).all (checkNo5At 6 nr42Rows) = true := by decide
private theorem r42_i5_21 : ((List.range 7).map (· + 21)).all (checkNo5At 6 nr42Rows) = true := by decide
private theorem r42_i5_28 : ((List.range 7).map (· + 28)).all (checkNo5At 6 nr42Rows) = true := by decide
private theorem r42_i5_35 : ((List.range 7).map (· + 35)).all (checkNo5At 6 nr42Rows) = true := by decide

private theorem r42_all_from_chunks (p : Nat → Bool)
    (h0 : ((List.range 7).map (· + 0)).all p = true)
    (h1 : ((List.range 7).map (· + 7)).all p = true)
    (h2 : ((List.range 7).map (· + 14)).all p = true)
    (h3 : ((List.range 7).map (· + 21)).all p = true)
    (h4 : ((List.range 7).map (· + 28)).all p = true)
    (h5 : ((List.range 7).map (· + 35)).all p = true) :
    (List.range 42).all p = true := by
  rw [List.all_eq_true]; intro a ha; rw [List.mem_range] at ha
  by_cases c0 : a < 7
  · exact List.all_eq_true.mp h0 a (List.mem_map.mpr ⟨a, List.mem_range.mpr c0, by omega⟩)
  · by_cases c1 : a < 14
    · exact List.all_eq_true.mp h1 a (List.mem_map.mpr ⟨a - 7, List.mem_range.mpr (by omega), by omega⟩)
    · by_cases c2 : a < 21
      · exact List.all_eq_true.mp h2 a (List.mem_map.mpr ⟨a - 14, List.mem_range.mpr (by omega), by omega⟩)
      · by_cases c3 : a < 28
        · exact List.all_eq_true.mp h3 a (List.mem_map.mpr ⟨a - 21, List.mem_range.mpr (by omega), by omega⟩)
        · by_cases c4 : a < 35
          · exact List.all_eq_true.mp h4 a (List.mem_map.mpr ⟨a - 28, List.mem_range.mpr (by omega), by omega⟩)
          · exact List.all_eq_true.mp h5 a (List.mem_map.mpr ⟨a - 35, List.mem_range.mpr (by omega), by omega⟩)

/-- Certified Pure-`Init` Ramsey frontier witness `R(5, 5) > 42` (`42`-vertex graph, zero `K_5`, zero `I_5`). -/
theorem ramsey_5_5_gt_42 :
    IsSymSimpleGraph 42 r42Adj ∧ ¬ HasClique5 42 r42Adj ∧ ¬ HasIndep5 42 r42Adj := by
  have hSym := symSimple_of_pow2 42 6 r42Rows (by decide) (by decide) (by decide)
  have hK5 := noClique5_of_check 42 6 r42Rows (by decide)
    (r42_all_from_chunks _ r42_k5_0 r42_k5_7 r42_k5_14 r42_k5_21 r42_k5_28 r42_k5_35)
  have hComp := comp_of_pow2 42 6 r42Rows nr42Rows (by decide) (by decide)
  have hNK5 := noClique5_of_check 42 6 nr42Rows (by decide)
    (r42_all_from_chunks _ r42_i5_0 r42_i5_7 r42_i5_14 r42_i5_21 r42_i5_28 r42_i5_35)
  exact ⟨hSym, hK5, noIndep5_of_comp 42 r42Rows nr42Rows hComp hNK5⟩

/-! ## Section 3: Circulant Shift-Invariance Helper for `Z_N` Ramsey Witnesses -/

def circCol (pal : List Nat) (u v : Nat) : Nat :=
  if u == v then 0 else pal.getD (if u < v then v - u else u - v) 0

private theorem circCol_sym (pal : List Nat) (u v : Nat) :
    circCol pal u v = circCol pal v u := by
  unfold circCol
  by_cases huv : u = v
  · subst huv; simp
  · have h1 : (u == v) = false := beq_false_of_ne huv
    have h2 : (v == u) = false := beq_false_of_ne (Ne.symm huv)
    rw [h1, h2]
    by_cases hlt : u < v
    · have hgt : ¬ v < u := by omega
      simp [hlt, hgt]
    · have hgt : v < u := by omega
      simp [hlt, hgt]

private theorem circCol_shift (pal : List Nat) (a u v : Nat) (hau : a ≤ u) (hav : a ≤ v) :
    circCol pal u v = circCol pal (u - a) (v - a) := by
  unfold circCol
  by_cases huv : u = v
  · subst huv; simp
  · have huv' : u - a ≠ v - a := by omega
    rw [beq_false_of_ne huv, beq_false_of_ne huv']
    by_cases hlt : u < v
    · have hlt' : u - a < v - a := by omega
      have hsub : (v - a) - (u - a) = v - u := by omega
      simp [hlt, hlt', hsub]
    · have hlt' : ¬ (u - a < v - a) := by omega
      have hsub : (u - a) - (v - a) = u - v := by omega
      simp [hlt, hlt', hsub]

private theorem circ_noK3_of_at0 (n d : Nat) (pal rows : List Nat) (c : Nat)
    (hn : n ≤ 2 ^ d)
    (hMatch : forallPow2 (fun u =>
      if u < n then
        forallPow2 (fun v =>
          if u < v && v < n then (decide (circCol pal u v = c) == maskAdj rows u v) else true) d 0
      else true) d 0 = true)
    (hAt0 : checkNo3At d rows 0 = true) :
    ¬ HasMonoK3 n (circCol pal) c := by
  have h0 := noClique3_at_of_check n d rows hn 0 hAt0
  have hEdge : ∀ u v : Nat, u < v → v < n → circCol pal u v = c → maskAdj rows u v = true := by
    intro u v huv hv hcol
    have hrow := forallPow2_sound _ d 0 hMatch u (Nat.zero_le u) (by omega)
    simp only [show u < n by omega, ↓reduceIte] at hrow
    have hcell := forallPow2_sound _ d 0 hrow v (Nat.zero_le v) (by omega)
    rw [decide_eq_true huv, decide_eq_true hv] at hcell
    simp only [Bool.and_self, ↓reduceIte, hcol, decide_true, beq_iff_eq] at hcell
    exact hcell.symm
  rintro ⟨a, b, e, hab, hbe, he, cab, cae, cbe⟩
  have cab' : circCol pal 0 (b - a) = c := by
    have hs := circCol_shift pal a a b (Nat.le_refl a) (by omega)
    rw [Nat.sub_self] at hs; exact hs.symm.trans cab
  have cae' : circCol pal 0 (e - a) = c := by
    have hs := circCol_shift pal a a e (Nat.le_refl a) (by omega)
    rw [Nat.sub_self] at hs; exact hs.symm.trans cae
  have cbe' : circCol pal (b - a) (e - a) = c := by
    have hs := circCol_shift pal a b e (by omega) (by omega)
    exact hs.symm.trans cbe
  exact h0 ⟨b - a, e - a, by omega, by omega, by omega,
    hEdge 0 (b - a) (by omega) (by omega) cab',
    hEdge 0 (e - a) (by omega) (by omega) cae',
    hEdge (b - a) (e - a) (by omega) (by omega) cbe'⟩

private theorem circ_noK4_of_at0 (n d : Nat) (pal rows : List Nat) (c : Nat)
    (hn : n ≤ 2 ^ d)
    (hMatch : forallPow2 (fun u =>
      if u < n then
        forallPow2 (fun v =>
          if u < v && v < n then (decide (circCol pal u v = c) == maskAdj rows u v) else true) d 0
      else true) d 0 = true)
    (hAt0 : checkNo4At d rows 0 = true) :
    ¬ HasMonoK4 n (circCol pal) c := by
  have h0 := noClique4_at_of_check n d rows hn 0 hAt0
  have hEdge : ∀ u v : Nat, u < v → v < n → circCol pal u v = c → maskAdj rows u v = true := by
    intro u v huv hv hcol
    have hrow := forallPow2_sound _ d 0 hMatch u (Nat.zero_le u) (by omega)
    simp only [show u < n by omega, ↓reduceIte] at hrow
    have hcell := forallPow2_sound _ d 0 hrow v (Nat.zero_le v) (by omega)
    rw [decide_eq_true huv, decide_eq_true hv] at hcell
    simp only [Bool.and_self, ↓reduceIte, hcol, decide_true, beq_iff_eq] at hcell
    exact hcell.symm
  rintro ⟨a, b, e, f, hab, hbe, hef, hf, cab, cae, caf, cbe, cbf, cef⟩
  have cab' : circCol pal 0 (b - a) = c := by
    have hs := circCol_shift pal a a b (Nat.le_refl a) (by omega)
    rw [Nat.sub_self] at hs; exact hs.symm.trans cab
  have cae' : circCol pal 0 (e - a) = c := by
    have hs := circCol_shift pal a a e (Nat.le_refl a) (by omega)
    rw [Nat.sub_self] at hs; exact hs.symm.trans cae
  have caf' : circCol pal 0 (f - a) = c := by
    have hs := circCol_shift pal a a f (Nat.le_refl a) (by omega)
    rw [Nat.sub_self] at hs; exact hs.symm.trans caf
  have cbe' : circCol pal (b - a) (e - a) = c := by
    have hs := circCol_shift pal a b e (by omega) (by omega)
    exact hs.symm.trans cbe
  have cbf' : circCol pal (b - a) (f - a) = c := by
    have hs := circCol_shift pal a b f (by omega) (by omega)
    exact hs.symm.trans cbf
  have cef' : circCol pal (e - a) (f - a) = c := by
    have hs := circCol_shift pal a e f (by omega) (by omega)
    exact hs.symm.trans cef
  exact h0 ⟨b - a, e - a, f - a, by omega, by omega, by omega, by omega,
    hEdge 0 (b - a) (by omega) (by omega) cab',
    hEdge 0 (e - a) (by omega) (by omega) cae',
    hEdge 0 (f - a) (by omega) (by omega) caf',
    hEdge (b - a) (e - a) (by omega) (by omega) cbe',
    hEdge (b - a) (f - a) (by omega) (by omega) cbf',
    hEdge (e - a) (f - a) (by omega) (by omega) cef'⟩

private theorem circ_valid_of_pal (n d k : Nat) (pal : List Nat)
    (hn : n ≤ 2 ^ d)
    (hPal : forallPow2 (fun idx => if 1 ≤ idx && idx < n then decide (pal.getD idx 0 < k) else true) d 0 = true) :
    IsValidEdgeColoring n k (circCol pal) := by
  refine ⟨?_, ?_⟩
  · intro u v hu hv huv
    unfold circCol
    rw [beq_false_of_ne huv]
    by_cases hlt : u < v
    · simp only [hlt, ↓reduceIte]
      have h := forallPow2_sound _ d 0 hPal (v - u) (Nat.zero_le _) (by omega)
      have h1 : 1 ≤ v - u := by omega
      have h2 : v - u < n := by omega
      rw [decide_eq_true h1, decide_eq_true h2] at h
      simp only [Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h
      exact h
    · simp only [hlt, ↓reduceIte]
      have h := forallPow2_sound _ d 0 hPal (u - v) (Nat.zero_le _) (by omega)
      have h1 : 1 ≤ u - v := by omega
      have h2 : u - v < n := by omega
      rw [decide_eq_true h1, decide_eq_true h2] at h
      simp only [Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h
      exact h
  · intro u v _ _
    exact circCol_sym pal u v

/-! ## Section 4: `R(3,3,3,4) > 79` (`Z_79` Circulant Witness, Beyond `R(3,3,3,3) >= 51`) -/

def r79Pal : List Nat := [0, 0, 3, 3, 3, 2, 0, 2, 2, 2, 3, 0, 3, 3, 0, 1, 1, 1, 3, 0, 2, 2, 2, 0, 3, 3, 3, 0, 1, 1, 3, 0, 2, 3, 2, 3, 0, 1, 1, 1, 1, 1, 1, 0, 3, 2, 3, 2, 0, 3, 1, 1, 0, 3, 3, 3, 0, 2, 2, 2, 0, 3, 1, 1, 1, 0, 3, 3, 0, 3, 2, 2, 2, 0, 2, 3, 3, 3, 0]
def r79Rows0 : List Nat := [312009459035763708020802, 19556008264212828688517, 39112016528425657377034, 78224033056851314754068, 156448066113702629508136, 312896132227405259016272, 21329354647495930679457, 42658709294991861358914, 85317418589983722717828, 170634837179967445435656, 341269674359934890871312, 78076438912555194389537, 156152877825110388779074, 312305755650220777558148, 20148601493126967763209, 40297202986253935526418, 80594405972507871052836, 161188811945015742105672, 322377623890031484211344, 40292337972748381069601, 80584675945496762139202, 161169351890993524278404, 322338703781987048556808, 40214497756659509760529, 80428995513319019521058, 160857991026638039042116, 321715982053276078084232, 38969054299237568815377, 77938108598475137630754, 155876217196950275261508, 311752434393900550523016, 19041958980486513692945, 38083917960973027385890, 76167835921946054771780, 152335671843892109543560, 304671343687784219087120, 4879777568253850821153, 9759555136507701642306, 19519110273015403284612, 39038220546030806569224, 78076441092061613138448, 156152882184123226276896, 312305764368246452553792, 20148618929178317754497, 40297237858356635508994, 80594475716713271017988, 161188951433426542035976, 322377902866853084071952, 40292895926391580790817, 80585791852783161581634, 161171583705566323163268, 322343167411132646326536, 40223425014950705299985, 80446850029901410599970, 160893700059802821199940, 321787400119605642399880, 39111890431896697446673, 78223780863793394893346, 156447561727586789786692, 312895123455173579573384, 21327337103032571793681, 42654674206065143587362, 85309348412130287174724, 170618696824260574349448, 341237393648521148698896, 78011877489727710044705, 156023754979455420089410, 312047509958910840178820, 19632110110507093004553, 39264220221014186009106, 78528440442028372018212, 157056880884056744036424, 314113761768113488072848, 23764613728912388792609, 47529227457824777585218, 95058454915649555170436, 190116909831299110340872, 380233819662598220681744, 156004729517881854010401]
def r79Rows1 : List Nat := [32285188488171847680, 64570376976343695360, 129140753952687390720, 258281507905374781440, 516563015810749562880, 1033126031621499125760, 2066252063242998251520, 4132504126485996503040, 8265008252971993006080, 16530016505943986012160, 33060033011887972024320, 66120066023775944048640, 132240132047551888097280, 264480264095103776194560, 528960528190207552389120, 453458146573100517425153, 302453383338886447497219, 443856870458307641351, 887713740916615282702, 1775427481833230565404, 3550854963666461130808, 7101709927332922261616, 14203419854665844523232, 28406839709331689046464, 56813679418663378092928, 113627358837326756185856, 227254717674653512371712, 454509435349307024743424, 304555960891299462133761, 4649011975284336914435, 9298023950568673828870, 18596047901137347657740, 37192095802274695315480, 74384191604549390630960, 148768383209098781261920, 297536766418197562523840, 595073532836395125047680, 585684155865475662742273, 566905401923636738131459, 529347894039958888909831, 454232878272603190466575, 304002846737891793580063, 3542783668468999807039, 7085567336937999614078, 14171134673875999228156, 28342269347751998456312, 56684538695503996912624, 113369077391007993825248, 226738154782015987650496, 453476309564031975300992, 302489709320749363248897, 516508834184139144707, 1033017668368278289414, 2066035336736556578828, 4132070673473113157656, 8264141346946226315312, 16528282693892452630624, 33056565387784905261248, 66113130775569810522496, 132226261551139621044992, 264452523102279242089984, 528905046204558484179968, 453347182601802381006849, 302231455396290174660611, 985265761968135, 1970531523936270, 3941063047872540, 7882126095745080, 15764252191490160, 31528504382980320, 63057008765960640, 126114017531921280, 252228035063842560, 504456070127685120, 1008912140255370240, 2017824280510740480, 4035648561021480960, 8071297122042961920, 16142594244085923840]
def r79Rows2 : List Nat := [27154616258760333591456, 54309232517520667182912, 108618465035041334365824, 217236930070082668731648, 434473860140165337463296, 264484810473016087573505, 528969620946032175147010, 453476332084749762940933, 302489754362184938528779, 516598917055289704471, 1033197834110579408942, 2066395668221158817884, 4132791336442317635768, 8265582672884635271536, 16531165345769270543072, 33062330691538541086144, 66124661383077082172288, 132249322766154164344576, 264498645532308328689152, 528997291064616657378304, 453531672321918727403521, 302600434836522867453955, 737959865731147554823, 1475919731462295109646, 2951839462924590219292, 5903678925849180438584, 11807357851698360877168, 23614715703396721754336, 47229431406793443508672, 94458862813586887017344, 188917725627173774034688, 377835451254347548069376, 151207992701380508785665, 302415985402761017571330, 369060998207447789573, 738121996414895579146, 1476243992829791158292, 2952487985659582316584, 5904975971319164633168, 11809951942638329266336, 23619903885276658532672, 47239807770553317065344, 94479615541106634130688, 188959231082213268261376, 377918462164426536522752, 151374014521538485692417, 302748029043076971384834, 1033148278839355416581, 2066296557678710833162, 4132593115357421666324, 8265186230714843332648, 16530372461429686665296, 33060744922859373330592, 66121489845718746661184, 132242979691437493322368, 264485959382874986644736, 528971918765749973289472, 453480927724185359225857, 302498945641056131098627, 534981474797674844167, 1069962949595349688334, 2139925899190699376668, 4279851798381398753336, 8559703596762797506672, 17119407193525595013344, 34238814387051190026688, 68477628774102380053376, 136955257548204760106752, 273910515096409520213504, 547821030192819040427008, 491179150578323493500929, 377895391349332399648771, 151327872891350211944455, 302655745782700423888910, 848581758086260424733, 1697163516172520849466, 3394327032345041698932, 6788654064690083397864, 13577308129380166795728]
def r79Rows3 : List Nat := [265266549324302373893148, 530533098648604747786296, 456603287489894908219505, 308743665172475229085923, 13024420537635870818759, 26048841075271741637518, 52097682150543483275036, 104195364301086966550072, 208390728602173933100144, 416781457204347866200288, 229100004601381145047489, 458200009202762290094978, 311937108598209992836869, 19411307389105398320651, 38822614778210796641302, 77645229556421593282604, 155290459112843186565208, 310580918225686373130416, 16698926644058158907745, 33397853288116317815490, 66795706576232635630980, 133591413152465271261960, 267182826304930542523920, 534365652609861085047840, 464268395412407582742593, 324073881017500578132099, 43684852227686568911111, 87369704455373137822222, 174739408910746275644444, 349478817821492551288888, 94494725835670515224689, 188989451671341030449378, 377978903342682060898756, 151494896878049534444425, 302989793756099068888850, 1516677704883550424613, 3033355409767100849226, 6066710819534201698452, 12133421639068403396904, 24266843278136806793808, 48533686556273613587616, 97067373112547227175232, 194134746225094454350464, 388269492450188908700928, 172076075093063230048769, 344152150186126460097538, 83841390564938332841989, 167682781129876665683978, 335365562259753331367956, 66268214712192075382825, 132536429424384150765650, 265072858848768301531300, 530145717697536603062600, 455828525587758618772113, 307194141368202650191139, 9925372929090713029191, 19850745858181426058382, 39701491716362852116764, 79402983432725704233528, 158805966865451408467056, 317611933730902816934112, 30760957654491046515137, 61521915308982093030274, 123043830617964186060548, 246087661235928372121096, 492175322471856744242192, 379887735136398901131297, 155312560465483214909507, 310625120930966429819014, 16787332054618272284941, 33574664109236544569882, 67149328218473089139764, 134298656436946178279528, 268597312873892356559056, 537194625747784713118112, 469926341688254838883137, 335389773569195090413187, 66316637331075593473287, 132633274662151186946574]
def r79Col : Nat → Nat → Nat := circCol r79Pal

private theorem r79_valid_chk : forallPow2 (fun idx => if 1 ≤ idx && idx < 79 then decide (r79Pal.getD idx 0 < 4) else true) 7 0 = true := by decide
private theorem r79_m0 : forallPow2 (fun u => if u < 79 then forallPow2 (fun v => if u < v && v < 79 then (decide (circCol r79Pal u v = 0) == maskAdj r79Rows0 u v) else true) 7 0 else true) 7 0 = true := by decide
private theorem r79_m1 : forallPow2 (fun u => if u < 79 then forallPow2 (fun v => if u < v && v < 79 then (decide (circCol r79Pal u v = 1) == maskAdj r79Rows1 u v) else true) 7 0 else true) 7 0 = true := by decide
private theorem r79_m2 : forallPow2 (fun u => if u < 79 then forallPow2 (fun v => if u < v && v < 79 then (decide (circCol r79Pal u v = 2) == maskAdj r79Rows2 u v) else true) 7 0 else true) 7 0 = true := by decide
private theorem r79_m3 : forallPow2 (fun u => if u < 79 then forallPow2 (fun v => if u < v && v < 79 then (decide (circCol r79Pal u v = 3) == maskAdj r79Rows3 u v) else true) 7 0 else true) 7 0 = true := by decide
private theorem r79_c0_at0 : checkNo3At 7 r79Rows0 0 = true := by decide
private theorem r79_c1_at0 : checkNo3At 7 r79Rows1 0 = true := by decide
private theorem r79_c2_at0 : checkNo3At 7 r79Rows2 0 = true := by decide
private theorem r79_c3_at0 : checkNo4At 7 r79Rows3 0 = true := by decide

/-- Certified Pure-`Init` 4-color Ramsey witness `R(3, 3, 3, 4) > 79` (`Z_79` circulant). -/
theorem ramsey_3_3_3_4_gt_79 :
    IsValidEdgeColoring 79 4 r79Col ∧
    ¬ HasMonoK3 79 r79Col 0 ∧
    ¬ HasMonoK3 79 r79Col 1 ∧
    ¬ HasMonoK3 79 r79Col 2 ∧
    ¬ HasMonoK4 79 r79Col 3 :=
  ⟨circ_valid_of_pal 79 7 4 r79Pal (by decide) r79_valid_chk,
   circ_noK3_of_at0 79 7 r79Pal r79Rows0 0 (by decide) r79_m0 r79_c0_at0,
   circ_noK3_of_at0 79 7 r79Pal r79Rows1 1 (by decide) r79_m1 r79_c1_at0,
   circ_noK3_of_at0 79 7 r79Pal r79Rows2 2 (by decide) r79_m2 r79_c2_at0,
   circ_noK4_of_at0 79 7 r79Pal r79Rows3 3 (by decide) r79_m3 r79_c3_at0⟩

/-! ## Section 5: `R(4,5) > 24`, `R(3,3,4) > 29`, and `R(4,6) > 33` Circulant Witnesses -/

def r24Rows : List Nat := [13730582, 10683949, 4590683, 9181366, 1585517, 3171034, 6342068, 12684136, 8591057, 404899, 809798, 1619596, 3239192, 6478384, 12956768, 9136321, 1495427, 2990854, 5981708, 11963416, 7149617, 14299234, 11821253, 6865291]
def nr24Rows : List Nat := [3046632, 6093264, 12186528, 7595841, 15191682, 13606149, 10435083, 4092951, 8185902, 16371804, 15966393, 15155571, 13533927, 10290639, 3804063, 7608126, 15216252, 13655289, 10533363, 4289511, 8579022, 380829, 761658, 1523316]
def r24Adj : Nat → Nat → Bool := maskAdj r24Rows

private theorem r24_k4_all : (List.range 24).all (checkNo4At 5 r24Rows) = true := by decide
private theorem r24_i5_all : (List.range 24).all (checkNo5At 5 nr24Rows) = true := by decide

private theorem noClique4_of_check (n d : Nat) (rows : List Nat)
    (hn : n ≤ 2 ^ d) (hCheck : (List.range n).all (checkNo4At d rows) = true) :
    ¬ HasClique4 n (maskAdj rows) := by
  rintro ⟨a, b, c, e, hab, hbc, hce, he, eab, eac, eae, ebc, ebe, ece⟩
  have hAt := List.all_eq_true.mp hCheck a (List.mem_range.mpr (by omega))
  exact noClique4_at_of_check n d rows hn a hAt ⟨b, c, e, hab, hbc, hce, he, eab, eac, eae, ebc, ebe, ece⟩

/-- Certified Pure-`Init` Ramsey witness `R(4, 5) > 24` (`Z_24` circulant). -/
theorem ramsey_4_5_gt_24 :
    IsSymSimpleGraph 24 r24Adj ∧ ¬ HasClique4 24 r24Adj ∧ ¬ HasIndep5 24 r24Adj := by
  have hSym := symSimple_of_pow2 24 5 r24Rows (by decide) (by decide) (by decide)
  have hK4 := noClique4_of_check 24 5 r24Rows (by decide) r24_k4_all
  have hComp := comp_of_pow2 24 5 r24Rows nr24Rows (by decide) (by decide)
  have hNK5 := noClique5_of_check 24 5 nr24Rows (by decide) r24_i5_all
  exact ⟨hSym, hK4, noIndep5_of_comp 24 r24Rows nr24Rows hComp hNK5⟩

def r29Pal : List Nat := [0, 1, 0, 2, 1, 0, 2, 2, 0, 0, 1, 2, 1, 2, 2, 2, 2, 1, 2, 1, 0, 0, 2, 2, 0, 1, 2, 0, 1]
def r29Rows0 : List Nat := [154141476, 308282952, 79694993, 159389986, 318779972, 100689033, 201378066, 402756132, 268641353, 411795, 823590, 1647180, 3294360, 6588720, 13177440, 26354880, 52709760, 105419520, 210839040, 421678080, 306485249, 76099587, 152199174, 304398348, 71925785, 143851570, 287703140, 38535369, 77070738]
def r29Rows1 : List Nat := [302650386, 68429861, 136859722, 273719444, 10567977, 21135954, 42271908, 84543816, 169087632, 338175264, 139479617, 278959234, 21047557, 42095114, 84190228, 168380456, 336760912, 136650913, 273301826, 9732741, 19465482, 38930964, 77861928, 155723856, 311447712, 86024513, 172049026, 344098052, 151325193]
def r29Rows2 : List Nat := [80079048, 160158096, 320316192, 103761473, 207522946, 415045892, 293220873, 49570835, 99141670, 198283340, 396566680, 256262449, 512524898, 488178885, 439486859, 342102807, 147334703, 294669406, 52467901, 104935802, 209871604, 419743208, 302615505, 68360099, 136720198, 273440396, 10009881, 20019762, 40039524]
def r29Col : Nat → Nat → Nat := circCol r29Pal

private theorem r29_valid_chk : forallPow2 (fun idx => if 1 ≤ idx && idx < 29 then decide (r29Pal.getD idx 0 < 3) else true) 5 0 = true := by decide
private theorem r29_m0 : forallPow2 (fun u => if u < 29 then forallPow2 (fun v => if u < v && v < 29 then (decide (circCol r29Pal u v = 0) == maskAdj r29Rows0 u v) else true) 5 0 else true) 5 0 = true := by decide
private theorem r29_m1 : forallPow2 (fun u => if u < 29 then forallPow2 (fun v => if u < v && v < 29 then (decide (circCol r29Pal u v = 1) == maskAdj r29Rows1 u v) else true) 5 0 else true) 5 0 = true := by decide
private theorem r29_m2 : forallPow2 (fun u => if u < 29 then forallPow2 (fun v => if u < v && v < 29 then (decide (circCol r29Pal u v = 2) == maskAdj r29Rows2 u v) else true) 5 0 else true) 5 0 = true := by decide
private theorem r29_c0_at0 : checkNo3At 5 r29Rows0 0 = true := by decide
private theorem r29_c1_at0 : checkNo3At 5 r29Rows1 0 = true := by decide
private theorem r29_c2_at0 : checkNo4At 5 r29Rows2 0 = true := by decide

/-- Certified Pure-`Init` 3-color Ramsey witness `R(3, 3, 4) > 29` (`Z_29` circulant). -/
theorem ramsey_3_3_4_gt_29 :
    IsValidEdgeColoring 29 3 r29Col ∧
    ¬ HasMonoK3 29 r29Col 0 ∧
    ¬ HasMonoK3 29 r29Col 1 ∧
    ¬ HasMonoK4 29 r29Col 2 :=
  ⟨circ_valid_of_pal 29 5 3 r29Pal (by decide) r29_valid_chk,
   circ_noK3_of_at0 29 5 r29Pal r29Rows0 0 (by decide) r29_m0 r29_c0_at0,
   circ_noK3_of_at0 29 5 r29Pal r29Rows1 1 (by decide) r29_m1 r29_c1_at0,
   circ_noK4_of_at0 29 5 r29Pal r29Rows2 2 (by decide) r29_m2 r29_c2_at0⟩

def r33Rows : List Nat := [4335556866, 81179141, 162358282, 324716564, 649433128, 1298866256, 2597732512, 5195465024, 1800995457, 3601990914, 7203981828, 5818029065, 3046123539, 6092247078, 3594559565, 7189119130, 5788303669, 2986672747, 5973345494, 3356756397, 6713512794, 4837090997, 1084247403, 2168494806, 4336989612, 84044633, 168089266, 336178532, 672357064, 1344714128, 2689428256, 5378856512, 2167778433]
def nr33Rows : List Nat := [4254377724, 8508755448, 8427576305, 8265218019, 7940501447, 7291068303, 5992202015, 3394469439, 6788938878, 4987943165, 1385951739, 2771903478, 5543806956, 2497679321, 4995358642, 1400782693, 2801565386, 5603130772, 2616326953, 5232653906, 1875373221, 3750746442, 7501492884, 6413051177, 4236167763, 8472335526, 8354736461, 8119538331, 7649142071, 6708349551, 4826764511, 1063594431, 2127188862]
def r33Adj : Nat → Nat → Bool := maskAdj r33Rows

private theorem r33_k4_all : (List.range 33).all (checkNo4At 6 r33Rows) = true := by decide
private theorem r33_i6_0 : ((List.range 16).map (· + 0)).all (checkNo6At 6 nr33Rows) = true := by decide
private theorem r33_i6_1 : ((List.range 17).map (· + 16)).all (checkNo6At 6 nr33Rows) = true := by decide

private theorem r33_i6_all : (List.range 33).all (checkNo6At 6 nr33Rows) = true := by
  rw [List.all_eq_true]; intro a ha; rw [List.mem_range] at ha
  by_cases h16 : a < 16
  · exact List.all_eq_true.mp r33_i6_0 a (List.mem_map.mpr ⟨a, List.mem_range.mpr h16, by omega⟩)
  · exact List.all_eq_true.mp r33_i6_1 a (List.mem_map.mpr ⟨a - 16, List.mem_range.mpr (by omega), by omega⟩)

private theorem noIndep6_of_check (n d : Nat) (rows nrows : List Nat) (hn : n ≤ 2 ^ d)
    (hComp : ∀ u v : Nat, u < n → v < n → u < v → (maskAdj rows u v = false → maskAdj nrows u v = true))
    (hCheck : (List.range n).all (checkNo6At d nrows) = true) :
    ¬ HasIndep6 n (maskAdj rows) := by
  rintro ⟨a, b, c, e, f, g, hab, hbc, hce, hef, hfg, hg,
            eab, eac, eae, eaf, eag, ebc, ebe, ebf, ebg, ece, ecf, ecg, eef, eeg, efg⟩
  have hAt := List.all_eq_true.mp hCheck a (List.mem_range.mpr (by omega))
  exact noClique6_at_of_check n d nrows hn a hAt ⟨b, c, e, f, g, hab, hbc, hce, hef, hfg, hg,
    hComp a b (by omega) (by omega) hab eab,
    hComp a c (by omega) (by omega) (by omega) eac,
    hComp a e (by omega) (by omega) (by omega) eae,
    hComp a f (by omega) (by omega) (by omega) eaf,
    hComp a g (by omega) (by omega) (by omega) eag,
    hComp b c (by omega) (by omega) hbc ebc,
    hComp b e (by omega) (by omega) (by omega) ebe,
    hComp b f (by omega) (by omega) (by omega) ebf,
    hComp b g (by omega) (by omega) (by omega) ebg,
    hComp c e (by omega) (by omega) hce ece,
    hComp c f (by omega) (by omega) (by omega) ecf,
    hComp c g (by omega) (by omega) (by omega) ecg,
    hComp e f (by omega) (by omega) hef eef,
    hComp e g (by omega) (by omega) (by omega) eeg,
    hComp f g (by omega) (by omega) hfg efg⟩

/-- Certified Pure-`Init` Ramsey witness `R(4, 6) > 33` (`Z_33` circulant). -/
theorem ramsey_4_6_gt_33 :
    IsSymSimpleGraph 33 r33Adj ∧ ¬ HasClique4 33 r33Adj ∧ ¬ HasIndep6 33 r33Adj := by
  have hSym := symSimple_of_pow2 33 6 r33Rows (by decide) (by decide) (by decide)
  have hK4 := noClique4_of_check 33 6 r33Rows (by decide) r33_k4_all
  have hComp := comp_of_pow2 33 6 r33Rows nr33Rows (by decide) (by decide)
  have hNK6 := noIndep6_of_check 33 6 r33Rows nr33Rows (by decide) hComp r33_i6_all
  exact ⟨hSym, hK4, hNK6⟩

/-! ## Section 6: Additive Frontiers `WS(5) >= 176` & `W(3,3,3,3) > 73` -/

def IsWeakSumFreeColoring (k bound : Nat) (col : Nat → Nat) : Prop :=
  (∀ x : Nat, 1 ≤ x → x ≤ bound → col x < k) ∧
  ∀ x y z : Nat, 1 ≤ x → x < y → x + y = z → z ≤ bound →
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
  · intro x y z hx hxy hsum hz ⟨h1, h2⟩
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

def ws5Mask : Nat := 3960007564628596616682869089917677531605732068938443413129233022970232359970413127336430975454953770629766169551670947241406158488830768074423071543794483726336
def ws5Col (n : Nat) : Nat := (ws5Mask >>> (3 * n)) &&& 7

private theorem ws5_col_ok :
    forallPow2 (fun x => if 1 ≤ x && x ≤ 176 then decide (ws5Col x < 5) else true) 8 0 = true := by decide
private theorem ws5_tri_ok :
    forallPow2 (fun x =>
      if 1 ≤ x && x ≤ 176 then
        forallPow2 (fun y =>
          if x < y && x + y ≤ 176 then !(ws5Col x == ws5Col y && ws5Col y == ws5Col (x + y))
          else true) 8 0
      else true) 8 0 = true := by decide

/-- Certified Pure-`Init` Weak Schur witness `WS(5) >= 176` (`5`-coloring of `{1..176}`). -/
theorem ws5_witness_176 : IsWeakSumFreeColoring 5 176 ws5Col :=
  isWeakSumFree_of_pow2 5 176 8 ws5Col (by decide) ws5_col_ok ws5_tri_ok

def IsAP3FreeColoring (k bound : Nat) (col : Nat → Nat) : Prop :=
  (∀ x : Nat, 1 ≤ x → x ≤ bound → col x < k) ∧
  ∀ a d : Nat, 1 ≤ a → 1 ≤ d → a + 2 * d ≤ bound →
    ¬ (col a = col (a + d) ∧ col (a + d) = col (a + 2 * d))

private theorem isAP3Free_of_pow2 (k bound dim : Nat) (col : Nat → Nat)
    (hBound : bound < 2 ^ dim)
    (hCol : forallPow2 (fun x => if 1 ≤ x && x ≤ bound then decide (col x < k) else true) dim 0 = true)
    (hAP : forallPow2 (fun a =>
      if 1 ≤ a && a ≤ bound then
        forallPow2 (fun d =>
          if 1 ≤ d && a + 2 * d ≤ bound then !(col a == col (a + d) && col (a + d) == col (a + 2 * d))
          else true) dim 0
      else true) dim 0 = true) :
    IsAP3FreeColoring k bound col := by
  refine ⟨?_, ?_⟩
  · intro x hx1 hx2
    have h := forallPow2_sound _ dim 0 hCol x (Nat.zero_le x) (by omega)
    rw [decide_eq_true hx1, decide_eq_true hx2] at h
    simp only [Bool.and_self, ↓reduceIte, decide_eq_true_eq] at h
    exact h
  · intro a d ha hd hbd ⟨h1, h2⟩
    have hrow := forallPow2_sound _ dim 0 hAP a (Nat.zero_le a) (by omega)
    have hale : a ≤ bound := by omega
    rw [decide_eq_true ha, decide_eq_true hale] at hrow
    simp only [Bool.and_self, ↓reduceIte] at hrow
    have hcell := forallPow2_sound _ dim 0 hrow d (Nat.zero_le d) (by omega)
    rw [decide_eq_true hd, decide_eq_true hbd] at hcell
    simp only [Bool.and_self, ↓reduceIte, h1, h2, beq_self_eq_true, Bool.not_true] at hcell
    contradiction

def vdw73Mask : Nat := 263798835413374413388019149364417975004405872
def vdw73Col (n : Nat) : Nat := (vdw73Mask >>> (2 * n)) &&& 3

private theorem vdw73_col_ok :
    forallPow2 (fun x => if 1 ≤ x && x ≤ 73 then decide (vdw73Col x < 4) else true) 7 0 = true := by decide
private theorem vdw73_ap_ok :
    forallPow2 (fun a =>
      if 1 ≤ a && a ≤ 73 then
        forallPow2 (fun d =>
          if 1 ≤ d && a + 2 * d ≤ 73 then !(vdw73Col a == vdw73Col (a + d) && vdw73Col (a + d) == vdw73Col (a + 2 * d))
          else true) 7 0
      else true) 7 0 = true := by decide

/-- Certified Pure-`Init` 4-color Van der Waerden 3-AP witness `W(3, 3, 3, 3) > 73`. -/
theorem vdw_4_3_gt_73 : IsAP3FreeColoring 4 73 vdw73Col :=
  isAP3Free_of_pow2 4 73 7 vdw73Col (by decide) vdw73_col_ok vdw73_ap_ok

end Math.SpectralRamseyCert
