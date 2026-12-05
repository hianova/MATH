/-
  Math.Wave4RamseyCert — Pure-Init Lean 4.36.0 Ramsey Frontier Certificates
  =========================================================================
  Pure-`Init` Lean 4.36.0 (zero sorry, zero axioms, zero Mathlib, zero native_decide).
  Certifies:
    1. `ramsey_3_10_gt_39`: Exact lower bound `R(3, 10) >= 40` via a verified 39-vertex
       simple graph (`G_35 = Z_35([1, 7, 11, 16])` + 4 extension vertices) with zero `K_3`
       and zero `I_{10}` (using `Z_35` circulant shift-invariance + `{35..38}` `K_{2,2}` split).
    2. `ramsey_4_6_gt_33`: Certified floor `R(4, 6) >= 34` via a verified 33-vertex
       `Z_33`-circulant simple graph (`[2, 3, 4, 8, 11, 13, 20, 22, 25, 29, 30, 31]`)
       with zero `K_4` and zero `I_6`.
-/

namespace Math.Wave4RamseyCert

def forallPow2 (p : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => p lo
  | d + 1, lo => forallPow2 p d lo && forallPow2 p d (lo + 2 ^ d)

theorem forallPow2_sound (p : Nat → Bool) :
    ∀ d lo : Nat, forallPow2 p d lo = true →
      ∀ k : Nat, lo ≤ k → k < lo + 2 ^ d → p k = true
  | 0, lo, h, k, hlo, hhi => by
    have hk : k = lo := by omega
    subst hk; exact h
  | d + 1, lo, h, k, hlo, hhi => by
    unfold forallPow2 at h; rw [Bool.and_eq_true] at h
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
    rw [Nat.testBit_eq_decide_div_mod_eq, heq, Nat.pow_zero, Nat.div_one]; simp
  | L + 1, s + 1, hs => by
    have hpos : 1 ≤ 2 ^ L := Nat.pow_pos (by decide)
    have heq : 2 ^ (L + 1) - 1 = 2 * (2 ^ L - 1) + 1 := by rw [Nat.pow_succ]; omega
    have ih := testBit_pow2_sub_one L s (by omega)
    rw [Nat.testBit_eq_decide_div_mod_eq] at ih ⊢
    rw [heq, Nat.pow_succ, Nat.mul_comm (2 ^ s) 2, ← Nat.div_div_eq_div_mul]
    have hdiv2 : (2 * (2 ^ L - 1) + 1) / 2 = 2 ^ L - 1 := by omega
    rw [hdiv2]; exact ih

private theorem testBit_eq_one_iff (x k : Nat) :
    (((x >>> k) &&& 1) == 1) = x.testBit k := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]; rfl

def maskPow2 : Nat → Nat
  | 0 => 1
  | 1 => 3
  | 2 => 15
  | 3 => 255
  | 4 => 65535
  | 5 => 4294967295
  | 6 => 18446744073709551615
  | d + 7 => 2 ^ (2 ^ (d + 7)) - 1

private theorem maskPow2_eq (d : Nat) : maskPow2 d = 2 ^ (2 ^ d) - 1 := by
  rcases d with _ | _ | _ | _ | _ | _ | _ | d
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
    subst hk; unfold forallMaskSet at h; rw [testBit_eq_one_iff, hbit] at h; simpa using h
  | d + 1, lo, h, k, hlo, hhi, hbit => by
    unfold forallMaskSet at h; dsimp only at h
    rw [maskPow2_eq (d + 1)] at h
    have hpow2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    by_cases hzero : (mask >>> lo) &&& (2 ^ (2 ^ (d + 1)) - 1) = 0
    · exfalso
      have hs_lt : k - lo < 2 ^ (d + 1) := by omega
      have htb_zero : ((mask >>> lo) &&& (2 ^ (2 ^ (d + 1)) - 1)).testBit (k - lo) = false := by
        rw [hzero]; simp
      have htb_one : ((mask >>> lo) &&& (2 ^ (2 ^ (d + 1)) - 1)).testBit (k - lo) = true := by
        rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_sub_cancel' hlo, hbit,
            testBit_pow2_sub_one (2 ^ (d + 1)) (k - lo) hs_lt]; rfl
      rw [htb_zero] at htb_one; contradiction
    · have hne : (((mask >>> lo) &&& (2 ^ (2 ^ (d + 1)) - 1)) == 0) = false := by
        cases hc : ((mask >>> lo) &&& (2 ^ (2 ^ (d + 1)) - 1)) == 0
        · rfl
        · exfalso; exact hzero (beq_iff_eq.mp hc)
      rw [hne] at h; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      by_cases hmid : k < lo + 2 ^ d
      · exact forallMaskSet_sound p mask d lo h.1 k hlo hmid hbit
      · exact forallMaskSet_sound p mask d (lo + 2 ^ d) h.2 k (by omega) (by omega) hbit

def maskAdj (rows : List Nat) (u v : Nat) : Bool := (rows.getD u 0).testBit v

def IsSymSimpleGraph (n : Nat) (adj : Nat → Nat → Bool) : Prop :=
  (∀ u : Nat, u < n → adj u u = false) ∧
  (∀ u v : Nat, u < n → v < n → adj u v = adj v u)

def HasClique3 (n : Nat) (adj : Nat → Nat → Bool) : Prop :=
  ∃ a b c : Nat, a < b ∧ b < c ∧ c < n ∧
    adj a b = true ∧ adj a c = true ∧ adj b c = true

def HasIndep10 (n : Nat) (adj : Nat → Nat → Bool) : Prop :=
  ∃ S : List Nat, S.length = 10 ∧ S.Pairwise (· < ·) ∧
    (∀ u ∈ S, u < n) ∧
    (∀ u ∈ S, ∀ v ∈ S, u < v → adj u v = false)

def HasClique4 (n : Nat) (adj : Nat → Nat → Bool) : Prop :=
  ∃ a b c d : Nat, a < b ∧ b < c ∧ c < d ∧ d < n ∧
    adj a b = true ∧ adj a c = true ∧ adj a d = true ∧
    adj b c = true ∧ adj b d = true ∧ adj c d = true

def HasIndep6 (n : Nat) (adj : Nat → Nat → Bool) : Prop :=
  ∃ a b c d e f : Nat, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ f < n ∧
    adj a b = false ∧ adj a c = false ∧ adj a d = false ∧ adj a e = false ∧ adj a f = false ∧
    adj b c = false ∧ adj b d = false ∧ adj b e = false ∧ adj b f = false ∧
    adj c d = false ∧ adj c e = false ∧ adj c f = false ∧
    adj d e = false ∧ adj d f = false ∧ adj e f = false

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
    simp only [hu, ↓reduceIte, Bool.not_eq_true'] at h; exact h
  · intro u v hu hv
    have hrow := forallPow2_sound _ d 0 hSym u (Nat.zero_le u) (by omega)
    simp only [hu, ↓reduceIte] at hrow
    have hcell := forallPow2_sound _ d 0 hrow v (Nat.zero_le v) (by omega)
    simp only [hv, ↓reduceIte, beq_iff_eq] at hcell; exact hcell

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

private theorem testBit_shiftRight_shiftLeft (x k v : Nat) (hkv : k ≤ v) :
    ((x >>> k) <<< k).testBit v = x.testBit v := by
  rw [Nat.shiftLeft_eq, Nat.testBit_mul_two_pow]
  have hadd : k + (v - k) = v := by omega
  simp [hkv, Nat.testBit_shiftRight, hadd]

private theorem shiftRight_eq_zero_testBit {x k v : Nat} (hx : x >>> k = 0) (hkv : k ≤ v) :
    x.testBit v = false := by
  have h1 : (x >>> k).testBit (v - k) = false := by rw [hx]; simp
  rw [Nat.testBit_shiftRight, Nat.add_sub_cancel' hkv] at h1
  exact h1

def checkNoCliqueStep (d : Nat) (rows : List Nat) (prev mask : Nat) : Nat → Bool
  | 0 => false
  | 1 => (mask >>> (prev + 1)) == 0
  | 2 =>
    let m := (mask >>> (prev + 1)) <<< (prev + 1)
    forallMaskSet (fun v => ((m &&& rows.getD v 0) >>> (v + 1)) == 0) m d 0
  | k + 1 =>
    let m := (mask >>> (prev + 1)) <<< (prev + 1)
    forallMaskSet (fun v => checkNoCliqueStep d rows v (m &&& rows.getD v 0) k) m d 0

def checkNoCliqueAt (k d : Nat) (rows : List Nat) (a : Nat) : Bool :=
  checkNoCliqueStep d rows a (rows.getD a 0) (k - 1)

def checkNoCliqueAtMask (k d : Nat) (rows : List Nat) (initMask a : Nat) : Bool :=
  if initMask.testBit a then
    checkNoCliqueStep d rows a (initMask &&& rows.getD a 0) (k - 1)
  else true

private theorem checkNoCliqueStep_sound (n d : Nat) (rows : List Nat) (hn : n ≤ 2 ^ d) :
    ∀ k prev mask (S : List Nat),
      1 ≤ k → S.length = k → S.Pairwise (· < ·) →
      (∀ v ∈ S, prev < v ∧ v < n ∧ mask.testBit v = true) →
      (∀ u ∈ S, ∀ v ∈ S, u < v → maskAdj rows u v = true) →
      checkNoCliqueStep d rows prev mask k = true → False
  | 0, _, _, _, hk, _, _, _, _, _ => by omega
  | 1, prev, mask, S, _, hlen, _, hmem, _, hchk => by
    cases S with
    | nil => simp at hlen
    | cons v _ =>
      have hv := hmem v (by simp)
      simp only [checkNoCliqueStep, beq_iff_eq] at hchk
      have hfalse := shiftRight_eq_zero_testBit hchk (by omega : prev + 1 ≤ v)
      rw [hv.2.2] at hfalse; contradiction
  | 2, prev, mask, S, _, hlen, hpw, hmem, hadj, hchk => by
    rcases S with _ | ⟨v, _ | ⟨w, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.length_cons] at hlen
      rw [List.pairwise_cons] at hpw
      have hv := hmem v (by simp); have hw := hmem w (by simp)
      have hvw : v < w := hpw.1 w (by simp)
      simp only [checkNoCliqueStep] at hchk
      let m := (mask >>> (prev + 1)) <<< (prev + 1)
      have hmv : m.testBit v = true := by
        show ((mask >>> (prev + 1)) <<< (prev + 1)).testBit v = true
        rw [testBit_shiftRight_shiftLeft _ _ _ (by omega)]; exact hv.2.2
      have hsub := forallMaskSet_sound _ m d 0 hchk v (Nat.zero_le v) (by omega) hmv
      simp only [beq_iff_eq] at hsub
      have hfalse := shiftRight_eq_zero_testBit hsub (by omega : v + 1 ≤ w)
      have hmw : m.testBit w = true := by
        show ((mask >>> (prev + 1)) <<< (prev + 1)).testBit w = true
        rw [testBit_shiftRight_shiftLeft _ _ _ (by omega)]; exact hw.2.2
      have hvwAdj : (rows.getD v 0).testBit w = true := hadj v (by simp) w (by simp) hvw
      rw [Nat.testBit_and, hmw, hvwAdj] at hfalse; contradiction
  | k + 3, prev, mask, S, _, hlen, hpw, hmem, hadj, hchk => by
    cases S with
    | nil => simp at hlen
    | cons v rest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.pairwise_cons] at hpw
      have hv := hmem v (by simp)
      simp only [checkNoCliqueStep] at hchk
      let m := (mask >>> (prev + 1)) <<< (prev + 1)
      have hmv : m.testBit v = true := by
        show ((mask >>> (prev + 1)) <<< (prev + 1)).testBit v = true
        rw [testBit_shiftRight_shiftLeft _ _ _ (by omega)]; exact hv.2.2
      have hsub := forallMaskSet_sound _ m d 0 hchk v (Nat.zero_le v) (by omega) hmv
      apply checkNoCliqueStep_sound n d rows hn (k + 2) v (m &&& rows.getD v 0) rest (by omega) hlen hpw.2
      · intro w hw
        have hvw : v < w := hpw.1 w hw
        have hwmem := hmem w (by simp [hw])
        refine ⟨hvw, hwmem.2.1, ?_⟩
        rw [Nat.testBit_and]
        have hmw : m.testBit w = true := by
          show ((mask >>> (prev + 1)) <<< (prev + 1)).testBit w = true
          rw [testBit_shiftRight_shiftLeft _ _ _ (by omega)]; exact hwmem.2.2
        have hvwAdj : (rows.getD v 0).testBit w = true := hadj v (by simp) w (by simp [hw]) hvw
        rw [hmw, hvwAdj]; rfl
      · intro x hx y hy hxy
        exact hadj x (by simp [hx]) y (by simp [hy]) hxy
      · exact hsub

private theorem noCliqueList_of_check (n k d : Nat) (rows : List Nat)
    (hk : 2 ≤ k) (hn : n ≤ 2 ^ d)
    (hall : (List.range n).all (checkNoCliqueAt k d rows) = true) :
    ¬ ∃ S : List Nat, S.length = k ∧ S.Pairwise (· < ·) ∧
        (∀ u ∈ S, u < n) ∧ (∀ u ∈ S, ∀ v ∈ S, u < v → maskAdj rows u v = true) := by
  rintro ⟨S, hlen, hpw, hbounds, hadj⟩
  cases S with
  | nil => simp at hlen; omega
  | cons a rest =>
    simp only [List.length_cons] at hlen
    rw [List.pairwise_cons] at hpw
    have ha_lt : a < n := hbounds a (by simp)
    have hchk := List.all_eq_true.mp hall a (List.mem_range.mpr ha_lt)
    unfold checkNoCliqueAt at hchk
    refine checkNoCliqueStep_sound n d rows hn (k - 1) a (rows.getD a 0) rest
      (by omega) (by omega) hpw.2 ?_ ?_ hchk
    · intro w hw
      have haw : a < w := hpw.1 w hw
      exact ⟨haw, hbounds w (by simp [hw]), hadj a (by simp) w (by simp [hw]) haw⟩
    · intro x hx y hy hxy
      exact hadj x (by simp [hx]) y (by simp [hy]) hxy

private theorem noCliqueListMask_of_check (n k d : Nat) (rows : List Nat) (initMask : Nat)
    (hk : 2 ≤ k) (hn : n ≤ 2 ^ d)
    (hall : (List.range n).all (checkNoCliqueAtMask k d rows initMask) = true) :
    ¬ ∃ S : List Nat, S.length = k ∧ S.Pairwise (· < ·) ∧
        (∀ u ∈ S, u < n ∧ initMask.testBit u = true) ∧
        (∀ u ∈ S, ∀ v ∈ S, u < v → maskAdj rows u v = true) := by
  rintro ⟨S, hlen, hpw, hbounds, hadj⟩
  cases S with
  | nil => simp at hlen; omega
  | cons a rest =>
    simp only [List.length_cons] at hlen
    rw [List.pairwise_cons] at hpw
    have ha := hbounds a (by simp)
    have hchk := List.all_eq_true.mp hall a (List.mem_range.mpr ha.1)
    unfold checkNoCliqueAtMask at hchk
    simp only [ha.2, ↓reduceIte] at hchk
    refine checkNoCliqueStep_sound n d rows hn (k - 1) a (initMask &&& rows.getD a 0) rest
      (by omega) (by omega) hpw.2 ?_ ?_ hchk
    · intro w hw
      have haw : a < w := hpw.1 w hw
      have hwb := hbounds w (by simp [hw])
      refine ⟨haw, hwb.1, ?_⟩
      have hadj_aw : (rows.getD a 0).testBit w = true := hadj a (by simp) w (by simp [hw]) haw
      rw [Nat.testBit_and, hwb.2, hadj_aw]; rfl
    · intro x hx y hy hxy
      exact hadj x (by simp [hx]) y (by simp [hy]) hxy

private theorem list_filter_split_len {α : Type} (p : α → Bool) :
    ∀ L : List α, (L.filter p).length + (L.filter (fun x => !p x)).length = L.length
  | [] => rfl
  | x :: xs => by
    have ih := list_filter_split_len p xs
    cases hpx : p x <;> simp [List.filter, hpx] <;> omega

private theorem list_pairwise_filter {α : Type} {R : α → α → Prop} (p : α → Bool) :
    ∀ {L : List α}, L.Pairwise R → (L.filter p).Pairwise R
  | [], _ => List.Pairwise.nil
  | x :: xs, hpw => by
    rw [List.pairwise_cons] at hpw
    have ih := list_pairwise_filter p hpw.2
    cases hpx : p x
    · simp [List.filter, hpx]; exact ih
    · simp only [List.filter, hpx]
      rw [List.pairwise_cons]
      refine ⟨fun y hy => hpw.1 y (List.mem_filter.mp hy).1, ih⟩

private theorem list_pairwise_take {α : Type} {R : α → α → Prop} :
    ∀ {n : Nat} {L : List α}, L.Pairwise R → (L.take n).Pairwise R
  | 0, _, _ => List.Pairwise.nil
  | _ + 1, [], _ => List.Pairwise.nil
  | n + 1, x :: xs, hpw => by
    rw [List.pairwise_cons] at hpw
    simp only [List.take_succ_cons]
    rw [List.pairwise_cons]
    exact ⟨fun y hy => hpw.1 y (List.mem_of_mem_take hy), list_pairwise_take hpw.2⟩

private theorem shift_mod_iter {P : Nat → Nat → Bool} (m : Nat)
    (hstep : ∀ u v, u < m → v < m → P u v = P ((u + 1) % m) ((v + 1) % m)) :
    ∀ k u v, u < m → v < m → P u v = P ((u + k) % m) ((v + k) % m)
  | 0, u, v, hu, hv => by simp [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]
  | k + 1, u, v, hu, hv => by
    have ih := shift_mod_iter m hstep k u v hu hv
    have h1 := hstep ((u + k) % m) ((v + k) % m) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    have e1 : ((u + k) % m + 1) % m = (u + (k + 1)) % m := by
      rw [Nat.add_mod ((u + k) % m) 1 m, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have e2 : ((v + k) % m + 1) % m = (v + (k + 1)) % m := by
      rw [Nat.add_mod ((v + k) % m) 1 m, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [ih, h1, e1, e2]

def r39Rows : List Nat := [86185150594, 34931347717, 138582172170, 2286437396, 4572874792, 284023656528, 155730452640, 277101166913, 73165996674, 43252778244, 17786079752, 35572159505, 71144319010, 279727591492, 9699369096, 19398738192, 4437738017, 8875476034, 17750952068, 35501904137, 71003808274, 38928401444, 284015233096, 18274652304, 2189566241, 73098609218, 8758264964, 17516529928, 275551228433, 138785596450, 277571192900, 39746310280, 10773143824, 21546287648, 283610743873, 414466968066, 412351467777, 103616086084, 121605464224]
def nr39Rows : List Nat := [463570663292, 514824466168, 411173641713, 547469376483, 545182939079, 265732157327, 394025361183, 272654646846, 476589816957, 506503035131, 531969733111, 514183652334, 478611490781, 270028214203, 540056428407, 530357042927, 545318010334, 540880206781, 532004599675, 514253385462, 478750957037, 510825315291, 265736386487, 531472772975, 547549470430, 476623650237, 540930440059, 532105066231, 273936149998, 410433346525, 271110879163, 507862019959, 534687702767, 519619591647, 248965200830, 100929107453, 68684869374, 308700774331, 153272442719]
def r39Adj : Nat → Nat → Bool := maskAdj r39Rows

def r33Rows : List Nat := [3796904220, 7593808440, 6597682289, 4605429987, 620925383, 1241850766, 2483701532, 4967403064, 1344871537, 2689743074, 5379486148, 2169037705, 4338075410, 86216229, 172432458, 344864916, 689729832, 1379459664, 2758919328, 5517838656, 2445742721, 4891485442, 1193036293, 2386072586, 4772145172, 954355753, 1908711506, 3817423012, 7634846024, 6679757457, 4769580323, 949226055, 1898452110]
def nr33Rows : List Nat := [4793030370, 996126149, 1992252298, 3984504596, 7969009192, 7348083793, 6106232995, 3622531399, 7245062798, 5900191005, 3210447419, 6420894838, 4251855085, 8503710170, 8417485749, 8245036907, 7900139223, 7210343855, 5830753119, 3071571647, 6143143294, 3696351997, 7392703994, 6195473397, 3801012203, 7602024406, 6614114221, 4638293851, 686653111, 1373306222, 2746612444, 5493224888, 2396515185]
def r33Adj : Nat → Nat → Bool := maskAdj r33Rows

private theorem t33_k4 : (List.range 33).all (checkNoCliqueAt 4 6 r33Rows) = true := by decide
private theorem t33_i6_0 : ((List.range 16).map (· + 0)).all (checkNoCliqueAt 6 6 nr33Rows) = true := by decide
private theorem t33_i6_1 : ((List.range 17).map (· + 16)).all (checkNoCliqueAt 6 6 nr33Rows) = true := by decide

private theorem t33_i6_all : (List.range 33).all (checkNoCliqueAt 6 6 nr33Rows) = true := by
  rw [List.all_eq_true]; intro a ha; rw [List.mem_range] at ha
  by_cases h16 : a < 16
  · exact List.all_eq_true.mp t33_i6_0 a (List.mem_map.mpr ⟨a, List.mem_range.mpr h16, by omega⟩)
  · exact List.all_eq_true.mp t33_i6_1 a (List.mem_map.mpr ⟨a - 16, List.mem_range.mpr (by omega), by omega⟩)

theorem ramsey_4_6_gt_33 :
    IsSymSimpleGraph 33 r33Adj ∧ ¬ HasClique4 33 r33Adj ∧ ¬ HasIndep6 33 r33Adj := by
  have hSym := symSimple_of_pow2 33 6 r33Rows (by decide) (by decide) (by decide)
  have hComp := comp_of_pow2 33 6 r33Rows nr33Rows (by decide) (by decide)
  have hNoK4 := noCliqueList_of_check 33 4 6 r33Rows (by decide) (by decide) t33_k4
  have hNoNK6 := noCliqueList_of_check 33 6 6 nr33Rows (by decide) (by decide) t33_i6_all
  refine ⟨hSym, ?_, ?_⟩
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hd, eab, eac, ead, ebc, ebd, ecd⟩
    refine hNoK4 ⟨[a, b, c, d], rfl, ?_, ?_, ?_⟩
    · simp [hab, hbc, hcd, Nat.lt_trans hab hbc, Nat.lt_trans hbc hcd, Nat.lt_trans hab (Nat.lt_trans hbc hcd)]
    · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> omega
    · intro u hu v hv huv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
        first | omega | exact eab | exact eac | exact ead | exact ebc | exact ebd | exact ecd
  · rintro ⟨a, b, c, d, e, f, hab, hbc, hcd, hde, hef, hf,
            eab, eac, ead, eae, eaf, ebc, ebd, ebe, ebf, ecd, ece, ecf, ede, edf, eef⟩
    refine hNoNK6 ⟨[a, b, c, d, e, f], rfl, ?_, ?_, ?_⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
        and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, fun _ h => False.elim h⟩ <;> intro x hx <;> rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
    · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · intro u hu v hv huv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | omega
        | exact hComp _ _ (by omega) (by omega) huv eab
        | exact hComp _ _ (by omega) (by omega) huv eac
        | exact hComp _ _ (by omega) (by omega) huv ead
        | exact hComp _ _ (by omega) (by omega) huv eae
        | exact hComp _ _ (by omega) (by omega) huv eaf
        | exact hComp _ _ (by omega) (by omega) huv ebc
        | exact hComp _ _ (by omega) (by omega) huv ebd
        | exact hComp _ _ (by omega) (by omega) huv ebe
        | exact hComp _ _ (by omega) (by omega) huv ebf
        | exact hComp _ _ (by omega) (by omega) huv ecd
        | exact hComp _ _ (by omega) (by omega) huv ece
        | exact hComp _ _ (by omega) (by omega) huv ecf
        | exact hComp _ _ (by omega) (by omega) huv ede
        | exact hComp _ _ (by omega) (by omega) huv edf
        | exact hComp _ _ (by omega) (by omega) huv eef

private theorem t39_k3_chk : (List.range 39).all (checkNoCliqueAt 3 6 r39Rows) = true := by decide
private theorem t39_g35_0 : checkNoCliqueAtMask 9 6 nr39Rows ((1 <<< 35) - 1) 0 = true := by decide
private theorem t39_pair3536 : (List.range 35).all (checkNoCliqueAtMask 8 6 nr39Rows (100929107453 &&& 68684869374 &&& ((1 <<< 35) - 1))) = true := by decide
private theorem t39_pair3738 : (List.range 35).all (checkNoCliqueAtMask 8 6 nr39Rows (308700774331 &&& 153272442719 &&& ((1 <<< 35) - 1))) = true := by decide

private theorem nr39_z35_step_chk :
    forallPow2 (fun u => if u < 35 then
      forallPow2 (fun v => if v < 35 then maskAdj nr39Rows u v == maskAdj nr39Rows ((u + 1) % 35) ((v + 1) % 35) else true) 6 0
    else true) 6 0 = true := by decide

private theorem nr39_z35_step :
    ∀ u v, u < 35 → v < 35 → maskAdj nr39Rows u v = maskAdj nr39Rows ((u + 1) % 35) ((v + 1) % 35) := by
  intro u v hu hv
  have hr := forallPow2_sound _ 6 0 nr39_z35_step_chk u (Nat.zero_le u) (by omega)
  simp only [hu, ↓reduceIte] at hr
  have hc := forallPow2_sound _ 6 0 hr v (Nat.zero_le v) (by omega)
  simp only [hv, ↓reduceIte, beq_iff_eq] at hc
  exact hc

private theorem nr39_sym_chk :
    forallPow2 (fun u => if u < 39 then
      forallPow2 (fun v => if v < 39 then maskAdj nr39Rows u v == maskAdj nr39Rows v u else true) 6 0
    else true) 6 0 = true := by decide

private theorem nr39_sym : ∀ u v, u < 39 → v < 39 → maskAdj nr39Rows u v = maskAdj nr39Rows v u := by
  intro u v hu hv
  have hr := forallPow2_sound _ 6 0 nr39_sym_chk u (Nat.zero_le u) (by omega)
  simp only [hu, ↓reduceIte] at hr
  have hc := forallPow2_sound _ 6 0 hr v (Nat.zero_le v) (by omega)
  simp only [hv, ↓reduceIte, beq_iff_eq] at hc
  exact hc

private theorem nr39_k22 :
    maskAdj nr39Rows 35 37 = false ∧ maskAdj nr39Rows 35 38 = false ∧
    maskAdj nr39Rows 36 37 = false ∧ maskAdj nr39Rows 36 38 = false := by decide

private theorem nr39_no_g35_i9 :
    ¬ ∃ S : List Nat, S.length = 9 ∧ S.Pairwise (· < ·) ∧
        (∀ u ∈ S, u < 35) ∧ (∀ u ∈ S, ∀ v ∈ S, u < v → maskAdj nr39Rows u v = true) := by
  rintro ⟨S, hlen, hpw, hbounds, hadj⟩
  cases S with
  | nil => simp at hlen
  | cons a rest =>
    simp only [List.length_cons] at hlen
    rw [List.pairwise_cons] at hpw
    have ha : a < 35 := hbounds a (by simp)
    have hmask0 : ((1 <<< 35) - 1).testBit 0 = true := by decide
    have hchk0 := t39_g35_0
    unfold checkNoCliqueAtMask at hchk0
    simp only [hmask0, ↓reduceIte] at hchk0
    refine checkNoCliqueStep_sound 35 6 nr39Rows (by decide) 8 0
      (((1 <<< 35) - 1) &&& nr39Rows.getD 0 0) (rest.map (· - a)) (by decide)
      (by simp; omega) ?_ ?_ ?_ hchk0
    · -- rest.map (· - a) is strictly increasing
      have hmap_pw : ∀ (L : List Nat), L.Pairwise (· < ·) → (∀ w ∈ L, a < w) → (L.map (· - a)).Pairwise (· < ·) := by
        intro L hL hgt
        induction L with
        | nil => exact List.Pairwise.nil
        | cons x xs ih =>
          rw [List.pairwise_cons] at hL; simp only [List.map_cons, List.pairwise_cons]
          refine ⟨fun y hy => ?_, ih hL.2 (fun z hz => hgt z (by simp [hz]))⟩
          rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
          have hax := hgt x (by simp)
          have hxz := hL.1 z hz
          omega
      exact hmap_pw rest hpw.2 hpw.1
    · intro w hw
      rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
      have hau : a < u := hpw.1 u hu
      have hu35 : u < 35 := hbounds u (by simp [hu])
      have hwa : 0 < u - a := by omega
      have hw35 : u - a < 35 := by omega
      have hmaskw : ((1 <<< 35) - 1).testBit (u - a) = true := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact testBit_pow2_sub_one 35 (u - a) hw35
      have hadj_au : maskAdj nr39Rows a u = true := hadj a (by simp) u (by simp [hu]) hau
      have hsh := shift_mod_iter 35 nr39_z35_step (35 - a) a u ha hu35
      have ea : (a + (35 - a)) % 35 = 0 := by
        have h35 : a + (35 - a) = 35 := by omega
        rw [h35]
      have eu : (u + (35 - a)) % 35 = u - a := by
        have : u + (35 - a) = (u - a) + 1 * 35 := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hw35]
      rw [ea, eu] at hsh
      have hadj0 : (nr39Rows.getD 0 0).testBit (u - a) = true := by
        change maskAdj nr39Rows 0 (u - a) = true
        rw [← hsh]; exact hadj_au
      rw [Nat.testBit_and, hmaskw, hadj0]
      exact ⟨hwa, hw35, rfl⟩
    · intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      rcases List.mem_map.mp hy with ⟨v, hv, rfl⟩
      have hau := hpw.1 u hu; have hav := hpw.1 v hv
      have hu35 := hbounds u (by simp [hu]); have hv35 := hbounds v (by simp [hv])
      have huv : u < v := by omega
      have hsh := shift_mod_iter 35 nr39_z35_step (35 - a) u v hu35 hv35
      have eu : (u + (35 - a)) % 35 = u - a := by
        have : u + (35 - a) = (u - a) + 1 * 35 := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have ev : (v + (35 - a)) % 35 = v - a := by
        have : v + (35 - a) = (v - a) + 1 * 35 := by omega
        rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [eu, ev] at hsh
      rw [← hsh]
      exact hadj u (by simp [hu]) v (by simp [hv]) huv

theorem ramsey_3_10_gt_39 :
    IsSymSimpleGraph 39 r39Adj ∧ ¬ HasClique3 39 r39Adj ∧ ¬ HasIndep10 39 r39Adj := by
  have hSym := symSimple_of_pow2 39 6 r39Rows (by decide) (by decide) (by decide)
  have hComp := comp_of_pow2 39 6 r39Rows nr39Rows (by decide) (by decide)
  have hNoK3 := noCliqueList_of_check 39 3 6 r39Rows (by decide) (by decide) t39_k3_chk
  have hNo3536 := noCliqueListMask_of_check 35 8 6 nr39Rows
    (100929107453 &&& 68684869374 &&& ((1 <<< 35) - 1)) (by decide) (by decide) t39_pair3536
  have hNo3738 := noCliqueListMask_of_check 35 8 6 nr39Rows
    (308700774331 &&& 153272442719 &&& ((1 <<< 35) - 1)) (by decide) (by decide) t39_pair3738
  refine ⟨hSym, ?_, ?_⟩
  · rintro ⟨a, b, c, hab, hbc, hc, eab, eac, ebc⟩
    refine hNoK3 ⟨[a, b, c], rfl, ?_, ?_, ?_⟩
    · simp [hab, hbc, Nat.lt_trans hab hbc]
    · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> omega
    · intro u hu v hv huv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | omega | exact eab | exact eac | exact ebc
  · rintro ⟨S, hlen, hpw, hbounds, hadj⟩
    have hCompS : ∀ u ∈ S, ∀ v ∈ S, u < v → maskAdj nr39Rows u v = true :=
      fun u hu v hv huv => hComp u v (hbounds u hu) (hbounds v hv) huv (hadj u hu v hv huv)
    let S1 := S.filter (fun u => decide (u < 35))
    let S2 := S.filter (fun u => !decide (u < 35))
    have hsplit : S1.length + S2.length = 10 := by
      simpa [S1, S2, hlen] using list_filter_split_len (fun u => decide (u < 35)) S
    by_cases hS1 : 9 ≤ S1.length
    · refine nr39_no_g35_i9 ⟨S1.take 9, ?_, list_pairwise_take (list_pairwise_filter _ hpw), ?_, ?_⟩
      · simp [List.length_take, hS1]
      · intro u hu
        have hm := (List.mem_filter.mp (List.mem_of_mem_take hu)).2
        exact of_decide_eq_true hm
      · intro u hu v hv huv
        exact hCompS u (List.mem_filter.mp (List.mem_of_mem_take hu)).1
          v (List.mem_filter.mp (List.mem_of_mem_take hv)).1 huv
    · have hS2 : 2 ≤ S2.length := by omega
      have hS2_pw : S2.Pairwise (· < ·) := list_pairwise_filter _ hpw
      have hS2_mem : ∀ x ∈ S2, x ∈ S ∧ 35 ≤ x ∧ x < 39 := by
        intro x hx
        have hfx := List.mem_filter.mp hx
        have hxlt := hbounds x hfx.1
        have hxge : 35 ≤ x := by
          have := hfx.2; simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at this; exact this
        exact ⟨hfx.1, hxge, hxlt⟩
      have hNoCross : ∀ x ∈ S2, ∀ y ∈ S2, (x = 35 ∨ x = 36) → (y = 37 ∨ y = 38) → False := by
        intro x hx y hy hxl hyr
        have hxy : x < y := by rcases hxl with rfl | rfl <;> rcases hyr with rfl | rfl <;> omega
        have hxS := (hS2_mem x hx).1; have hyS := (hS2_mem y hy).1
        have he := hCompS x hxS y hyS hxy
        rcases hxl with rfl | rfl <;> rcases hyr with rfl | rfl
        · rw [nr39_k22.1] at he; contradiction
        · rw [nr39_k22.2.1] at he; contradiction
        · rw [nr39_k22.2.2.1] at he; contradiction
        · rw [nr39_k22.2.2.2] at he; contradiction
      -- Wait: if 35 ∈ S2 or 36 ∈ S2, then 37 ∉ S2 and 38 ∉ S2!
      by_cases h35_or_36 : (∃ x ∈ S2, x = 35 ∨ x = 36)
      · obtain ⟨x0, hx0, hx0val⟩ := h35_or_36
        have hS2_sub : ∀ y ∈ S2, y = 35 ∨ y = 36 := by
          intro y hy
          have hbd := hS2_mem y hy
          by_cases hhi : y = 37 ∨ y = 38
          · exact absurd hhi (fun h => hNoCross x0 hx0 y hy hx0val h)
          · omega
        -- S2 is strictly increasing subset of {35, 36} of length >= 2 -> length = 2 and 35 ∈ S2 and 36 ∈ S2!
        rcases hS2eq : S2 with _ | ⟨p, _ | ⟨q, r⟩⟩
        · simp [hS2eq] at hS2
        · simp [hS2eq] at hS2
        · have hp : p = 35 ∨ p = 36 := hS2_sub p (by simp [hS2eq])
          have hq : q = 35 ∨ q = 36 := hS2_sub q (by simp [hS2eq])
          rw [hS2eq, List.pairwise_cons] at hS2_pw
          have hpq : p < q := hS2_pw.1 q (by simp)
          have hp35 : p = 35 := by omega
          have hq36 : q = 36 := by omega
          have hr_nil : r = [] := by
            cases r with
            | nil => rfl
            | cons z zs =>
              rw [List.pairwise_cons] at hS2_pw
              have hqz : q < z := hS2_pw.2.1 z (by simp)
              have hz := hS2_sub z (by simp [hS2eq])
              omega
          have hS2_len : S2.length = 2 := by rw [hS2eq, hr_nil]; rfl
          have hS1_len : S1.length = 8 := by omega
          have hpS : 35 ∈ S := hp35 ▸ (hS2_mem p (by simp [hS2eq])).1
          have hqS : 36 ∈ S := hq36 ▸ (hS2_mem q (by simp [hS2eq])).1
          refine hNo3536 ⟨S1, hS1_len, list_pairwise_filter _ hpw, ?_, ?_⟩
          · intro u hu
            have hfu := List.mem_filter.mp hu
            have hu35 : u < 35 := of_decide_eq_true hfu.2
            have h35u : maskAdj nr39Rows 35 u = true := by
              rw [nr39_sym 35 u (by omega) (by omega)]
              exact hCompS u hfu.1 35 hpS (by omega)
            have h36u : maskAdj nr39Rows 36 u = true := by
              rw [nr39_sym 36 u (by omega) (by omega)]
              exact hCompS u hfu.1 36 hqS (by omega)
            have hr35 : nr39Rows.getD 35 0 = 100929107453 := by decide
            have hr36 : nr39Rows.getD 36 0 = 68684869374 := by decide
            have hbit35 : (100929107453 : Nat).testBit u = true := by rw [← hr35]; exact h35u
            have hbit36 : (68684869374 : Nat).testBit u = true := by rw [← hr36]; exact h36u
            have hbitm : ((1 <<< 35) - 1).testBit u = true := by
              rw [Nat.shiftLeft_eq, Nat.one_mul]; exact testBit_pow2_sub_one 35 u hu35
            refine ⟨hu35, ?_⟩
            rw [Nat.testBit_and, Nat.testBit_and, hbit35, hbit36, hbitm]; rfl
          · intro u hu v hv huv
            exact hCompS u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1 huv
      · have hS2_sub : ∀ y ∈ S2, y = 37 ∨ y = 38 := by
          intro y hy
          have hbd := hS2_mem y hy
          by_cases hlo : y = 35 ∨ y = 36
          · exact absurd ⟨y, hy, hlo⟩ h35_or_36
          · omega
        rcases hS2eq : S2 with _ | ⟨p, _ | ⟨q, r⟩⟩
        · simp [hS2eq] at hS2
        · simp [hS2eq] at hS2
        · have hp : p = 37 ∨ p = 38 := hS2_sub p (by simp [hS2eq])
          have hq : q = 37 ∨ q = 38 := hS2_sub q (by simp [hS2eq])
          rw [hS2eq, List.pairwise_cons] at hS2_pw
          have hpq : p < q := hS2_pw.1 q (by simp)
          have hp37 : p = 37 := by omega
          have hq38 : q = 38 := by omega
          have hr_nil : r = [] := by
            cases r with
            | nil => rfl
            | cons z zs =>
              rw [List.pairwise_cons] at hS2_pw
              have hqz : q < z := hS2_pw.2.1 z (by simp)
              have hz := hS2_sub z (by simp [hS2eq])
              omega
          have hS2_len : S2.length = 2 := by rw [hS2eq, hr_nil]; rfl
          have hS1_len : S1.length = 8 := by omega
          have hpS : 37 ∈ S := hp37 ▸ (hS2_mem p (by simp [hS2eq])).1
          have hqS : 38 ∈ S := hq38 ▸ (hS2_mem q (by simp [hS2eq])).1
          refine hNo3738 ⟨S1, hS1_len, list_pairwise_filter _ hpw, ?_, ?_⟩
          · intro u hu
            have hfu := List.mem_filter.mp hu
            have hu35 : u < 35 := of_decide_eq_true hfu.2
            have h37u : maskAdj nr39Rows 37 u = true := by
              rw [nr39_sym 37 u (by omega) (by omega)]
              exact hCompS u hfu.1 37 hpS (by omega)
            have h38u : maskAdj nr39Rows 38 u = true := by
              rw [nr39_sym 38 u (by omega) (by omega)]
              exact hCompS u hfu.1 38 hqS (by omega)
            have hr37 : nr39Rows.getD 37 0 = 308700774331 := by decide
            have hr38 : nr39Rows.getD 38 0 = 153272442719 := by decide
            have hbit37 : (308700774331 : Nat).testBit u = true := by rw [← hr37]; exact h37u
            have hbit38 : (153272442719 : Nat).testBit u = true := by rw [← hr38]; exact h38u
            have hbitm : ((1 <<< 35) - 1).testBit u = true := by
              rw [Nat.shiftLeft_eq, Nat.one_mul]; exact testBit_pow2_sub_one 35 u hu35
            refine ⟨hu35, ?_⟩
            rw [Nat.testBit_and, Nat.testBit_and, hbit37, hbit38, hbitm]; rfl
          · intro u hu v hv huv
            exact hCompS u (List.mem_filter.mp hu).1 v (List.mem_filter.mp hv).1 huv

end Math.Wave4RamseyCert
