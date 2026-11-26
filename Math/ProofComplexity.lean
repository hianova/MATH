/-
  Math.ProofComplexity — Layer 3c Meta-Complexity Barriers, F2 Collapse & Proof/Monotone Lower Bounds
  ==================================================================================================
  Pure Lean 4 formalization (`Init` only, zero `import Mathlib`, zero `sorryAx`).
  Bridges `Math.Complexity` (algebraic spectral/tensor bounds over characteristic 0) into the
  Boolean & proof-complexity boundary:
    1. Classical Meta-Barriers: finite Shannon counting, Razborov-Rudich Natural Proofs barrier
       (and PRF contrapositive), Baker-Gill-Solovay relativization barrier.
    2. Algebraic-to-Boolean Collapse (`VP != VNP` -> `F2`): characteristic-2 `perm = det`,
       Boolean idempotence `x^k = x` degree collapse, and Strassen additive valuation collapse.
    3. Classical Lower-Bound Weapons: Resolution soundness, general finite Pigeonhole Principle
       (`PHP_n^(n+1)`), monotone circuit separation (`NOT`, `XOR`, `EXACTLY_1_OF_3`), and the
       full general-uniformity Erdos-Rado Sunflower Lemma.

  Strict honesty note: None of these theorems claims `P != NP`.
-/
import Math.Complexity

namespace Math.ProofComplexity

/-! ## Section 1: Meta-Complexity Barriers (Shannon, Razborov-Rudich, Baker-Gill-Solovay) -/

/-- Punch out element `k` from `Fin (b + 1)` when `y ≠ k`, mapping into `Fin b`. -/
def punchOut {b : Nat} (k y : Fin (b + 1)) (hy : y ≠ k) : Fin b :=
  if h : y.val < k.val then
    ⟨y.val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ k.isLt)⟩
  else
    have hgt : k.val < y.val := by
      cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h) with
      | inl hlt => exact hlt
      | inr heq => exact False.elim (hy (Fin.ext heq.symm))
    have hpos : 0 < y.val := Nat.lt_of_le_of_lt (Nat.zero_le k.val) hgt
    ⟨y.val - 1, Nat.sub_lt_right_of_lt_add hpos y.isLt⟩

theorem punchOut_inj {b : Nat} (k y₁ y₂ : Fin (b + 1)) (h₁ : y₁ ≠ k) (h₂ : y₂ ≠ k)
    (heq : punchOut k y₁ h₁ = punchOut k y₂ h₂) : y₁ = y₂ := by
  unfold punchOut at heq
  by_cases c₁ : y₁.val < k.val <;> by_cases c₂ : y₂.val < k.val
  · simp [c₁, c₂] at heq
    exact Fin.ext heq
  · simp [c₁, c₂] at heq
    have hk : k.val < y₂.val := by
      cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt c₂) with
      | inl hlt => exact hlt
      | inr hkeq => exact False.elim (h₂ (Fin.ext hkeq.symm))
    have hsub : k.val ≤ y₂.val - 1 := Nat.le_sub_of_add_le hk
    omega
  · simp [c₁, c₂] at heq
    have hk : k.val < y₁.val := by
      cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt c₁) with
      | inl hlt => exact hlt
      | inr hkeq => exact False.elim (h₁ (Fin.ext hkeq.symm))
    have hsub : k.val ≤ y₁.val - 1 := Nat.le_sub_of_add_le hk
    omega
  · simp [c₁, c₂] at heq
    have hk₁ : k.val < y₁.val := by
      cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt c₁) with
      | inl hlt => exact hlt
      | inr hkeq => exact False.elim (h₁ (Fin.ext hkeq.symm))
    have hk₂ : k.val < y₂.val := by
      cases Nat.lt_or_eq_of_le (Nat.le_of_not_lt c₂) with
      | inl hlt => exact hlt
      | inr hkeq => exact False.elim (h₂ (Fin.ext hkeq.symm))
    have hpos₁ : 0 < y₁.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hk₁
    have hpos₂ : 0 < y₂.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hk₂
    apply Fin.ext
    omega

/-- Any injection `Fin A → Fin B` implies `A ≤ B`. -/
theorem fin_inj_le : ∀ {A B : Nat} (f : Fin A → Fin B),
    (∀ i j : Fin A, f i = f j → i = j) → A ≤ B
  | 0, B, _, _ => Nat.zero_le B
  | a + 1, 0, f, _ => Fin.elim0 (f ⟨0, Nat.zero_lt_succ a⟩)
  | a + 1, b + 1, f, hinj => by
    let last : Fin (a + 1) := ⟨a, Nat.lt_succ_self a⟩
    let k : Fin (b + 1) := f last
    have hne : ∀ i : Fin a, f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ k := by
      intro i heq
      have hidx := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ last heq
      have hval : i.val = a := congrArg Fin.val hidx
      exact Nat.ne_of_lt i.isLt hval
    let g : Fin a → Fin b := fun i => punchOut k (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (hne i)
    have hginj : ∀ i j : Fin a, g i = g j → i = j := by
      intro i j heq
      have hfeq := punchOut_inj k _ _ (hne i) (hne j) heq
      have hideq := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ hfeq
      exact Fin.ext (congrArg (Fin.val (n := a + 1)) hideq)
    exact Nat.succ_le_succ (fin_inj_le g hginj)

/-- Constructive search for a preimage of `y` under `f : Fin A → Fin B` below index `k`. -/
def findPreimage {A B : Nat} (f : Fin A → Fin B) (y : Fin B) : (k : Nat) → k ≤ A → Option (Fin A)
  | 0, _ => none
  | k + 1, hk =>
    let x : Fin A := ⟨k, hk⟩
    if f x = y then some x else findPreimage f y k (Nat.le_of_lt hk)

theorem findPreimage_some {A B : Nat} (f : Fin A → Fin B) (y : Fin B) :
    ∀ (k : Nat) (hk : k ≤ A) (x : Fin A),
      findPreimage f y k hk = some x → f x = y
  | 0, _, _, h => by simp [findPreimage] at h
  | k + 1, hk, x, h => by
    dsimp [findPreimage] at h
    split at h
    · rename_i hfy
      cases h
      exact hfy
    · exact findPreimage_some f y k (Nat.le_of_lt hk) x h

theorem findPreimage_none {A B : Nat} (f : Fin A → Fin B) (y : Fin B) :
    ∀ (k : Nat) (hk : k ≤ A),
      findPreimage f y k hk = none → ∀ x : Fin A, x.val < k → f x ≠ y
  | 0, _, _, x, hx => False.elim (Nat.not_lt_zero x.val hx)
  | k + 1, hk, h, x, hx => by
    dsimp [findPreimage] at h
    split at h
    · simp at h
    · rename_i hne
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with
      | inl hlt => exact findPreimage_none f y k (Nat.le_of_lt hk) h x hlt
      | inr heq =>
        have hxeq : x = ⟨k, hk⟩ := Fin.ext heq
        rw [hxeq]
        exact hne

/-- Finite Pigeonhole Principle (non-surjectivity): if `A < B`, no map `Fin A → Fin B` is surjective. -/
theorem fin_not_surjective_of_lt {A B : Nat} (hAB : A < B) (f : Fin A → Fin B) :
    ∃ y : Fin B, ∀ x : Fin A, f x ≠ y := by
  by_cases hsurj : ∀ y : Fin B, ∃ x : Fin A, f x = y
  · have hsome : ∀ y : Fin B, { x : Fin A // f x = y } := by
      intro y
      match h : findPreimage f y A (Nat.le_refl A) with
      | some x => exact ⟨x, findPreimage_some f y A (Nat.le_refl A) x h⟩
      | none =>
        exfalso
        rcases hsurj y with ⟨x, hx⟩
        exact findPreimage_none f y A (Nat.le_refl A) h x x.isLt hx
    let g : Fin B → Fin A := fun y => (hsome y).1
    have hginj : ∀ y₁ y₂ : Fin B, g y₁ = g y₂ → y₁ = y₂ := by
      intro y₁ y₂ heq
      have h₁ : f (g y₁) = y₁ := (hsome y₁).2
      have h₂ : f (g y₂) = y₂ := (hsome y₂).2
      rw [← h₁, ← h₂, heq]
    have hle : B ≤ A := fin_inj_le g hginj
    exact False.elim (Nat.not_le_of_gt hAB hle)
  · have : ∃ y : Fin B, ¬ ∃ x : Fin A, f x = y := by
      cases Classical.em (∃ y : Fin B, ¬ ∃ x : Fin A, f x = y) with
      | inl hex => exact hex
      | inr hno =>
        exfalso
        apply hsurj
        intro y
        cases Classical.em (∃ x : Fin A, f x = y) with
        | inl hx => exact hx
        | inr hnx => exact False.elim (hno ⟨y, hnx⟩)
    rcases this with ⟨y, hy⟩
    refine ⟨y, ?_⟩
    intro x hx
    exact hy ⟨x, hx⟩

/-- Binary list value in little-endian bit order. -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

theorem bitsToNat_lt : ∀ bs : List Bool, bitsToNat bs < 2 ^ bs.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
    have ih := bitsToNat_lt bs
    simp only [bitsToNat, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- Bijective encoding of finite binary strings into `Nat`. -/
def encodeDesc (bs : List Bool) : Nat :=
  bitsToNat bs + 2 ^ bs.length - 1

theorem encodeDesc_lt {L : Nat} (bs : List Bool) (hlen : bs.length < L) :
    encodeDesc bs < 2 ^ L - 1 := by
  have hlt := bitsToNat_lt bs
  have hpow_pos : 0 < 2 ^ bs.length := Nat.pow_pos (by decide : 0 < 2)
  have hpow_le : 2 ^ (bs.length + 1) ≤ 2 ^ L :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hlen
  have hpowL_pos : 0 < 2 ^ L := Nat.pow_pos (by decide : 0 < 2)
  unfold encodeDesc
  rw [Nat.pow_succ] at hpow_le
  omega

/-- Inverse of `fun bs => bitsToNat bs + 2 ^ bs.length` using explicit fuel. -/
def decodeSentinelFuel : Nat → Nat → List Bool
  | 0, _ => []
  | _ + 1, 0 => []
  | _ + 1, 1 => []
  | fuel + 1, m + 2 =>
    ((m + 2) % 2 == 1) :: decodeSentinelFuel fuel ((m + 2) / 2)

theorem decodeSentinelFuel_encode :
    ∀ (bs : List Bool) (fuel : Nat), bitsToNat bs + 2 ^ bs.length ≤ fuel →
      decodeSentinelFuel fuel (bitsToNat bs + 2 ^ bs.length) = bs
  | [], fuel, hfuel => by
    have h1 : 1 ≤ fuel := by simp [bitsToNat] at hfuel; exact hfuel
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h1)
    simp [bitsToNat, decodeSentinelFuel]
  | b :: bs, fuel, hfuel => by
    have hpow_pos : 0 < 2 ^ bs.length := Nat.pow_pos (by decide : 0 < 2)
    let v := bitsToNat bs + 2 ^ bs.length
    have hv : 1 ≤ v := by omega
    have hval : bitsToNat (b :: bs) + 2 ^ (b :: bs).length = (if b then 1 else 0) + 2 * v := by
      simp only [bitsToNat, List.length_cons, Nat.pow_succ]
      omega
    rw [hval] at hfuel ⊢
    have hv2 : 2 ≤ (if b then 1 else 0) + 2 * v := by cases b <;> simp <;> omega
    have hfuel2 : 2 ≤ fuel := Nat.le_trans hv2 hfuel
    obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hfuel2))
    obtain ⟨m, hm⟩ : ∃ m, (if b then 1 else 0) + 2 * v = m + 2 :=
      ⟨((if b then 1 else 0) + 2 * v) - 2, by omega⟩
    rw [hm]
    simp only [decodeSentinelFuel]
    have hmod : ((m + 2) % 2 == 1) = b := by
      rw [← hm]
      cases b <;> simp <;> omega
    have hdiv : (m + 2) / 2 = v := by
      rw [← hm]
      cases b <;> simp <;> omega
    have hvf : v ≤ f := by
      have : m + 2 ≤ f + 1 := by rw [← hm]; exact hfuel
      omega
    rw [hmod, hdiv]
    exact congrArg (b :: ·) (decodeSentinelFuel_encode bs f hvf)

/-- Decode an index back into a binary string (inverse of `encodeDesc`). -/
def decodeDesc (idx : Nat) : List Bool :=
  decodeSentinelFuel (idx + 1) (idx + 1)

theorem decodeDesc_encodeDesc (bs : List Bool) :
    decodeDesc (encodeDesc bs) = bs := by
  have hpow_pos : 0 < 2 ^ bs.length := Nat.pow_pos (by decide : 0 < 2)
  have hadd : encodeDesc bs + 1 = bitsToNat bs + 2 ^ bs.length := by
    unfold encodeDesc
    omega
  unfold decodeDesc
  rw [hadd]
  exact decodeSentinelFuel_encode bs (bitsToNat bs + 2 ^ bs.length) (Nat.le_refl _)

/-- Truth table encoding `(Fin M → Bool) → Nat`. -/
def funToNat : {M : Nat} → (Fin M → Bool) → Nat
  | 0, _ => 0
  | m + 1, f =>
    (if f ⟨m, Nat.lt_succ_self m⟩ then 1 else 0) * 2 ^ m +
      funToNat (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem funToNat_lt : ∀ {M : Nat} (f : Fin M → Bool), funToNat f < 2 ^ M
  | 0, _ => by simp [funToNat]
  | m + 1, f => by
    have ih := funToNat_lt (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    simp only [funToNat, Nat.pow_succ]
    cases f ⟨m, Nat.lt_succ_self m⟩ <;> simp <;> omega

/-- Truth table decoding `Nat → (Fin M → Bool)`. -/
def natToFun : (M : Nat) → Nat → (Fin M → Bool)
  | 0, _, i => Fin.elim0 i
  | m + 1, v, i =>
    if h : i.val = m then
      (v / 2 ^ m) % 2 == 1
    else
      have hlt : i.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) h
      natToFun m (v % 2 ^ m) ⟨i.val, hlt⟩

theorem funToNat_natToFun : ∀ (M v : Nat), v < 2 ^ M → funToNat (natToFun M v) = v
  | 0, v, hv => by
    simp only [Nat.pow_zero] at hv
    have : v = 0 := by omega
    subst this
    rfl
  | m + 1, v, hv => by
    have hpow_pos : 0 < 2 ^ m := Nat.pow_pos (by decide : 0 < 2)
    have hv_bound : v < 2 ^ m * 2 := by
      rw [Nat.pow_succ] at hv
      exact hv
    have hq_lt : v / 2 ^ m < 2 := Nat.div_lt_of_lt_mul (by omega)
    have hr_lt : v % 2 ^ m < 2 ^ m := Nat.mod_lt v hpow_pos
    have ih := funToNat_natToFun m (v % 2 ^ m) hr_lt
    unfold funToNat
    have htop : natToFun (m + 1) v ⟨m, Nat.lt_succ_self m⟩ = ((v / 2 ^ m) % 2 == 1) := by
      simp [natToFun]
    have hrest :
        (fun i : Fin m => natToFun (m + 1) v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
        natToFun m (v % 2 ^ m) := by
      funext i
      have hne : i.val ≠ m := Nat.ne_of_lt i.isLt
      simp [natToFun, hne]
    rw [htop, hrest, ih]
    have hbit : (if ((v / 2 ^ m) % 2 == 1) then 1 else 0) = v / 2 ^ m := by
      cases hq : v / 2 ^ m with
      | zero => simp
      | succ k =>
        have hk : k = 0 := by omega
        subst hk
        simp
    rw [hbit, Nat.mul_comm (v / 2 ^ m) (2 ^ m), Nat.div_add_mod]

/-- Finite Shannon Counting Barrier: whenever `2^L - 1 < 2^(2^n)`, hard functions exist. -/
theorem shannon_counting_barrier (n L : Nat) (hbound : 2 ^ L - 1 < 2 ^ (2 ^ n))
    (interp : List Bool → (Fin (2 ^ n) → Bool)) :
    ∃ f : Fin (2 ^ n) → Bool, ∀ d : List Bool, d.length < L → interp d ≠ f := by
  let g : Fin (2 ^ L - 1) → Fin (2 ^ (2 ^ n)) := fun i =>
    let fn := interp (decodeDesc i.val)
    ⟨funToNat fn, funToNat_lt fn⟩
  obtain ⟨y, hy⟩ := fin_not_surjective_of_lt hbound g
  let f : Fin (2 ^ n) → Bool := natToFun (2 ^ n) y.val
  refine ⟨f, ?_⟩
  intro d hdlen heq
  let idx : Fin (2 ^ L - 1) := ⟨encodeDesc d, encodeDesc_lt d hdlen⟩
  apply hy idx
  apply Fin.ext
  change funToNat (interp (decodeDesc (encodeDesc d))) = y.val
  rw [decodeDesc_encodeDesc d, heq]
  exact funToNat_natToFun (2 ^ n) y.val y.isLt

/-- Count elements `x : Fin M` where predicate `p x = true`. -/
def countTrue : {M : Nat} → (Fin M → Bool) → Nat
  | 0, _ => 0
  | m + 1, p =>
    (if p ⟨m, Nat.lt_succ_self m⟩ then 1 else 0) +
      countTrue (fun i : Fin m => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem countTrue_all_false :
    ∀ {M : Nat} (p : Fin M → Bool), (∀ x : Fin M, p x = false) → countTrue p = 0
  | 0, _, _ => rfl
  | m + 1, p, hp => by
    have hlast : p ⟨m, Nat.lt_succ_self m⟩ = false := hp ⟨m, Nat.lt_succ_self m⟩
    have hrest : ∀ i : Fin m, p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = false :=
      fun i => hp ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    simp [countTrue, hlast, countTrue_all_false _ hrest]

/-- Absolute difference on `Nat`. -/
def absDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

/-- Exact integer cross-multiplied distinguishing advantage: `|Pr_U[D=1] - Pr_K[D(prf s)=1]| >= num / den`. -/
def DistAdvantageGe {U K : Nat} (D : Fin U → Bool) (prf : Fin K → Fin U) (num den : Nat) : Prop :=
  absDiff (countTrue D * K) (countTrue (fun s => D (prf s)) * U) * den ≥ num * (U * K)

/-- Abstract Razborov-Rudich Natural Proofs Barrier: constructive, useful, large `P` breaks PRFs in `C`. -/
theorem razborov_rudich_barrier {U K num den : Nat}
    (C : Fin U → Prop) (P : Fin U → Prop) (D : Fin U → Bool) (prf : Fin K → Fin U)
    (h_construct : ∀ f : Fin U, D f = true ↔ P f)
    (h_useful : ∀ f : Fin U, C f → ¬ P f)
    (h_large : countTrue D * den ≥ num * U)
    (h_prf_in_C : ∀ s : Fin K, C (prf s)) :
    countTrue (fun s => D (prf s)) = 0 ∧ DistAdvantageGe D prf num den := by
  have h_prf_false : ∀ s : Fin K, D (prf s) = false := by
    intro s
    cases hds : D (prf s) with
    | false => rfl
    | true =>
      exfalso
      have hp : P (prf s) := (h_construct (prf s)).mp hds
      exact h_useful (prf s) (h_prf_in_C s) hp
  have h_prf_zero : countTrue (fun s => D (prf s)) = 0 :=
    countTrue_all_false (fun s => D (prf s)) h_prf_false
  refine ⟨h_prf_zero, ?_⟩
  unfold DistAdvantageGe
  rw [h_prf_zero]
  simp only [Nat.zero_mul, absDiff, ge_iff_le, Nat.zero_le, ite_true, Nat.sub_zero]
  have hmul : countTrue D * den * K ≥ num * U * K := Nat.mul_le_mul_right K h_large
  rw [Nat.mul_right_comm (countTrue D) K den, ← Nat.mul_assoc num U K]
  exact hmul

/-- Contrapositive: secure PRFs inside `C` rule out natural proofs useful against `C`. -/
theorem secure_prf_rules_out_natural_proof {U K num den : Nat}
    (C : Fin U → Prop) (Eff : (Fin U → Bool) → Prop) (prf : Fin K → Fin U)
    (h_prf_in_C : ∀ s : Fin K, C (prf s))
    (h_secure_prf : ∀ D : Fin U → Bool, Eff D → ¬ DistAdvantageGe D prf num den) :
    ¬ ∃ (P : Fin U → Prop) (D : Fin U → Bool),
        Eff D ∧
        (∀ f : Fin U, D f = true ↔ P f) ∧
        (∀ f : Fin U, C f → ¬ P f) ∧
        (countTrue D * den ≥ num * U) := by
  rintro ⟨P, D, hEff, hCon, hUse, hLarge⟩
  have hDist := (razborov_rudich_barrier C P D prf hCon hUse hLarge h_prf_in_C).2
  exact h_secure_prf D hEff hDist

/-- Relativizing proof system with sound verdicts invariant across all oracles. -/
structure RelativizingSystem (Oracle : Type) where
  Proves : (Oracle → Prop) → Prop
  Refutes : (Oracle → Prop) → Prop
  sound_proves : ∀ S : Oracle → Prop, Proves S → ∀ O : Oracle, S O
  sound_refutes : ∀ S : Oracle → Prop, Refutes S → ∀ O : Oracle, ¬ S O

/-- Baker-Gill-Solovay Relativization Barrier: split oracles rule out relativizing proofs/refutations. -/
theorem baker_gill_solovay_barrier {Oracle : Type} (Sys : RelativizingSystem Oracle)
    (Stmt : Oracle → Prop) (A B : Oracle) (hA : Stmt A) (hB : ¬ Stmt B) :
    ¬ Sys.Proves Stmt ∧ ¬ Sys.Refutes Stmt := by
  constructor
  · intro hp
    exact hB (Sys.sound_proves Stmt hp B)
  · intro hr
    exact Sys.sound_refutes Stmt hr A hA

/-- Oracle-invariant predicates cannot decide an oracle-sensitive statement. -/
theorem oracle_invariant_cannot_decide {Oracle : Type}
    (T Stmt : Oracle → Prop) (A B : Oracle)
    (h_inv : ∀ O₁ O₂ : Oracle, T O₁ ↔ T O₂)
    (h_equiv : ∀ O : Oracle, T O ↔ Stmt O)
    (hA : Stmt A) (hB : ¬ Stmt B) : False := by
  have hTA : T A := (h_equiv A).mpr hA
  have hTB : T B := (h_inv A B).mp hTA
  exact hB ((h_equiv B).mp hTB)

/-- Non-vacuous concrete witness of oracle separation hypotheses. -/
theorem concrete_oracle_split_witness :
    ∃ (A B : Nat → Bool),
      (A 0 = true) ∧ ¬ (B 0 = true) :=
  ⟨fun _ => true, fun _ => false, rfl, Bool.false_ne_true⟩


/-! ## Section 2: Algebraic-to-Boolean Collapse (`VP != VNP` -> `F2`) -/

/-- Addition in `F2` is Boolean XOR. -/
def f2Add (a b : Bool) : Bool := xor a b

/-- Multiplication in `F2` is Boolean AND. -/
def f2Mul (a b : Bool) : Bool := and a b

/-- Additive inverse in `F2` equals identity because `a + a = 0`. -/
def f2Neg (a : Bool) : Bool := a

/-- Subtraction in `F2`. -/
def f2Sub (a b : Bool) : Bool := f2Add a (f2Neg b)

theorem f2Add_comm (a b : Bool) : f2Add a b = f2Add b a := by
  cases a <;> cases b <;> rfl

theorem f2Add_assoc (a b c : Bool) : f2Add (f2Add a b) c = f2Add a (f2Add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem f2Add_zero (a : Bool) : f2Add a false = a := by
  cases a <;> rfl

theorem f2Zero_add (a : Bool) : f2Add false a = a := by
  cases a <;> rfl

theorem f2Add_self_cancel (a : Bool) : f2Add a a = false := by
  cases a <;> rfl

theorem f2Neg_eq_self (a : Bool) : f2Neg a = a := rfl

theorem f2Sub_eq_add (a b : Bool) : f2Sub a b = f2Add a b := rfl

theorem f2Add_inv_unique (a b : Bool) (h : f2Add a b = false) : b = a := by
  cases a <;> cases b <;> simp_all [f2Add]

theorem f2Mul_comm (a b : Bool) : f2Mul a b = f2Mul b a := by
  cases a <;> cases b <;> rfl

theorem f2Mul_assoc (a b c : Bool) : f2Mul (f2Mul a b) c = f2Mul a (f2Mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem f2Mul_one (a : Bool) : f2Mul a true = a := by
  cases a <;> rfl

theorem f2Mul_distrib_left (a b c : Bool) :
    f2Mul a (f2Add b c) = f2Add (f2Mul a b) (f2Mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Sign application in `F2`: negation leaves values unchanged. -/
def applySignF2 (isNeg : Bool) (val : Bool) : Bool :=
  if isNeg then f2Neg val else val

theorem applySignF2_eq_val (isNeg val : Bool) : applySignF2 isNeg val = val := by
  cases isNeg <;> rfl

/-- Arbitrary signed sum over `F2` equals the unsigned sum. -/
def signedSumF2 : List (Bool × Bool) → Bool
  | [] => false
  | (isNeg, v) :: rest => f2Add (applySignF2 isNeg v) (signedSumF2 rest)

def unsignedSumF2 : List (Bool × Bool) → Bool
  | [] => false
  | (_, v) :: rest => f2Add v (unsignedSumF2 rest)

theorem signedSumF2_eq_unsignedSumF2 (terms : List (Bool × Bool)) :
    signedSumF2 terms = unsignedSumF2 terms := by
  induction terms with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk isNeg v =>
      simp only [signedSumF2, unsignedSumF2, applySignF2_eq_val, ih]

/-- 2x2 Permanent over `F2`. -/
def perm2F2 (m : Fin 2 → Fin 2 → Bool) : Bool :=
  f2Add (f2Mul (m 0 0) (m 1 1)) (f2Mul (m 0 1) (m 1 0))

/-- 2x2 Determinant over `F2`. -/
def det2F2 (m : Fin 2 → Fin 2 → Bool) : Bool :=
  f2Sub (f2Mul (m 0 0) (m 1 1)) (f2Mul (m 0 1) (m 1 0))

theorem perm2F2_eq_det2F2 (m : Fin 2 → Fin 2 → Bool) : perm2F2 m = det2F2 m :=
  rfl

/-- 3x3 Permanent over `F2`. -/
def perm3F2 (m : Fin 3 → Fin 3 → Bool) : Bool :=
  let t0 := f2Mul (m 0 0) (f2Mul (m 1 1) (m 2 2))
  let t1 := f2Mul (m 0 1) (f2Mul (m 1 2) (m 2 0))
  let t2 := f2Mul (m 0 2) (f2Mul (m 1 0) (m 2 1))
  let t3 := f2Mul (m 0 2) (f2Mul (m 1 1) (m 2 0))
  let t4 := f2Mul (m 0 0) (f2Mul (m 1 2) (m 2 1))
  let t5 := f2Mul (m 0 1) (f2Mul (m 1 0) (m 2 2))
  f2Add (f2Add (f2Add t0 t1) (f2Add t2 t3)) (f2Add t4 t5)

/-- 3x3 Determinant over `F2`. -/
def det3F2 (m : Fin 3 → Fin 3 → Bool) : Bool :=
  let t0 := f2Mul (m 0 0) (f2Mul (m 1 1) (m 2 2))
  let t1 := f2Mul (m 0 1) (f2Mul (m 1 2) (m 2 0))
  let t2 := f2Mul (m 0 2) (f2Mul (m 1 0) (m 2 1))
  let t3 := f2Mul (m 0 2) (f2Mul (m 1 1) (m 2 0))
  let t4 := f2Mul (m 0 0) (f2Mul (m 1 2) (m 2 1))
  let t5 := f2Mul (m 0 1) (f2Mul (m 1 0) (m 2 2))
  let pos := f2Add (f2Add t0 t1) t2
  let neg := f2Add (f2Add t3 t4) t5
  f2Sub pos neg

theorem perm3F2_eq_det3F2 (m : Fin 3 → Fin 3 → Bool) : perm3F2 m = det3F2 m := by
  simp only [perm3F2, det3F2, f2Sub_eq_add]
  repeat rw [f2Add_assoc]

/-- 2x2 Permanent and Determinant over `Int`. -/
def perm2Z (m : Fin 2 → Fin 2 → Int) : Int :=
  m 0 0 * m 1 1 + m 0 1 * m 1 0

def det2Z (m : Fin 2 → Fin 2 → Int) : Int :=
  m 0 0 * m 1 1 - m 0 1 * m 1 0

theorem perm2Z_sub_det2Z (m : Fin 2 → Fin 2 → Int) :
    perm2Z m - det2Z m = 2 * (m 0 1 * m 1 0) := by
  simp only [perm2Z, det2Z]
  omega

theorem perm2Z_mod2_eq_det2Z_mod2 (m : Fin 2 → Fin 2 → Int) :
    perm2Z m % 2 = det2Z m % 2 := by
  simp only [perm2Z, det2Z]
  omega

/-- 3x3 Permanent and Determinant over `Int`. -/
def perm3Z (m : Fin 3 → Fin 3 → Int) : Int :=
  m 0 0 * m 1 1 * m 2 2 + m 0 1 * m 1 2 * m 2 0 + m 0 2 * m 1 0 * m 2 1 +
  m 0 2 * m 1 1 * m 2 0 + m 0 0 * m 1 2 * m 2 1 + m 0 1 * m 1 0 * m 2 2

def det3Z (m : Fin 3 → Fin 3 → Int) : Int :=
  m 0 0 * m 1 1 * m 2 2 + m 0 1 * m 1 2 * m 2 0 + m 0 2 * m 1 0 * m 2 1 -
  m 0 2 * m 1 1 * m 2 0 - m 0 0 * m 1 2 * m 2 1 - m 0 1 * m 1 0 * m 2 2

theorem perm3Z_sub_det3Z (m : Fin 3 → Fin 3 → Int) :
    perm3Z m - det3Z m =
      2 * (m 0 2 * m 1 1 * m 2 0 + m 0 0 * m 1 2 * m 2 1 + m 0 1 * m 1 0 * m 2 2) := by
  simp only [perm3Z, det3Z]
  omega

theorem perm3Z_mod2_eq_det3Z_mod2 (m : Fin 3 → Fin 3 → Int) :
    perm3Z m % 2 = det3Z m % 2 := by
  simp only [perm3Z, det3Z]
  omega

theorem perm2Z_ne_det2Z_witness :
    ∃ m : Fin 2 → Fin 2 → Int,
      (∀ i j, m i j = 0 ∨ m i j = 1) ∧ perm2Z m ≠ det2Z m := by
  refine ⟨fun _ _ => 1, ?_, ?_⟩
  · intro _ _; exact Or.inr rfl
  · decide

theorem perm3Z_ne_det3Z_witness :
    ∃ m : Fin 3 → Fin 3 → Int,
      (∀ i j, m i j = 0 ∨ m i j = 1) ∧ perm3Z m ≠ det3Z m := by
  refine ⟨fun _ _ => 1, ?_, ?_⟩
  · intro _ _; exact Or.inr rfl
  · decide

/-- Bridge to `Math.Complexity`: `J_2` separates `perm2` from `det2` over `Z`, while `perm2F2 = det2F2` everywhere. -/
theorem perm2_z_vs_f2_bridge :
    (Math.Complexity.perm2 { a := 1, b := 1, c := 1, d := 1 } = 2 ∧
     Math.Algebra.det2 { a := 1, b := 1, c := 1, d := 1 } = 0) ∧
    (∀ m : Fin 2 → Fin 2 → Bool, perm2F2 m = det2F2 m) :=
  ⟨Math.Complexity.perm2_vs_det2_all_ones, perm2F2_eq_det2F2⟩

/-- Power operation in `F2`. -/
def f2Pow (x : Bool) : Nat → Bool
  | 0 => true
  | k + 1 => f2Mul x (f2Pow x k)

theorem bool_idemp (x : Bool) : f2Mul x x = x := by
  cases x <;> rfl

theorem bool_pow_eq_self (x : Bool) : ∀ k : Nat, k ≥ 1 → f2Pow x k = x := by
  intro k hk
  induction k with
  | zero => contradiction
  | succ n ih =>
    cases n with
    | zero =>
      simp [f2Pow, f2Mul_one]
    | succ m =>
      have hm : m + 1 ≥ 1 := Nat.succ_le_succ (Nat.zero_le m)
      have ih' := ih hm
      simp only [f2Pow] at ih' ⊢
      rw [ih', bool_idemp]

theorem nat_zero_one_idemp (x : Nat) (hx : x = 0 ∨ x = 1) : x * x = x := by
  cases hx with
  | inl h0 => subst h0; rfl
  | inr h1 => subst h1; rfl

theorem nat_zero_one_pow_eq (x : Nat) (hx : x = 0 ∨ x = 1) :
    ∀ k : Nat, k ≥ 1 → x ^ k = x := by
  intro k hk
  induction k with
  | zero => contradiction
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hm : m + 1 ≥ 1 := Nat.succ_le_succ (Nat.zero_le m)
      have ih' := ih hm
      rw [Nat.pow_succ, ih', nat_zero_one_idemp x hx]

theorem int_zero_one_idemp (x : Int) (hx : x = 0 ∨ x = 1) : x * x = x := by
  cases hx with
  | inl h0 => subst h0; rfl
  | inr h1 => subst h1; rfl

theorem int_zero_one_pow_eq (x : Int) (hx : x = 0 ∨ x = 1) :
    ∀ k : Nat, k ≥ 1 → x ^ k = x := by
  intro k hk
  induction k with
  | zero => contradiction
  | succ n ih =>
    cases n with
    | zero =>
      cases hx with
      | inl h0 => subst h0; rfl
      | inr h1 => subst h1; rfl
    | succ m =>
      have hm : m + 1 ≥ 1 := Nat.succ_le_succ (Nat.zero_le m)
      have ih' := ih hm
      rw [Int.pow_succ, ih', int_zero_one_idemp x hx]

/-- Univariate polynomial over `Int` encoded as coefficient list `[c0, c1, ..., cd]`. -/
def evalPolyZ : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalPolyZ cs x

def stripZeros : List Int → List Int
  | [] => []
  | c :: cs =>
    match stripZeros cs with
    | [] => if c == 0 then [] else [c]
    | rest => c :: rest

def polyDegree (p : List Int) : Nat :=
  (stripZeros p).length - 1

def monomialPoly (k : Nat) : List Int :=
  List.replicate k 0 ++ [1]

theorem evalPolyZ_monomial (k : Nat) (x : Int) :
    evalPolyZ (monomialPoly k) x = x ^ k := by
  induction k with
  | zero =>
    simp [monomialPoly, evalPolyZ]
  | succ n ih =>
    simp only [monomialPoly, List.replicate_succ, List.cons_append, evalPolyZ]
    have h1 : evalPolyZ (List.replicate n 0 ++ [1]) x = x ^ n := ih
    rw [h1, Int.zero_add, Int.pow_succ, Int.mul_comm]

theorem stripZeros_replicate_zero (k : Nat) :
    stripZeros (List.replicate k (0 : Int) ++ [(1 : Int)]) =
      List.replicate k (0 : Int) ++ [(1 : Int)] := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, stripZeros, ih]
    cases h : List.replicate n (0 : Int) ++ [(1 : Int)] with
    | nil => exact absurd h (by simp)
    | cons _ _ => rfl

theorem polyDegree_monomial (k : Nat) : polyDegree (monomialPoly k) = k := by
  simp [polyDegree, monomialPoly, stripZeros_replicate_zero]

/-- For every `k >= 2`, `x` and `x^k` agree on `{0, 1}` while having distinct formal degrees. -/
theorem degree_not_boolean_invariant (k : Nat) (hk : k ≥ 2) :
    (∀ x : Int, (x = 0 ∨ x = 1) → evalPolyZ (monomialPoly k) x = evalPolyZ (monomialPoly 1) x) ∧
    polyDegree (monomialPoly k) ≠ polyDegree (monomialPoly 1) := by
  constructor
  · intro x hx
    rw [evalPolyZ_monomial, evalPolyZ_monomial]
    have hk1 : k ≥ 1 := Nat.le_trans (by decide) hk
    rw [int_zero_one_pow_eq x hx k hk1, int_zero_one_pow_eq x hx 1 (by decide)]
  · rw [polyDegree_monomial, polyDegree_monomial]
    omega

/-- Strassen Valuation Collapse on `F2`: any additive map `F2 -> Nat` vanishes everywhere. -/
theorem strassen_valuation_collapse_nat
    (phi : Bool → Nat)
    (hadd : ∀ a b : Bool, phi (f2Add a b) = phi a + phi b) :
    phi false = 0 ∧ phi true = 0 := by
  have h0 : phi false = phi false + phi false := by
    have := hadd false false
    simpa [f2Add] using this
  have hfalse : phi false = 0 := by omega
  have h1 : phi false = phi true + phi true := by
    have := hadd true true
    simpa [f2Add] using this
  have htrue : phi true = 0 := by omega
  exact ⟨hfalse, htrue⟩

/-- Even signed `Z`-valued additive homomorphisms on `F2` collapse identically to zero. -/
theorem strassen_valuation_collapse_int
    (phi : Bool → Int)
    (hadd : ∀ a b : Bool, phi (f2Add a b) = phi a + phi b) :
    phi false = 0 ∧ phi true = 0 := by
  have h0 : phi false = phi false + phi false := by
    have := hadd false false
    simpa [f2Add] using this
  have hfalse : phi false = 0 := by omega
  have h1 : phi false = phi true + phi true := by
    have := hadd true true
    simpa [f2Add] using this
  have htrue : phi true = 0 := by omega
  exact ⟨hfalse, htrue⟩

theorem no_nontrivial_f2_valuation_nat :
    ¬ ∃ phi : Bool → Nat,
      (∀ a b : Bool, phi (f2Add a b) = phi a + phi b) ∧ phi true > 0 := by
  rintro ⟨phi, hadd, hpos⟩
  have ⟨_, htrue⟩ := strassen_valuation_collapse_nat phi hadd
  omega

theorem no_nontrivial_f2_valuation_int :
    ¬ ∃ phi : Bool → Int,
      (∀ a b : Bool, phi (f2Add a b) = phi a + phi b) ∧ phi true > 0 := by
  rintro ⟨phi, hadd, hpos⟩
  have ⟨_, htrue⟩ := strassen_valuation_collapse_int phi hadd
  omega

theorem no_f2_to_nat_unital_semiring_hom :
    ¬ ∃ phi : Bool → Nat,
      phi true = 1 ∧
      (∀ a b : Bool, phi (f2Add a b) = phi a + phi b) := by
  rintro ⟨phi, hone, hadd⟩
  have ⟨_, htrue⟩ := strassen_valuation_collapse_nat phi hadd
  omega


/-! ## Section 3: Classical Proof Complexity & Monotone Circuit Lower-Bound Weapons -/

/-- A Boolean literal: positive or negative occurrence of a variable index. -/
inductive Literal where
  | pos (v : Nat) : Literal
  | neg (v : Nat) : Literal
  deriving DecidableEq, Repr

abbrev Assignment := Nat → Bool

def Literal.eval (α : Assignment) : Literal → Bool
  | .pos v => α v
  | .neg v => !(α v)

def Literal.negate : Literal → Literal
  | .pos v => .neg v
  | .neg v => .pos v

theorem Literal.eval_negate (α : Assignment) (l : Literal) :
    (l.negate).eval α = !(l.eval α) := by
  cases l with
  | pos v => rfl
  | neg v => simp [Literal.negate, Literal.eval]

abbrev Clause := List Literal

def Clause.eval (α : Assignment) (c : Clause) : Bool :=
  c.any (Literal.eval α)

abbrev CNF := List Clause

def CNF.eval (α : Assignment) (f : CNF) : Bool :=
  f.all (Clause.eval α)

def CNF.Satisfiable (f : CNF) : Prop :=
  ∃ α : Assignment, f.eval α = true

def CNF.Unsatisfiable (f : CNF) : Prop :=
  ∀ α : Assignment, f.eval α = false

theorem CNF.unsatisfiable_iff_not_satisfiable (f : CNF) :
    f.Unsatisfiable ↔ ¬ f.Satisfiable := by
  constructor
  · intro h ⟨α, hα⟩
    have := h α
    rw [this] at hα
    contradiction
  · intro h α
    cases he : f.eval α
    · rfl
    · exact absurd ⟨α, he⟩ h

theorem Clause.eval_true_iff (α : Assignment) (c : Clause) :
    c.eval α = true ↔ ∃ l ∈ c, l.eval α = true := by
  induction c with
  | nil => simp [Clause.eval]
  | cons hd tl ih =>
    simp only [Clause.eval, List.any_cons, Bool.or_eq_true, List.mem_cons]
    constructor
    · intro h
      cases h with
      | inl hhd => exact ⟨hd, Or.inl rfl, hhd⟩
      | inr htl =>
        have ⟨l, hl, hev⟩ := ih.mp htl
        exact ⟨l, Or.inr hl, hev⟩
    · intro ⟨l, hl, hev⟩
      cases hl with
      | inl heq =>
        subst heq
        exact Or.inl hev
      | inr htl =>
        exact Or.inr (ih.mpr ⟨l, htl, hev⟩)

theorem CNF.eval_true_iff (α : Assignment) (f : CNF) :
    f.eval α = true ↔ ∀ c ∈ f, c.eval α = true := by
  induction f with
  | nil => simp [CNF.eval]
  | cons hd tl ih =>
    simp only [CNF.eval, List.all_cons, Bool.and_eq_true, List.mem_cons]
    constructor
    · intro ⟨hhd, htl⟩ c hc
      cases hc with
      | inl heq => subst heq; exact hhd
      | inr hmem => exact ih.mp htl c hmem
    · intro h
      exact ⟨h hd (Or.inl rfl), ih.mpr (fun c hc => h c (Or.inr hc))⟩

/-- Witness that `c` is a valid resolvent of `c1` and `c2` on pivot `v`. -/
structure IsResolvent (v : Nat) (c1 c2 c : Clause) : Prop where
  pos_in_left : Literal.pos v ∈ c1
  neg_in_right : Literal.neg v ∈ c2
  left_kept : ∀ l ∈ c1, l ≠ Literal.pos v → l ∈ c
  right_kept : ∀ l ∈ c2, l ≠ Literal.neg v → l ∈ c
  only_from_parents : ∀ l ∈ c, (l ∈ c1 ∧ l ≠ Literal.pos v) ∨ (l ∈ c2 ∧ l ≠ Literal.neg v)

/-- Live witness exposing pivot presence and parent origin across all `IsResolvent` constraint fields. -/
theorem isResolvent_pivot_and_parents {v : Nat} {c1 c2 c : Clause}
    (hr : IsResolvent v c1 c2 c) :
    Literal.pos v ∈ c1 ∧ Literal.neg v ∈ c2 ∧
    (∀ l ∈ c, (l ∈ c1 ∧ l ≠ Literal.pos v) ∨ (l ∈ c2 ∧ l ≠ Literal.neg v)) :=
  ⟨hr.pos_in_left, hr.neg_in_right, hr.only_from_parents⟩

def resolvent (v : Nat) (c1 c2 : Clause) : Clause :=
  c1.filter (fun l => decide (l ≠ Literal.pos v)) ++
  c2.filter (fun l => decide (l ≠ Literal.neg v))

theorem isResolvent_resolvent {v : Nat} {c1 c2 : Clause}
    (h1 : Literal.pos v ∈ c1) (h2 : Literal.neg v ∈ c2) :
    IsResolvent v c1 c2 (resolvent v c1 c2) where
  pos_in_left := h1
  neg_in_right := h2
  left_kept := by
    intro l hl hne
    simp only [resolvent, List.mem_append, List.mem_filter, decide_eq_true_eq]
    exact Or.inl ⟨hl, hne⟩
  right_kept := by
    intro l hl hne
    simp only [resolvent, List.mem_append, List.mem_filter, decide_eq_true_eq]
    exact Or.inr ⟨hl, hne⟩
  only_from_parents := by
    intro l hl
    simp only [resolvent, List.mem_append, List.mem_filter, decide_eq_true_eq] at hl
    exact hl

theorem resolution_step_sound {v : Nat} {c1 c2 c : Clause} {α : Assignment}
    (hr : IsResolvent v c1 c2 c)
    (h1 : c1.eval α = true) (h2 : c2.eval α = true) :
    c.eval α = true := by
  have ⟨l1, hl1, hev1⟩ := (Clause.eval_true_iff α c1).mp h1
  have ⟨l2, hl2, hev2⟩ := (Clause.eval_true_iff α c2).mp h2
  cases hv : α v
  · have hne : l1 ≠ Literal.pos v := by
      intro heq
      subst heq
      simp [Literal.eval, hv] at hev1
    have hl1_c : l1 ∈ c := hr.left_kept l1 hl1 hne
    exact (Clause.eval_true_iff α c).mpr ⟨l1, hl1_c, hev1⟩
  · have hne : l2 ≠ Literal.neg v := by
      intro heq
      subst heq
      simp [Literal.eval, hv] at hev2
    have hl2_c : l2 ∈ c := hr.right_kept l2 hl2 hne
    exact (Clause.eval_true_iff α c).mpr ⟨l2, hl2_c, hev2⟩

inductive ResTree (f : CNF) : Clause → Type where
  | leaf (c : Clause) (h : c ∈ f) : ResTree f c
  | node (v : Nat) {c1 c2 : Clause} (c : Clause)
      (hr : IsResolvent v c1 c2 c)
      (left : ResTree f c1) (right : ResTree f c2) : ResTree f c

def ResTree.size {f : CNF} : {c : Clause} → ResTree f c → Nat
  | _, .leaf _ _ => 1
  | _, .node _ _ _ left right => 1 + left.size + right.size

def ResTree.width {f : CNF} : {c : Clause} → ResTree f c → Nat
  | _, .leaf c _ => c.length
  | _, .node _ c _ left right => Nat.max c.length (Nat.max left.width right.width)

abbrev ResRefutation (f : CNF) := ResTree f []

theorem ResTree.size_pos {f : CNF} {c : Clause} (t : ResTree f c) : 0 < t.size := by
  cases t <;> simp [ResTree.size] <;> omega

theorem ResTree.width_ge_conclusion {f : CNF} {c : Clause} (t : ResTree f c) :
    c.length ≤ t.width := by
  cases t with
  | leaf c _ => exact Nat.le_refl _
  | node _ c _ _ _ => exact Nat.le_max_left _ _

theorem resolution_derivation_sound {f : CNF} {c : Clause} (t : ResTree f c)
    (α : Assignment) (hf : f.eval α = true) : c.eval α = true := by
  induction t with
  | leaf c hc =>
    exact (CNF.eval_true_iff α f).mp hf c hc
  | node _ c hr _ _ ih1 ih2 =>
    exact resolution_step_sound hr ih1 ih2

/-- Resolution Soundness: any CNF with a Resolution refutation is unsatisfiable. -/
theorem resolution_refutation_unsat {f : CNF} (t : ResRefutation f) :
    f.Unsatisfiable := by
  intro α
  cases h : f.eval α with
  | false => rfl
  | true =>
    have hc := resolution_derivation_sound t α h
    simp [Clause.eval] at hc

def trivialUnsatCNF : CNF := [[Literal.pos 0], [Literal.neg 0]]

def trivialRefutation : ResRefutation trivialUnsatCNF :=
  ResTree.node 0 []
    { pos_in_left := by decide
      neg_in_right := by decide
      left_kept := by intro l hl hne; simp at hl; exact absurd hl hne
      right_kept := by intro l hl hne; simp at hl; exact absurd hl hne
      only_from_parents := by intro l hl; simp at hl }
    (ResTree.leaf [Literal.pos 0] (by decide))
    (ResTree.leaf [Literal.neg 0] (by decide))

theorem trivialRefutation_metrics :
    trivialRefutation.size = 3 ∧ trivialRefutation.width = 1 := by
  decide

theorem trivialUnsatCNF_unsat : trivialUnsatCNF.Unsatisfiable :=
  resolution_refutation_unsat trivialRefutation

/-- General Finite Pigeonhole Principle (`PHP_n^(n+1)`). -/
def Injective {α β : Type} (f : α → β) : Prop :=
  ∀ x y : α, f x = f y → x = y

def punchHole {n : Nat} (h : Fin (n + 1)) (y : Fin (n + 1)) (hy : y ≠ h) : Fin n :=
  if hyn : y.val = n then
    ⟨h.val, by
      have hlt : h.val < n + 1 := h.isLt
      have hne : h.val ≠ n := by
        intro heq
        apply hy
        exact Fin.ext (hyn.trans heq.symm)
      omega⟩
  else
    ⟨y.val, by
      have hlt : y.val < n + 1 := y.isLt
      omega⟩

theorem punchHole_injective {n : Nat} (h : Fin (n + 1))
    (y1 y2 : Fin (n + 1)) (hy1 : y1 ≠ h) (hy2 : y2 ≠ h)
    (heq : punchHole h y1 hy1 = punchHole h y2 hy2) : y1 = y2 := by
  unfold punchHole at heq
  split at heq <;> split at heq
  · rename_i h1 h2
    exact Fin.ext (h1.trans h2.symm)
  · rename_i h1 h2
    have hval : h.val = y2.val := Fin.mk.inj heq
    exact absurd (Fin.ext hval.symm) hy2
  · rename_i h1 h2
    have hval : y1.val = h.val := Fin.mk.inj heq
    exact absurd (Fin.ext hval) hy1
  · exact Fin.ext (Fin.mk.inj heq)

theorem pigeonhole_principle : ∀ (n : Nat) (f : Fin (n + 1) → Fin n), ¬ Injective f
  | 0, f, _ =>
    Nat.not_lt_zero (f ⟨0, Nat.zero_lt_succ 0⟩).val (f ⟨0, Nat.zero_lt_succ 0⟩).isLt
  | n + 1, f, h_inj => by
    let lastPigeon : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    let hLast : Fin (n + 1) := f lastPigeon
    have h_ne : ∀ i : Fin (n + 1), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ hLast := by
      intro i heq
      have hinj := h_inj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ lastPigeon heq
      have hval : i.val = n + 1 := Fin.mk.inj hinj
      omega
    let g : Fin (n + 1) → Fin n := fun i =>
      punchHole hLast (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (h_ne i)
    have g_inj : Injective g := by
      intro i j hij
      have h1 := punchHole_injective hLast _ _ (h_ne i) (h_ne j) hij
      have h2 := h_inj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ h1
      exact Fin.ext (Fin.mk.inj h2)
    exact pigeonhole_principle n g g_inj

def phpVar (n i j : Nat) : Nat := i * n + j

def phpPigeonClause (n i : Nat) : Clause :=
  (List.range n).map (fun j => Literal.pos (phpVar n i j))

def phpHoleClause (n i1 i2 j : Nat) : Clause :=
  [Literal.neg (phpVar n i1 j), Literal.neg (phpVar n i2 j)]

def phpCNF (n : Nat) : CNF :=
  let pigeonClauses := (List.range (n + 1)).map (phpPigeonClause n)
  let holeClauses :=
    (List.range (n + 1)).flatMap fun i1 =>
      (List.range (n + 1)).flatMap fun i2 =>
        if i1 < i2 then
          (List.range n).map (fun j => phpHoleClause n i1 i2 j)
        else []
  pigeonClauses ++ holeClauses

def findHole (n : Nat) (α : Assignment) (i : Nat) : Nat → Option (Fin n)
  | 0 => none
  | k + 1 =>
    if h : k < n then
      if α (phpVar n i k) then some ⟨k, h⟩
      else findHole n α i k
    else findHole n α i k

theorem findHole_spec (n : Nat) (α : Assignment) (i : Nat) :
    ∀ k, (∃ j, j < k ∧ j < n ∧ α (phpVar n i j) = true) →
      ∃ h : Fin n, findHole n α i k = some h ∧ α (phpVar n i h.val) = true
  | 0, ⟨_, hj0, _⟩ => absurd hj0 (Nat.not_lt_zero _)
  | k + 1, ⟨j, hjk, hjn, hj_true⟩ => by
    unfold findHole
    have hk_or : j = k ∨ j < k := by omega
    split
    · rename_i hkn
      cases hk_true : α (phpVar n i k)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hjk' : j < k := by
          cases hk_or with
          | inl heq => subst heq; rw [hj_true] at hk_true; contradiction
          | inr hlt => exact hlt
        exact findHole_spec n α i k ⟨j, hjk', hjn, hj_true⟩
      · simp only [↓reduceIte]
        exact ⟨⟨k, hkn⟩, rfl, hk_true⟩
    · rename_i hkn
      have hjk' : j < k := by omega
      exact findHole_spec n α i k ⟨j, hjk', hjn, hj_true⟩

theorem phpCNF_unsat (n : Nat) : (phpCNF n).Unsatisfiable := by
  rw [CNF.unsatisfiable_iff_not_satisfiable]
  intro ⟨α, hα⟩
  have hclauses := (CNF.eval_true_iff α (phpCNF n)).mp hα
  have hpigeon : ∀ i : Fin (n + 1), ∃ h : Fin n, α (phpVar n i.val h.val) = true := by
    intro i
    have hmem : phpPigeonClause n i.val ∈ phpCNF n := by
      simp only [phpCNF, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl ⟨i.val, i.isLt, rfl⟩
    have hcl := hclauses (phpPigeonClause n i.val) hmem
    have ⟨l, hl_mem, hl_true⟩ := (Clause.eval_true_iff α _).mp hcl
    simp only [phpPigeonClause, List.mem_map, List.mem_range] at hl_mem
    rcases hl_mem with ⟨j, hj, rfl⟩
    have hj_eval : α (phpVar n i.val j) = true := hl_true
    have ⟨h, _, hh_true⟩ := findHole_spec n α i.val n ⟨j, hj, hj, hj_eval⟩
    exact ⟨h, hh_true⟩
  let holeOf : Fin (n + 1) → Fin n := fun i =>
    match findHole n α i.val n with
    | some h => h
    | none => ⟨0, by
        have ⟨h, _⟩ := hpigeon i
        exact Nat.zero_lt_of_lt h.isLt⟩
  have holeOf_true : ∀ i : Fin (n + 1), α (phpVar n i.val (holeOf i).val) = true := by
    intro i
    have ⟨h, hh⟩ := hpigeon i
    have hspec := findHole_spec n α i.val n ⟨h.val, h.isLt, h.isLt, hh⟩
    rcases hspec with ⟨h', hh', hh'_true⟩
    simp only [holeOf, hh']
    exact hh'_true
  have holeOf_inj : Injective holeOf := by
    intro i1 i2 heq
    have check_pair : ∀ a b : Fin (n + 1), a.val < b.val → holeOf a = holeOf b → False := by
      intro a b hab heq_ab
      let j := holeOf a
      have hmem : phpHoleClause n a.val b.val j.val ∈ phpCNF n := by
        simp only [phpCNF, List.mem_append, List.mem_flatMap, List.mem_range]
        refine Or.inr ⟨a.val, a.isLt, b.val, b.isLt, ?_⟩
        simp only [hab, ↓reduceIte, List.mem_map, List.mem_range]
        exact ⟨j.val, j.isLt, rfl⟩
      have hcl := hclauses (phpHoleClause n a.val b.val j.val) hmem
      have ⟨l, hl_mem, hl_true⟩ := (Clause.eval_true_iff α _).mp hcl
      have ha_true : α (phpVar n a.val j.val) = true := holeOf_true a
      have hb_true : α (phpVar n b.val j.val) = true := by
        simpa [j, heq_ab] using holeOf_true b
      simp only [phpHoleClause, List.mem_cons, List.not_mem_nil, or_false] at hl_mem
      cases hl_mem with
      | inl hl1 =>
        subst hl1
        simp [Literal.eval, ha_true] at hl_true
      | inr hl2 =>
        subst hl2
        simp [Literal.eval, hb_true] at hl_true
    rcases Nat.lt_trichotomy i1.val i2.val with hlt | heq_val | hgt
    · exact absurd heq (fun h => check_pair i1 i2 hlt h)
    · exact Fin.ext heq_val
    · exact absurd heq.symm (fun h => check_pair i2 i1 hgt h)
  exact pigeonhole_principle n holeOf holeOf_inj

/-- Monotone Boolean circuits (constants, inputs, AND, OR — no NOT). -/
inductive MonCircuit (n : Nat) where
  | const (b : Bool) : MonCircuit n
  | input (i : Fin n) : MonCircuit n
  | and (left right : MonCircuit n) : MonCircuit n
  | or (left right : MonCircuit n) : MonCircuit n
  deriving DecidableEq, Repr

def MonCircuit.eval {n : Nat} (c : MonCircuit n) (x : Fin n → Bool) : Bool :=
  match c with
  | .const b => b
  | .input i => x i
  | .and l r => l.eval x && r.eval x
  | .or l r => l.eval x || r.eval x

def boolLe (a b : Bool) : Prop :=
  a = true → b = true

def vecLe {n : Nat} (x y : Fin n → Bool) : Prop :=
  ∀ i : Fin n, boolLe (x i) (y i)

def IsMonotone {n : Nat} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y : Fin n → Bool, vecLe x y → boolLe (f x) (f y)

theorem monotone_circuit_is_monotone {n : Nat} (c : MonCircuit n) :
    IsMonotone c.eval := by
  intro x y hxy
  induction c with
  | const _ =>
    intro h
    exact h
  | input i =>
    exact hxy i
  | and l r ihl ihr =>
    intro h
    simp only [MonCircuit.eval, Bool.and_eq_true] at h ⊢
    exact ⟨ihl h.1, ihr h.2⟩
  | or l r ihl ihr =>
    intro h
    simp only [MonCircuit.eval, Bool.or_eq_true] at h ⊢
    cases h with
    | inl hl => exact Or.inl (ihl hl)
    | inr hr => exact Or.inr (ihr hr)

theorem non_monotone_has_no_monotone_circuit {n : Nat} (f : (Fin n → Bool) → Bool)
    (h_nonmono : ∃ x y : Fin n → Bool, vecLe x y ∧ f x = true ∧ f y = false) :
    ∀ c : MonCircuit n, ∃ z : Fin n → Bool, c.eval z ≠ f z := by
  intro c
  rcases h_nonmono with ⟨x, y, hxy, hfx, hfy⟩
  by_cases hcx : c.eval x = f x
  · by_cases hcy : c.eval y = f y
    · have hmono := monotone_circuit_is_monotone c x y hxy
      rw [hcx, hfx, hcy, hfy] at hmono
      have : false = true := hmono rfl
      contradiction
    · exact ⟨y, hcy⟩
  · exact ⟨x, hcx⟩

def notFn (x : Fin 1 → Bool) : Bool := !(x ⟨0, Nat.zero_lt_succ 0⟩)

theorem not_no_monotone_circuit :
    ∀ c : MonCircuit 1, ∃ z : Fin 1 → Bool, c.eval z ≠ notFn z := by
  apply non_monotone_has_no_monotone_circuit notFn
  refine ⟨(fun _ => false), (fun _ => true), ?_, rfl, rfl⟩
  intro _ h
  contradiction

def xorFn (x : Fin 2 → Bool) : Bool :=
  xor (x ⟨0, Nat.zero_lt_succ 1⟩) (x ⟨1, Nat.lt_succ_self 1⟩)

theorem xor_no_monotone_circuit :
    ∀ c : MonCircuit 2, ∃ z : Fin 2 → Bool, c.eval z ≠ xorFn z := by
  apply non_monotone_has_no_monotone_circuit xorFn
  let x10 : Fin 2 → Bool := fun i => decide (i.val = 0)
  let x11 : Fin 2 → Bool := fun _ => true
  refine ⟨x10, x11, ?_, rfl, rfl⟩
  intro _ _
  rfl

def exactly1Of3Fn (x : Fin 3 → Bool) : Bool :=
  let b0 := x ⟨0, by decide⟩
  let b1 := x ⟨1, by decide⟩
  let b2 := x ⟨2, by decide⟩
  (b0 && !b1 && !b2) || (!b0 && b1 && !b2) || (!b0 && !b1 && b2)

theorem exactly1Of3_no_monotone_circuit :
    ∀ c : MonCircuit 3, ∃ z : Fin 3 → Bool, c.eval z ≠ exactly1Of3Fn z := by
  apply non_monotone_has_no_monotone_circuit exactly1Of3Fn
  let x100 : Fin 3 → Bool := fun i => decide (i.val = 0)
  let x110 : Fin 3 → Bool := fun i => decide (i.val < 2)
  refine ⟨x100, x110, ?_, rfl, rfl⟩
  intro i
  match i with
  | ⟨0, _⟩ => intro _; rfl
  | ⟨1, _⟩ => intro hi; simp [x100] at hi
  | ⟨2, _⟩ => intro hi; simp [x100] at hi

/-- General Erdos-Rado Sunflower Lemma. -/
def fact : Nat → Nat
  | 0 => 1
  | w + 1 => (w + 1) * fact w

def erBound (w r : Nat) : Nat :=
  fact w * (r - 1) ^ w

theorem erBound_succ (w r : Nat) :
    erBound (w + 1) r = (w + 1) * (r - 1) * erBound w r := by
  simp only [erBound, fact, Nat.pow_succ]
  rw [Nat.mul_comm ((r - 1) ^ w) (r - 1)]
  rw [Nat.mul_assoc (w + 1) (fact w) ((r - 1) * (r - 1) ^ w)]
  rw [← Nat.mul_assoc (fact w) (r - 1) ((r - 1) ^ w)]
  rw [Nat.mul_comm (fact w) (r - 1)]
  rw [Nat.mul_assoc (r - 1) (fact w) ((r - 1) ^ w)]
  rw [← Nat.mul_assoc (w + 1) (r - 1)]

def IsCanonicalSet (s : List Nat) : Prop :=
  s.Pairwise (· < ·)

theorem canonical_head_lt {a : Nat} {tl : List Nat} (h : IsCanonicalSet (a :: tl)) :
    ∀ x ∈ tl, a < x :=
  (List.pairwise_cons.mp h).1

theorem canonical_tail {a : Nat} {tl : List Nat} (h : IsCanonicalSet (a :: tl)) :
    IsCanonicalSet tl :=
  (List.pairwise_cons.mp h).2

theorem canonical_ext : ∀ {s1 s2 : List Nat},
    IsCanonicalSet s1 → IsCanonicalSet s2 → (∀ x, x ∈ s1 ↔ x ∈ s2) → s1 = s2
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, heq => by
    have := (heq b).mpr List.mem_cons_self
    simp at this
  | a :: _, [], _, _, heq => by
    have := (heq a).mp List.mem_cons_self
    simp at this
  | a :: as, b :: bs, ha, hb, heq => by
    have ha_in_b : a ∈ b :: bs := (heq a).mp List.mem_cons_self
    have hb_in_a : b ∈ a :: as := (heq b).mpr List.mem_cons_self
    have hab : a = b := by
      cases List.mem_cons.mp ha_in_b with
      | inl h1 => exact h1
      | inr h1 =>
        have hba : b < a := canonical_head_lt hb a h1
        cases List.mem_cons.mp hb_in_a with
        | inl h2 => exact h2.symm
        | inr h2 =>
          have hab' : a < b := canonical_head_lt ha b h2
          omega
    subst hab
    have hsub : ∀ x, x ∈ as ↔ x ∈ bs := by
      intro x
      constructor
      · intro hx
        have hne : x ≠ a := by
          have := canonical_head_lt ha x hx
          omega
        cases List.mem_cons.mp ((heq x).mp (List.mem_cons_of_mem a hx)) with
        | inl hxa => exact absurd hxa hne
        | inr hxb => exact hxb
      · intro hx
        have hne : x ≠ a := by
          have := canonical_head_lt hb x hx
          omega
        cases List.mem_cons.mp ((heq x).mpr (List.mem_cons_of_mem a hx)) with
        | inl hxa => exact absurd hxa hne
        | inr hxa => exact hxa
    have htl := canonical_ext (canonical_tail ha) (canonical_tail hb) hsub
    rw [htl]

def removeElem (x : Nat) (s : List Nat) : List Nat :=
  s.filter (fun y => decide (y ≠ x))

theorem mem_removeElem {x y : Nat} {s : List Nat} :
    y ∈ removeElem x s ↔ y ∈ s ∧ y ≠ x := by
  simp [removeElem]

theorem removeElem_canonical {x : Nat} {s : List Nat} (h : IsCanonicalSet s) :
    IsCanonicalSet (removeElem x s) := by
  induction s with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    have htl := ih (canonical_tail h)
    have hlt := canonical_head_lt h
    simp only [removeElem, List.filter_cons]
    split
    · apply List.pairwise_cons.mpr
      refine ⟨?_, htl⟩
      intro y hy
      have hy_mem : y ∈ tl := (List.mem_filter.mp hy).1
      exact hlt y hy_mem
    · exact htl

theorem removeElem_length_of_mem {x : Nat} : ∀ {s : List Nat},
    IsCanonicalSet s → x ∈ s → (removeElem x s).length + 1 = s.length
  | [], _, hx => by simp at hx
  | a :: tl, hcan, hx => by
    have hlt := canonical_head_lt hcan
    have htl := canonical_tail hcan
    simp only [removeElem, List.filter_cons, List.length_cons]
    cases List.mem_cons.mp hx with
    | inl heq =>
      subst heq
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h_not_in : x ∉ tl := fun hmem => Nat.lt_irrefl x (hlt x hmem)
      have h_id : tl.filter (fun y => decide (y ≠ x)) = tl := by
        apply List.filter_eq_self.mpr
        intro y hy
        simp only [decide_eq_true_eq]
        intro hyx
        subst hyx
        exact h_not_in hy
      rw [h_id]
    | inr hmem =>
      have hne : a ≠ x := by
        have := hlt x hmem
        omega
      simp only [hne, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.length_cons]
      have ih := removeElem_length_of_mem htl hmem
      simp only [removeElem, ne_eq] at ih
      omega

def insertElem (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: tl =>
    if x < a then x :: a :: tl
    else if x = a then a :: tl
    else a :: insertElem x tl

theorem mem_insertElem {x y : Nat} : ∀ {s : List Nat},
    y ∈ insertElem x s ↔ y = x ∨ y ∈ s
  | [] => by simp [insertElem]
  | a :: tl => by
    unfold insertElem
    split
    · simp [List.mem_cons]
    · split
      · subst ‹x = a›
        simp only [List.mem_cons]
        constructor
        · intro h
          cases h with
          | inl h => exact Or.inl h
          | inr h => exact Or.inr (Or.inr h)
        · intro h
          cases h with
          | inl h => exact Or.inl h
          | inr h =>
            cases h with
            | inl h => exact Or.inl h
            | inr h => exact Or.inr h
      · simp only [List.mem_cons, mem_insertElem]
        constructor
        · intro h
          cases h with
          | inl h => exact Or.inr (Or.inl h)
          | inr h =>
            cases h with
            | inl h => exact Or.inl h
            | inr h => exact Or.inr (Or.inr h)
        · intro h
          cases h with
          | inl h => exact Or.inr (Or.inl h)
          | inr h =>
            cases h with
            | inl h => exact Or.inl h
            | inr h => exact Or.inr (Or.inr h)

theorem insertElem_canonical {x : Nat} : ∀ {s : List Nat},
    IsCanonicalSet s → IsCanonicalSet (insertElem x s)
  | [], _ => List.pairwise_cons.mpr ⟨fun _ h => by simp at h, List.Pairwise.nil⟩
  | a :: tl, hcan => by
    have hlt := canonical_head_lt hcan
    have htl := canonical_tail hcan
    unfold insertElem
    split
    · rename_i hxa
      apply List.pairwise_cons.mpr
      refine ⟨?_, hcan⟩
      intro y hy
      cases List.mem_cons.mp hy with
      | inl heq => subst heq; exact hxa
      | inr hmem => exact Nat.lt_trans hxa (hlt y hmem)
    · split
      · exact hcan
      · rename_i hxa hne
        apply List.pairwise_cons.mpr
        refine ⟨?_, insertElem_canonical htl⟩
        intro y hy
        rw [mem_insertElem] at hy
        cases hy with
        | inl hyx => subst hyx; omega
        | inr hmem => exact hlt y hmem

theorem insertElem_removeElem {x : Nat} {s : List Nat}
    (hcan : IsCanonicalSet s) (hx : x ∈ s) :
    insertElem x (removeElem x s) = s := by
  apply canonical_ext (insertElem_canonical (removeElem_canonical hcan)) hcan
  intro y
  rw [mem_insertElem, mem_removeElem]
  constructor
  · intro h
    cases h with
    | inl heq => subst heq; exact hx
    | inr h => exact h.1
  · intro hy
    by_cases hyx : y = x
    · exact Or.inl hyx
    · exact Or.inr ⟨hy, hyx⟩

structure IsSunflower (F : List (List Nat)) (r : Nat) (core : List Nat) (petals : List (List Nat)) : Prop where
  petals_subset : ∀ A ∈ petals, A ∈ F
  petals_nodup : petals.Nodup
  petals_length : petals.length = r
  core_in_all : ∀ x ∈ core, ∀ A ∈ petals, x ∈ A
  pairwise_inter : ∀ A ∈ petals, ∀ B ∈ petals, A ≠ B → ∀ x, x ∈ A → x ∈ B → x ∈ core

def disjointSets (a b : List Nat) : Bool :=
  !(a.any (fun x => b.contains x))

theorem disjointSets_true_iff (a b : List Nat) :
    disjointSets a b = true ↔ ∀ x, ¬ (x ∈ a ∧ x ∈ b) := by
  simp only [disjointSets, Bool.not_eq_true', List.any_eq_false, List.contains_eq_mem,
    decide_eq_true_eq]
  constructor
  · intro h x ⟨hxa, hxb⟩
    have := h x hxa
    contradiction
  · intro h x hxa hxb
    exact h x ⟨hxa, hxb⟩

def maximalDisjoint (acc : List (List Nat)) : List (List Nat) → List (List Nat)
  | [] => acc
  | a :: rest =>
    if acc.all (fun b => disjointSets a b) then
      maximalDisjoint (a :: acc) rest
    else
      maximalDisjoint acc rest

theorem acc_subset_maximalDisjoint (acc rest : List (List Nat)) :
    ∀ b ∈ acc, b ∈ maximalDisjoint acc rest := by
  induction rest generalizing acc with
  | nil => intro b hb; exact hb
  | cons a tl ih =>
    intro b hb
    unfold maximalDisjoint
    split
    · exact ih (a :: acc) b (List.mem_cons_of_mem a hb)
    · exact ih acc b hb

theorem maximalDisjoint_subset (acc rest : List (List Nat)) :
    ∀ s ∈ maximalDisjoint acc rest, s ∈ acc ∨ s ∈ rest := by
  induction rest generalizing acc with
  | nil =>
    intro s hs
    exact Or.inl hs
  | cons a tl ih =>
    intro s hs
    unfold maximalDisjoint at hs
    split at hs
    · cases ih (a :: acc) s hs with
      | inl h =>
        cases List.mem_cons.mp h with
        | inl heq => exact Or.inr (heq ▸ List.mem_cons_self)
        | inr hacc => exact Or.inl hacc
      | inr htl => exact Or.inr (List.mem_cons_of_mem a htl)
    · cases ih acc s hs with
      | inl h => exact Or.inl h
      | inr htl => exact Or.inr (List.mem_cons_of_mem a htl)

theorem maximalDisjoint_nodup_and_disjoint (acc rest : List (List Nat))
    (h_nonempty : ∀ s ∈ rest, s ≠ [])
    (h_acc_nodup : acc.Nodup)
    (h_acc_disj : ∀ a ∈ acc, ∀ b ∈ acc, a ≠ b → ∀ x, ¬ (x ∈ a ∧ x ∈ b)) :
    (maximalDisjoint acc rest).Nodup ∧
    (∀ a ∈ maximalDisjoint acc rest, ∀ b ∈ maximalDisjoint acc rest,
      a ≠ b → ∀ x, ¬ (x ∈ a ∧ x ∈ b)) := by
  induction rest generalizing acc with
  | nil => exact ⟨h_acc_nodup, h_acc_disj⟩
  | cons a tl ih =>
    have ha_ne : a ≠ [] := h_nonempty a List.mem_cons_self
    have htl_ne : ∀ s ∈ tl, s ≠ [] := fun s hs => h_nonempty s (List.mem_cons_of_mem a hs)
    unfold maximalDisjoint
    split
    · rename_i h_all
      rw [List.all_eq_true] at h_all
      have ha_notin : a ∉ acc := by
        intro ha_mem
        have hdisj := (disjointSets_true_iff a a).mp (h_all a ha_mem)
        cases a with
        | nil => exact ha_ne rfl
        | cons x _ => exact hdisj x ⟨List.mem_cons_self, List.mem_cons_self⟩
      have h_new_nodup : (a :: acc).Nodup := List.nodup_cons.mpr ⟨ha_notin, h_acc_nodup⟩
      have h_new_disj : ∀ u ∈ a :: acc, ∀ v ∈ a :: acc, u ≠ v → ∀ x, ¬ (x ∈ u ∧ x ∈ v) := by
        intro u hu v hv huv x
        cases List.mem_cons.mp hu with
        | inl hua =>
          subst hua
          cases List.mem_cons.mp hv with
          | inl hva => exact absurd hva.symm huv
          | inr hv_acc => exact (disjointSets_true_iff u v).mp (h_all v hv_acc) x
        | inr hu_acc =>
          cases List.mem_cons.mp hv with
          | inl hva =>
            subst hva
            intro ⟨hxu, hxv⟩
            exact (disjointSets_true_iff v u).mp (h_all u hu_acc) x ⟨hxv, hxu⟩
          | inr hv_acc => exact h_acc_disj u hu_acc v hv_acc huv x
      exact ih (a :: acc) htl_ne h_new_nodup h_new_disj
    · exact ih acc htl_ne h_acc_nodup h_acc_disj

theorem maximalDisjoint_hits_all (acc rest : List (List Nat))
    (h_nonempty : ∀ s ∈ rest, s ≠ []) :
    ∀ s ∈ rest, ∃ d ∈ maximalDisjoint acc rest, ∃ x, x ∈ s ∧ x ∈ d := by
  induction rest generalizing acc with
  | nil => intro s hs; simp at hs
  | cons a tl ih =>
    have ha_ne : a ≠ [] := h_nonempty a List.mem_cons_self
    have htl_ne : ∀ s ∈ tl, s ≠ [] := fun s hs => h_nonempty s (List.mem_cons_of_mem a hs)
    intro s hs
    unfold maximalDisjoint
    by_cases h_all : acc.all (fun b => disjointSets a b) = true
    · simp only [h_all, ↓reduceIte]
      cases List.mem_cons.mp hs with
      | inl hsa =>
        subst hsa
        have ha_in : s ∈ maximalDisjoint (s :: acc) tl :=
          acc_subset_maximalDisjoint (s :: acc) tl s List.mem_cons_self
        cases s with
        | nil => exact absurd rfl ha_ne
        | cons x _ => exact ⟨x :: _, ha_in, x, List.mem_cons_self, List.mem_cons_self⟩
      | inr hstl => exact ih (a :: acc) htl_ne s hstl
    · simp only [h_all, Bool.false_eq_true, ↓reduceIte]
      cases List.mem_cons.mp hs with
      | inl hsa =>
        subst hsa
        have h_exists_not : ∃ b ∈ acc, disjointSets s b = false := by
          have : ¬ (∀ b ∈ acc, disjointSets s b = true) := by
            intro h
            exact h_all (List.all_eq_true.mpr h)
          clear h_all
          induction acc with
          | nil => exact absurd (fun b hb => by simp at hb) this
          | cons b bs ih_acc =>
            by_cases hb : disjointSets s b = true
            · have h_not_bs : ¬ (∀ b' ∈ bs, disjointSets s b' = true) := by
                intro hbs
                apply this
                intro b' hb'
                cases List.mem_cons.mp hb' with
                | inl heq => subst heq; exact hb
                | inr hmem => exact hbs b' hmem
              rcases ih_acc h_not_bs with ⟨b', hb', hfalse⟩
              exact ⟨b', List.mem_cons_of_mem b hb', hfalse⟩
            · cases hdb : disjointSets s b with
              | false => exact ⟨b, List.mem_cons_self, hdb⟩
              | true => exact absurd hdb hb
        rcases h_exists_not with ⟨b, hb_acc, hfalse⟩
        have hb_in : b ∈ maximalDisjoint acc tl := acc_subset_maximalDisjoint acc tl b hb_acc
        have h_hit : ∃ x, x ∈ s ∧ x ∈ b := by
          simp only [disjointSets, Bool.not_eq_false', List.any_eq_true, List.contains_eq_mem,
            decide_eq_true_eq] at hfalse
          exact hfalse
        rcases h_hit with ⟨x, hxs, hxb⟩
        exact ⟨b, hb_in, x, hxs, hxb⟩
      | inr hstl => exact ih acc htl_ne s hstl

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

theorem sumList_le_mul (f : Nat → Nat) (M : Nat) :
    ∀ (u : List Nat), (∀ x ∈ u, f x ≤ M) → sumList (u.map f) ≤ u.length * M
  | [], _ => by simp [sumList]
  | a :: tl, h => by
    simp only [List.map_cons, sumList, List.length_cons, Nat.succ_mul]
    have ha : f a ≤ M := h a List.mem_cons_self
    have htl : sumList (tl.map f) ≤ tl.length * M :=
      sumList_le_mul f M tl (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumList_map_add (f g : Nat → Nat) :
    ∀ u : List Nat, sumList (u.map (fun x => f x + g x)) = sumList (u.map f) + sumList (u.map g)
  | [] => rfl
  | a :: tl => by
    simp only [List.map_cons, sumList, sumList_map_add f g tl]
    omega

theorem pigeonhole_list_sum (U : List Nat) :
    ∀ (F : List (List Nat)),
      (∀ s ∈ F, ∃ x ∈ U, x ∈ s) →
      F.length ≤ sumList (U.map (fun x => (F.filter (fun s => s.contains x)).length))
  | [], _ => Nat.zero_le _
  | s :: F', h_hits => by
    have hs_hit : ∃ x ∈ U, x ∈ s := h_hits s List.mem_cons_self
    have hF'_hits : ∀ t ∈ F', ∃ x ∈ U, x ∈ t := fun t ht => h_hits t (List.mem_cons_of_mem s ht)
    have ih := pigeonhole_list_sum U F' hF'_hits
    let degF' : Nat → Nat := fun x => (F'.filter (fun t => t.contains x)).length
    let ind : Nat → Nat := fun x => if s.contains x then 1 else 0
    have h_eq : ∀ u : List Nat,
        sumList (u.map (fun x => ((s :: F').filter (fun t => t.contains x)).length)) =
        sumList (u.map (fun x => ind x + degF' x)) := by
      intro u
      congr 1
      induction u with
      | nil => rfl
      | cons y ys ihu =>
        simp only [List.map_cons]
        rw [ihu]
        congr 1
        simp only [List.filter_cons, ind, degF']
        split <;> simp [List.length_cons, Nat.add_comm]
    rw [h_eq U, sumList_map_add ind degF' U]
    have h_ind_ge : 1 ≤ sumList (U.map ind) := by
      rcases hs_hit with ⟨x, hxU, hxs⟩
      clear h_eq ih h_hits hF'_hits
      induction U with
      | nil => simp at hxU
      | cons y ys ihu =>
        simp only [List.map_cons, sumList]
        cases List.mem_cons.mp hxU with
        | inl heq =>
          subst heq
          have hcont : s.contains x = true := by simp [List.contains_eq_mem, hxs]
          simp only [ind, hcont, ↓reduceIte]
          omega
        | inr hmem =>
          have := ihu hmem
          omega
    simp only [List.length_cons, degF'] at ih ⊢
    omega

theorem exists_exceeding_bound (U : List Nat) (f : Nat → Nat) (M : Nat)
    (h_sum : U.length * M < sumList (U.map f)) :
    ∃ x ∈ U, M < f x := by
  induction U with
  | nil => simp [sumList] at h_sum
  | cons a tl ih =>
    simp only [List.length_cons, Nat.succ_mul, List.map_cons, sumList] at h_sum
    by_cases ha : M < f a
    · exact ⟨a, List.mem_cons_self, ha⟩
    · have htl_sum : tl.length * M < sumList (tl.map f) := by omega
      rcases ih htl_sum with ⟨x, hx, hfx⟩
      exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

theorem flatten_length_le_mul (w : Nat) :
    ∀ (D : List (List Nat)), (∀ d ∈ D, d.length = w) → D.flatten.length = D.length * w
  | [], _ => by simp
  | d :: ds, h => by
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hd : d.length = w := h d List.mem_cons_self
    have hds : ds.flatten.length = ds.length * w :=
      flatten_length_le_mul w ds (fun x hx => h x (List.mem_cons_of_mem d hx))
    omega

theorem mem_flatten_of_mem {x : Nat} {d : List Nat} {D : List (List Nat)}
    (hxd : x ∈ d) (hdD : d ∈ D) : x ∈ D.flatten := by
  induction D with
  | nil => simp at hdD
  | cons a ds ih =>
    simp only [List.flatten_cons, List.mem_append]
    cases List.mem_cons.mp hdD with
    | inl heq => subst heq; exact Or.inl hxd
    | inr hmem => exact Or.inr (ih hmem)

theorem nodup_map_of_inj {α β : Type} (f : α → β) :
    ∀ (l : List α), l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.Pairwise.nil
  | a :: tl, hnd, hinj => by
    have h_not_in : a ∉ tl := (List.nodup_cons.mp hnd).1
    have htl_nd : tl.Nodup := (List.nodup_cons.mp hnd).2
    have htl_inj : ∀ x ∈ tl, ∀ y ∈ tl, f x = f y → x = y :=
      fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
    have htl_map : (tl.map f).Nodup := nodup_map_of_inj f tl htl_nd htl_inj
    apply List.nodup_cons.mpr
    refine ⟨?_, htl_map⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb_tl, hfb⟩
    have hab : b = a := hinj b (List.mem_cons_of_mem a hb_tl) a List.mem_cons_self hfb
    subst hab
    exact h_not_in hb_tl

theorem take_subset {α : Type} : ∀ (n : Nat) (l : List α) (x : α), x ∈ l.take n → x ∈ l
  | 0, _, _, hx => by simp at hx
  | _ + 1, [], _, hx => by simp at hx
  | n + 1, a :: tl, x, hx => by
    simp only [List.take_succ_cons, List.mem_cons] at hx
    cases hx with
    | inl heq => subst heq; exact List.mem_cons_self
    | inr hmem => exact List.mem_cons_of_mem a (take_subset n tl x hmem)

theorem nodup_take {α : Type} : ∀ (n : Nat) (l : List α), l.Nodup → (l.take n).Nodup
  | 0, _, _ => List.Pairwise.nil
  | _ + 1, [], _ => List.Pairwise.nil
  | n + 1, a :: tl, hnd => by
    have ha : a ∉ tl := (List.nodup_cons.mp hnd).1
    have htl : tl.Nodup := (List.nodup_cons.mp hnd).2
    simp only [List.take_succ_cons]
    apply List.nodup_cons.mpr
    refine ⟨?_, nodup_take n tl htl⟩
    intro hmem
    exact ha (take_subset n tl a hmem)

theorem nodup_filter {α : Type} (p : α → Bool) : ∀ (l : List α), l.Nodup → (l.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | a :: tl, hnd => by
    have ha : a ∉ tl := (List.nodup_cons.mp hnd).1
    have htl : tl.Nodup := (List.nodup_cons.mp hnd).2
    simp only [List.filter_cons]
    split
    · apply List.nodup_cons.mpr
      refine ⟨?_, nodup_filter p tl htl⟩
      intro hmem
      exact ha (List.mem_filter.mp hmem).1
    · exact nodup_filter p tl htl

/-- General Erdos-Rado Sunflower Lemma for all uniformities `w` and petal counts `r >= 1`. -/
theorem erdos_rado_sunflower :
    ∀ (w r : Nat) (F : List (List Nat)),
      1 ≤ r →
      F.Nodup →
      (∀ s ∈ F, IsCanonicalSet s ∧ s.length = w) →
      erBound w r < F.length →
      ∃ core petals, IsSunflower F r core petals
  | 0, r, F, _, h_nodup, h_prop, h_len => by
    have h_er0 : erBound 0 r = 1 := by simp [erBound, fact, Nat.pow_zero]
    rw [h_er0] at h_len
    match F with
    | [] => simp at h_len
    | [_] => simp at h_len
    | s1 :: s2 :: rest =>
      have hs1 : s1.length = 0 := (h_prop s1 List.mem_cons_self).2
      have hs2 : s2.length = 0 := (h_prop s2 (List.mem_cons_of_mem s1 List.mem_cons_self)).2
      have heq1 : s1 = [] := List.eq_nil_of_length_eq_zero hs1
      have heq2 : s2 = [] := List.eq_nil_of_length_eq_zero hs2
      subst heq1 heq2
      have h_not_in : [] ∉ [] :: rest := (List.nodup_cons.mp h_nodup).1
      exact absurd List.mem_cons_self h_not_in
  | w + 1, r, F, hr, h_nodup, h_prop, h_len => by
    by_cases hr1 : r = 1
    · subst hr1
      match F with
      | [] => simp at h_len
      | a :: _ =>
        refine ⟨[], [a], ?_⟩
        exact
          { petals_subset := fun A hA => by
              cases List.mem_cons.mp hA with
              | inl heq => subst heq; exact List.mem_cons_self
              | inr h => simp at h
            petals_nodup := List.nodup_cons.mpr ⟨fun h => by simp at h, List.Pairwise.nil⟩
            petals_length := rfl
            core_in_all := fun x hx => by simp at hx
            pairwise_inter := fun A hA B hB hne => by
              have ha : A = a := by simpa using hA
              have hb : B = a := by simpa using hB
              exact absurd (ha.trans hb.symm) hne }
    · have hr2 : 2 ≤ r := by omega
      have h_nonempty : ∀ s ∈ F, s ≠ [] := by
        intro s hs hnil
        have hlen := (h_prop s hs).2
        rw [hnil] at hlen
        simp at hlen
      let D := maximalDisjoint [] F
      have hD_sub : ∀ s ∈ D, s ∈ F := by
        intro s hs
        cases maximalDisjoint_subset [] F s hs with
        | inl h => simp at h
        | inr h => exact h
      have hD_prop := maximalDisjoint_nodup_and_disjoint [] F h_nonempty List.Pairwise.nil
        (fun a ha => by simp at ha)
      have hD_nodup : D.Nodup := hD_prop.1
      have hD_disj : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ∀ x, ¬ (x ∈ a ∧ x ∈ b) := hD_prop.2
      by_cases hD_big : r ≤ D.length
      · refine ⟨[], D.take r, ?_⟩
        exact
          { petals_subset := fun A hA => hD_sub A (take_subset r D A hA)
            petals_nodup := nodup_take r D hD_nodup
            petals_length := List.length_take_of_le hD_big
            core_in_all := fun x hx => by simp at hx
            pairwise_inter := fun A hA B hB hne x hxA hxB =>
              absurd ⟨hxA, hxB⟩ (hD_disj A (take_subset r D A hA) B (take_subset r D B hB) hne x) }
      · have hD_lt : D.length ≤ r - 1 := by omega
        let U := D.flatten
        have hU_hits : ∀ s ∈ F, ∃ x ∈ U, x ∈ s := by
          intro s hs
          rcases maximalDisjoint_hits_all [] F h_nonempty s hs with ⟨d, hdD, x, hxs, hxd⟩
          exact ⟨x, mem_flatten_of_mem hxd hdD, hxs⟩
        have hD_len : ∀ d ∈ D, d.length = w + 1 := fun d hd => (h_prop d (hD_sub d hd)).2
        have hU_len : U.length = D.length * (w + 1) := flatten_length_le_mul (w + 1) D hD_len
        have hU_bound : U.length ≤ (r - 1) * (w + 1) := by
          rw [hU_len]
          exact Nat.mul_le_mul_right (w + 1) hD_lt
        let deg : Nat → Nat := fun x => (F.filter (fun s => s.contains x)).length
        have h_pigeon : F.length ≤ sumList (U.map deg) := pigeonhole_list_sum U F hU_hits
        have h_er_lt_sum : U.length * erBound w r < sumList (U.map deg) := by
          have h_mul : U.length * erBound w r ≤ (r - 1) * (w + 1) * erBound w r :=
            Nat.mul_le_mul_right (erBound w r) hU_bound
          have h_eq : (r - 1) * (w + 1) * erBound w r = erBound (w + 1) r := by
            rw [Nat.mul_comm (r - 1) (w + 1)]
            exact (erBound_succ w r).symm
          omega
        rcases exists_exceeding_bound U deg (erBound w r) h_er_lt_sum with ⟨x, _, hx_deg⟩
        let Fx_src := F.filter (fun s => s.contains x)
        let Fx := Fx_src.map (removeElem x)
        have h_src_nodup : Fx_src.Nodup := nodup_filter _ F h_nodup
        have h_inj_rem : ∀ a ∈ Fx_src, ∀ b ∈ Fx_src, removeElem x a = removeElem x b → a = b := by
          intro a ha b hb heq
          have ha_mem := List.mem_filter.mp ha
          have hb_mem := List.mem_filter.mp hb
          have ha_can : IsCanonicalSet a := (h_prop a ha_mem.1).1
          have hb_can : IsCanonicalSet b := (h_prop b hb_mem.1).1
          have hxa : x ∈ a := by simpa [List.contains_eq_mem] using ha_mem.2
          have hxb : x ∈ b := by simpa [List.contains_eq_mem] using hb_mem.2
          calc
            a = insertElem x (removeElem x a) := (insertElem_removeElem ha_can hxa).symm
            _ = insertElem x (removeElem x b) := by rw [heq]
            _ = b := insertElem_removeElem hb_can hxb
        have hFx_nodup : Fx.Nodup := nodup_map_of_inj (removeElem x) Fx_src h_src_nodup h_inj_rem
        have hFx_prop : ∀ s' ∈ Fx, IsCanonicalSet s' ∧ s'.length = w := by
          intro s' hs'
          rcases List.mem_map.mp hs' with ⟨s, hs_src, rfl⟩
          have hs_mem := List.mem_filter.mp hs_src
          have hs_can : IsCanonicalSet s := (h_prop s hs_mem.1).1
          have hs_len : s.length = w + 1 := (h_prop s hs_mem.1).2
          have hxs : x ∈ s := by simpa [List.contains_eq_mem] using hs_mem.2
          refine ⟨removeElem_canonical hs_can, ?_⟩
          have := removeElem_length_of_mem hs_can hxs
          omega
        have hFx_len : erBound w r < Fx.length := by
          simpa [Fx, Fx_src, deg, List.length_map] using hx_deg
        rcases erdos_rado_sunflower w r Fx hr hFx_nodup hFx_prop hFx_len with
          ⟨core', petals', hSF'⟩
        have hpetals'_info : ∀ A' ∈ petals', IsCanonicalSet A' ∧ x ∉ A' ∧ insertElem x A' ∈ F := by
          intro A' hA'
          have hA'_Fx : A' ∈ Fx := hSF'.petals_subset A' hA'
          rcases List.mem_map.mp hA'_Fx with ⟨S, hS_src, rfl⟩
          have hS_mem := List.mem_filter.mp hS_src
          have hS_can : IsCanonicalSet S := (h_prop S hS_mem.1).1
          have hxS : x ∈ S := by simpa [List.contains_eq_mem] using hS_mem.2
          refine ⟨removeElem_canonical hS_can, ?_, ?_⟩
          · intro h_in
            exact (mem_removeElem.mp h_in).2 rfl
          · rw [insertElem_removeElem hS_can hxS]
            exact hS_mem.1
        have h_inj_ins : ∀ A' ∈ petals', ∀ B' ∈ petals',
            insertElem x A' = insertElem x B' → A' = B' := by
          intro A' hA' B' hB' heq
          have ⟨hA'_can, hxA', _⟩ := hpetals'_info A' hA'
          have ⟨hB'_can, hxB', _⟩ := hpetals'_info B' hB'
          apply canonical_ext hA'_can hB'_can
          intro y
          have hy_neA : y ∈ A' → y ≠ x := fun hy heq_yx => hxA' (heq_yx ▸ hy)
          have hy_neB : y ∈ B' → y ≠ x := fun hy heq_yx => hxB' (heq_yx ▸ hy)
          constructor
          · intro hyA
            have hy_ins : y ∈ insertElem x A' := mem_insertElem.mpr (Or.inr hyA)
            rw [heq] at hy_ins
            cases mem_insertElem.mp hy_ins with
            | inl hyx => exact absurd hyx (hy_neA hyA)
            | inr hyB => exact hyB
          · intro hyB
            have hy_ins : y ∈ insertElem x B' := mem_insertElem.mpr (Or.inr hyB)
            rw [← heq] at hy_ins
            cases mem_insertElem.mp hy_ins with
            | inl hyx => exact absurd hyx (hy_neB hyB)
            | inr hyA => exact hyA
        refine ⟨x :: core', petals'.map (insertElem x), ?_⟩
        exact
          { petals_subset := fun A hA => by
              rcases List.mem_map.mp hA with ⟨A', hA', rfl⟩
              exact (hpetals'_info A' hA').2.2
            petals_nodup := nodup_map_of_inj (insertElem x) petals' hSF'.petals_nodup h_inj_ins
            petals_length := by rw [List.length_map, hSF'.petals_length]
            core_in_all := fun y hy A hA => by
              rcases List.mem_map.mp hA with ⟨A', hA', rfl⟩
              rw [mem_insertElem]
              cases List.mem_cons.mp hy with
              | inl hyx => exact Or.inl hyx
              | inr hyc => exact Or.inr (hSF'.core_in_all y hyc A' hA')
            pairwise_inter := fun A hA B hB hne y hyA hyB => by
              rcases List.mem_map.mp hA with ⟨A', hA', rfl⟩
              rcases List.mem_map.mp hB with ⟨B', hB', rfl⟩
              have hne' : A' ≠ B' := fun heq => hne (by rw [heq])
              rw [mem_insertElem] at hyA hyB
              apply List.mem_cons.mpr
              by_cases hyx : y = x
              · exact Or.inl hyx
              · refine Or.inr (hSF'.pairwise_inter A' hA' B' hB' hne' y ?_ ?_)
                · cases hyA with | inl h => exact absurd h hyx | inr h => exact h
                · cases hyB with | inl h => exact absurd h hyx | inr h => exact h }

theorem sunflower_w1 (r : Nat) (F : List (List Nat))
    (hr : 1 ≤ r) (h_nodup : F.Nodup)
    (h_prop : ∀ s ∈ F, IsCanonicalSet s ∧ s.length = 1)
    (h_len : r - 1 < F.length) :
    ∃ core petals, IsSunflower F r core petals := by
  have hb : erBound 1 r = r - 1 := by simp [erBound, fact]
  rw [← hb] at h_len
  exact erdos_rado_sunflower 1 r F hr h_nodup h_prop h_len

theorem sunflower_w2 (r : Nat) (F : List (List Nat))
    (hr : 1 ≤ r) (h_nodup : F.Nodup)
    (h_prop : ∀ s ∈ F, IsCanonicalSet s ∧ s.length = 2)
    (h_len : 2 * (r - 1) ^ 2 < F.length) :
    ∃ core petals, IsSunflower F r core petals := by
  have hb : erBound 2 r = 2 * (r - 1) ^ 2 := by simp [erBound, fact]
  rw [← hb] at h_len
  exact erdos_rado_sunflower 2 r F hr h_nodup h_prop h_len

end Math.ProofComplexity
