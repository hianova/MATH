/-
  Math.GaussLimitCycle — 2D Gaussian-Integer Z[i] Limit-Cycle Quadrature Primitive
  ================================================================================
  Pure-`Init` Lean 4 (zero `import`, zero `sorry`, zero `axiom`, zero `native_decide`,
  zero `set_option`, `-DwarningAsError=true` clean, zero `.olean` emitted).

  Provides the canonical discrete 2D quadrature oscillation primitive over `Z[i]`:
    1. Exact 90-degree unitary rotation `rot90` (`z ↦ i * z`) conserves squared
       Euclidean norm `normSq` identically (`rot90_normSq_exact`,
       `rot90Iter_normSq_exact`) and has exact period 4 (`rot90_period4`).
    2. `rot90` is a bijection on `Z[i]` with explicit inverse `rot90Inv`
       (`rot90_left_inv`, `rot90_right_inv`, `rot90_bijective`), and induces a
       4-phase bijection on every nonzero canonical orbit `{(±R, 0), (0, ±R)}`
       (`phaseOrbit_bijective`, `limit_cycle_four_phases_distinct`).
    3. Discrete radial restoring map preserves annulus membership `[rMinSq, rMaxSq]`
       across arbitrarily many perturbed quadrature steps (`annulus_invariant_iter`).
    4. Concrete sign-dominant restorer `phaseLockRestore R` projects onto the exact
       radius-`R` circle while preserving dominant-axis phase with zero lag
       (`phaseLockRestore_on_circle`, `phaseLockRestore_phaseIdx`,
       `phaseLockRestore_zero_lag_pos_re`).
-/

namespace Math.GaussLimitCycle

/-- Exact Gaussian integer `re + i * im` for zero-FP 2D quadrature oscillation. -/
structure Gauss2 where
  re : Int
  im : Int
  deriving DecidableEq, Repr

/-- Squared Euclidean norm `|z|^2 = re^2 + im^2`. -/
def normSq (z : Gauss2) : Int :=
  z.re * z.re + z.im * z.im

/-- Exact unitary 90-degree quadrature rotation (`z ↦ i * z`). -/
def rot90 (z : Gauss2) : Gauss2 :=
  ⟨-z.im, z.re⟩

/-- Exact inverse unitary rotation (`z ↦ -i * z`). -/
def rot90Inv (z : Gauss2) : Gauss2 :=
  ⟨z.im, -z.re⟩

/-- Exact unitary rotation preserves squared amplitude identically (zero dissipation). -/
theorem rot90_normSq_exact (z : Gauss2) :
    normSq (rot90 z) = normSq z := by
  unfold normSq rot90
  simp only
  have hneg : (-z.im) * (-z.im) = z.im * z.im := Int.neg_mul_neg z.im z.im
  rw [hneg, Int.add_comm]

/-- Left inverse law: `rot90Inv (rot90 z) = z`. -/
theorem rot90_left_inv (z : Gauss2) :
    rot90Inv (rot90 z) = z := by
  rcases z with ⟨re, im⟩
  simp only [rot90Inv, rot90, Gauss2.mk.injEq]
  exact ⟨trivial, by omega⟩

/-- Right inverse law: `rot90 (rot90Inv z) = z`. -/
theorem rot90_right_inv (z : Gauss2) :
    rot90 (rot90Inv z) = z := by
  rcases z with ⟨re, im⟩
  simp only [rot90Inv, rot90, Gauss2.mk.injEq]
  exact ⟨by omega, trivial⟩

/-- `rot90` is a bijection on `Z[i]` (injective and surjective). -/
theorem rot90_bijective :
    (∀ a b : Gauss2, rot90 a = rot90 b → a = b) ∧
    (∀ b : Gauss2, ∃ a : Gauss2, rot90 a = b) := by
  refine ⟨?_, ?_⟩
  · intro a b h
    calc a = rot90Inv (rot90 a) := (rot90_left_inv a).symm
      _ = rot90Inv (rot90 b) := congrArg rot90Inv h
      _ = b := rot90_left_inv b
  · intro b
    exact ⟨rot90Inv b, rot90_right_inv b⟩

/-- Iterate `rot90` `k` times. -/
def rot90Iter : Nat → Gauss2 → Gauss2
  | 0, z     => z
  | k + 1, z => rot90 (rot90Iter k z)

/-- Exact 4-phase periodicity on the discrete limit cycle (`i^4 = 1`). -/
theorem rot90_period4 (z : Gauss2) :
    rot90Iter 4 z = z := by
  rcases z with ⟨re, im⟩
  simp only [rot90Iter, rot90, Gauss2.mk.injEq]
  exact ⟨by omega, by omega⟩

/-- Amplitude conservation across arbitrarily many oscillation cycles. -/
theorem rot90Iter_normSq_exact (k : Nat) (z : Gauss2) :
    normSq (rot90Iter k z) = normSq z := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [rot90Iter]
      rw [rot90_normSq_exact, ih]

/-- Period-4 shift identity: `rot90Iter (k + 4) z = rot90Iter k z`. -/
theorem rot90Iter_add4 (k : Nat) (z : Gauss2) :
    rot90Iter (k + 4) z = rot90Iter k z := by
  induction k with
  | zero => exact rot90_period4 z
  | succ k ih =>
      have hStep : k + 1 + 4 = (k + 4) + 1 := by omega
      rw [hStep]
      exact congrArg rot90 ih

/-- Exact modulo-4 collapse across arbitrary step count `k`. -/
theorem rot90Iter_mod4 (k : Nat) (z : Gauss2) :
    rot90Iter k z = rot90Iter (k % 4) z := by
  have hk : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  have hmul : ∀ q r : Nat, rot90Iter (4 * q + r) z = rot90Iter r z := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
        have hEq : 4 * (q + 1) + r = (4 * q + r) + 4 := by omega
        rw [hEq, rot90Iter_add4, ih]
  calc rot90Iter k z = rot90Iter (4 * (k / 4) + k % 4) z := congrArg (fun n => rot90Iter n z) hk
    _ = rot90Iter (k % 4) z := hmul (k / 4) (k % 4)

/-- Membership in the discrete annulus `[rMinSq, rMaxSq]`. -/
def InAnnulus (rMinSq rMaxSq : Int) (z : Gauss2) : Prop :=
  rMinSq ≤ normSq z ∧ normSq z ≤ rMaxSq

/-- Abstract discrete limit-cycle update: rotate by 90°, apply perturbation, and restore. -/
def perturbedLimitStep (rot : Gauss2 → Gauss2) (perturb restore : Gauss2 → Gauss2)
    (z : Gauss2) : Gauss2 :=
  restore (perturb (rot z))

/-- Iterate a state map `n` steps. -/
def iterMap {α : Type} (f : α → α) : Nat → α → α
  | 0, x     => x
  | n + 1, x => iterMap f n (f x)

/-- If the radial restorer maps every perturbed annulus point back into `[rMinSq, rMaxSq]`,
    the 2D oscillatory trajectory stays inside the annulus for all `n` steps. -/
theorem annulus_invariant_iter (rMinSq rMaxSq : Int)
    (perturb restore : Gauss2 → Gauss2)
    (hRestore : ∀ z : Gauss2, InAnnulus rMinSq rMaxSq z →
      InAnnulus rMinSq rMaxSq (restore (perturb z)))
    (z0 : Gauss2) (h0 : InAnnulus rMinSq rMaxSq z0) (n : Nat) :
    InAnnulus rMinSq rMaxSq (iterMap (perturbedLimitStep rot90 perturb restore) n z0) := by
  induction n generalizing z0 with
  | zero => exact h0
  | succ n ih =>
      simp only [iterMap, perturbedLimitStep]
      apply ih
      apply hRestore
      unfold InAnnulus at h0 ⊢
      rw [rot90_normSq_exact]
      exact h0

/-- Dominant-axis quadrature phase index in `{0, 1, 2, 3}`:
    `0: +re`, `1: +im`, `2: -re`, `3: -im`. -/
def phaseIdx (z : Gauss2) : Nat :=
  if z.re * z.re ≥ z.im * z.im then
    if z.re ≥ 0 then 0 else 2
  else
    if z.im ≥ 0 then 1 else 3

/-- Canonical 4-phase orbit parameterization `k ↦ rot90Iter k ⟨R, 0⟩`. -/
def phaseOrbit (R : Int) (k : Fin 4) : Gauss2 :=
  rot90Iter k.val ⟨R, 0⟩

/-- Concrete radial clamp-by-sign restorer targeting a 4-phase orbit `(±R, 0), (0, ±R)`. -/
def phaseLockRestore (R : Int) (z : Gauss2) : Gauss2 :=
  if z.re * z.re ≥ z.im * z.im then
    if z.re ≥ 0 then ⟨R, 0⟩ else ⟨-R, 0⟩
  else
    if z.im ≥ 0 then ⟨0, R⟩ else ⟨0, -R⟩

/-- `phaseLockRestore R` always lands strictly on the exact radius-`R` circle (`|z|^2 = R^2`). -/
theorem phaseLockRestore_on_circle (R : Int) (z : Gauss2) :
    normSq (phaseLockRestore R z) = R * R := by
  unfold phaseLockRestore normSq
  by_cases h1 : z.re * z.re ≥ z.im * z.im
  · simp only [h1, ↓reduceIte]
    by_cases h2 : z.re ≥ 0
    · simp only [h2, ↓reduceIte]; omega
    · simp only [h2, ↓reduceIte]
      have hneg : (-R) * (-R) = R * R := Int.neg_mul_neg R R
      omega
  · simp only [h1, ↓reduceIte]
    by_cases h3 : z.im ≥ 0
    · simp only [h3, ↓reduceIte]; omega
    · simp only [h3, ↓reduceIte]
      have hneg : (-R) * (-R) = R * R := Int.neg_mul_neg R R
      omega

/-- `phaseLockRestore R` preserves the dominant-axis quadrature phase index identically. -/
theorem phaseLockRestore_phaseIdx (R : Int) (hR : 0 < R) (z : Gauss2) :
    phaseIdx (phaseLockRestore R z) = phaseIdx z := by
  have hRR : 0 < R * R := Int.mul_pos hR hR
  have hneg : (-R) * (-R) = R * R := Int.neg_mul_neg R R
  unfold phaseLockRestore phaseIdx
  by_cases h1 : z.re * z.re ≥ z.im * z.im
  · simp only [h1, ↓reduceIte]
    by_cases h2 : z.re ≥ 0
    · simp only [h2, ↓reduceIte]
      have hc1 : (0 : Int) * 0 ≤ R * R := by omega
      have hc2 : (0 : Int) ≤ R := by omega
      simp only [ge_iff_le, hc1, hc2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      have hc1 : (0 : Int) * 0 ≤ (-R) * (-R) := by rw [hneg]; omega
      have hc2 : ¬ ((0 : Int) ≤ -R) := by omega
      simp only [ge_iff_le, hc1, hc2, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h3 : z.im ≥ 0
    · simp only [h3, ↓reduceIte]
      have hc1 : ¬ (R * R ≤ (0 : Int) * 0) := by omega
      have hc2 : (0 : Int) ≤ R := by omega
      simp only [ge_iff_le, hc1, hc2, ↓reduceIte]
    · simp only [h3, ↓reduceIte]
      have hc1 : ¬ ((-R) * (-R) ≤ (0 : Int) * 0) := by rw [hneg]; omega
      have hc2 : ¬ ((0 : Int) ≤ -R) := by omega
      simp only [ge_iff_le, hc1, hc2, ↓reduceIte]

/-- Exact phase recovery under dominant-axis bounded perturbation (zero phase lag). -/
theorem phaseLockRestore_zero_lag_pos_re (R dr di : Int)
    (_hR : 0 < R) (hPert : di * di < (R + dr) * (R + dr)) (hSign : 0 ≤ R + dr) :
    phaseLockRestore R ⟨R + dr, di⟩ = ⟨R, 0⟩ := by
  have hCmp : (R + dr) * (R + dr) ≥ di * di := Int.le_of_lt hPert
  unfold phaseLockRestore
  simp only [hCmp, hSign, ↓reduceIte]

/-- Exact phase index on the canonical 4-phase orbit equals `k % 4`. -/
theorem phaseIdx_rot90Iter (R : Int) (hR : 0 < R) (k : Nat) :
    phaseIdx (rot90Iter k ⟨R, 0⟩) = k % 4 := by
  rw [rot90Iter_mod4]
  have hRR : 0 < R * R := Int.mul_pos hR hR
  have hneg : (-R) * (-R) = R * R := Int.neg_mul_neg R R
  match h : k % 4 with
  | 0 =>
      simp only [rot90Iter, phaseIdx]
      have h1 : (0 : Int) * 0 ≤ R * R := by omega
      have h2 : (0 : Int) ≤ R := by omega
      simp only [ge_iff_le, h1, h2, ↓reduceIte]
  | 1 =>
      simp only [rot90Iter, rot90, phaseIdx]
      have h1 : ¬ (R * R ≤ (-0 : Int) * (-0)) := by omega
      have h2 : (0 : Int) ≤ R := by omega
      simp only [ge_iff_le, h1, h2, ↓reduceIte]
  | 2 =>
      simp only [rot90Iter, rot90, phaseIdx]
      have h1 : (-0 : Int) * (-0) ≤ (-R) * (-R) := by rw [hneg]; omega
      have h2 : ¬ ((0 : Int) ≤ -R) := by omega
      simp only [ge_iff_le, h1, h2, ↓reduceIte]
  | 3 =>
      simp only [rot90Iter, rot90, phaseIdx, Int.neg_zero]
      have h1 : ¬ ((-R) * (-R) ≤ (0 : Int) * 0) := by rw [hneg]; omega
      have h2 : ¬ ((0 : Int) ≤ -R) := by omega
      simp only [ge_iff_le, h1, h2, ↓reduceIte]
  | n + 4 =>
      have hlt : k % 4 < 4 := Nat.mod_lt k (by omega)
      omega

/-- 4-phase bijectivity: `phaseIdx` is a left inverse to `phaseOrbit R` on `Fin 4`,
    hence `phaseOrbit R` is injective, maps `{0, 1, 2, 3}` bijectively onto the 4-phase
    limit cycle `{⟨R, 0⟩, ⟨0, R⟩, ⟨-R, 0⟩, ⟨0, -R⟩}`, and `rot90` advances phase mod 4. -/
theorem phaseOrbit_bijective (R : Int) (hR : 0 < R) :
    (∀ i j : Fin 4, phaseOrbit R i = phaseOrbit R j → i = j) ∧
    (∀ z : Gauss2,
      (z = ⟨R, 0⟩ ∨ z = ⟨0, R⟩ ∨ z = ⟨-R, 0⟩ ∨ z = ⟨0, -R⟩) →
      ∃ i : Fin 4, phaseOrbit R i = z ∧ ∀ j : Fin 4, phaseOrbit R j = z → j = i) ∧
    (∀ i : Fin 4, rot90 (phaseOrbit R i) = phaseOrbit R ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) := by
  have hInv : ∀ i : Fin 4, phaseIdx (phaseOrbit R i) = i.val := by
    intro i
    unfold phaseOrbit
    rw [phaseIdx_rot90Iter R hR i.val]
    exact Nat.mod_eq_of_lt i.isLt
  have hInj : ∀ i j : Fin 4, phaseOrbit R i = phaseOrbit R j → i = j := by
    intro i j h
    apply Fin.ext
    calc i.val = phaseIdx (phaseOrbit R i) := (hInv i).symm
      _ = phaseIdx (phaseOrbit R j) := congrArg phaseIdx h
      _ = j.val := hInv j
  refine ⟨hInj, ?_, ?_⟩
  · intro z hz
    rcases hz with rfl | rfl | rfl | rfl
    · refine ⟨⟨0, by omega⟩, rfl, fun j hj => hInj j ⟨0, by omega⟩ hj⟩
    · refine ⟨⟨1, by omega⟩, ?_, fun j hj => hInj j ⟨1, by omega⟩ hj⟩
      simp only [phaseOrbit, rot90Iter, rot90, Int.neg_zero]
    · refine ⟨⟨2, by omega⟩, ?_, fun j hj => hInj j ⟨2, by omega⟩ hj⟩
      simp only [phaseOrbit, rot90Iter, rot90, Int.neg_zero]
    · refine ⟨⟨3, by omega⟩, ?_, fun j hj => hInj j ⟨3, by omega⟩ hj⟩
      simp only [phaseOrbit, rot90Iter, rot90, Int.neg_zero]
  · intro i
    unfold phaseOrbit
    have hStep : rot90 (rot90Iter i.val ⟨R, 0⟩) = rot90Iter (i.val + 1) ⟨R, 0⟩ := rfl
    rw [hStep]
    exact rot90Iter_mod4 (i.val + 1) ⟨R, 0⟩

/-- Constructive separation between 2D quadrature phase tracking and 1D scalar energy:
    all 4 quadrature phases share identical `normSq = R^2`, yet are pairwise distinct
    and cycled in exact order by `rot90` (zero lag). -/
theorem limit_cycle_four_phases_distinct (R : Int) (hR : 0 < R) :
    let p0 : Gauss2 := ⟨R, 0⟩
    let p1 := rot90 p0
    let p2 := rot90 p1
    let p3 := rot90 p2
    (normSq p0 = R * R ∧ normSq p1 = R * R ∧ normSq p2 = R * R ∧ normSq p3 = R * R) ∧
    (p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3) ∧
    rot90 p3 = p0 := by
  dsimp only [rot90, normSq]
  have hneg : (-R) * (-R) = R * R := Int.neg_mul_neg R R
  refine ⟨⟨by omega, by omega, by rw [hneg]; omega, by rw [hneg]; omega⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h; injection h with hr hi; omega
  · intro h; injection h with hr hi; omega
  · intro h; injection h with hr hi; omega
  · intro h; injection h with hr hi; omega
  · intro h; injection h with hr hi; omega
  · intro h; injection h with hr hi; omega
  · simp only [Gauss2.mk.injEq]; exact ⟨by omega, by omega⟩

end Math.GaussLimitCycle
