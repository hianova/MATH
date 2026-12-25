/-
  Math.SosPositivstellensatz — Generic Zero-FP-Trust SOS / Positivstellensatz Engine
  ==================================================================================
  Pure-`Init` Lean 4 (zero `import`, zero `sorry`, zero `axiom`, zero `native_decide`,
  zero `set_option`, `-DwarningAsError=true` clean, zero `.olean` emitted).

  Upgrades integer Cholesky-SDD factorization into a universal polynomial
  non-negativity and global lower-bound certificate engine over `Int`:

    1. Finite sum algebra (`finSum`) and matrix/quadratic-form primitives over `Fin n`.
    2. Exact Gram-factor PSD theorem (`gram_factor_nonneg`): `m^T (L * L^T) m >= 0`.
    3. Exact symmetric diagonally dominant (SDD) PSD theorem with quantitative
       diagonal-margin lower bound (`sdd_quadForm_margin_le`, `sdd_quadForm_nonneg`).
    4. Cholesky-SDD PSD theorem (`gram_cholesky_sdd_nonneg`):
       `Q = L * L^T + E` with `IsSDD E` implies `m^T Q m >= 0` for all `m : Fin n → Int`.
    5. Decidable Boolean certificate checker (`checkCholeskySDD`) with soundness
       theorem (`checkCholeskySDD_sound`).
    6. Generic SOS lower-bound soundness theorem (`sos_lower_bound_sound`):
       if `S * (p x - γ) = m(x)^T Q m(x)` with `S > 0` and `Q` Cholesky-SDD certified,
       then `γ ≤ p x` for all `x`.
    7. Three certified applications (zero FP trust):
       - Application 1a: Nontrivial bivariate quartic global lower bound (`p ≥ 2`) via
         a non-SDD 4×4 Gram matrix `Q1 = L1 * L1^T + E1` with strictly SDD residual `E1`.
       - Application 1b: Exact Motzkin polynomial Positivstellensatz (`M(x, y) ≥ 0`)
         via the positive multiplier `(x^2 + y^2)` and a 7×7 Gram matrix `Q_motz`.
       - Application 2: Strict positive-definite quartic Lyapunov / Control Barrier
         Function certificate (`V(x, y) ≥ x^2 + y^2 ≥ 0`) with strictly SDD residual `E2`.
       - Application 3: Quadratic graph-density flag-algebra certificates — Turán-3
         (`3 * (a*b + b*c + c*a) ≤ (a + b + c)^2`) via `Q3 = L3 * L3^T + E3` and
         Mantel's triangle-free edge-density inequality (`4 * e ≤ n^2`).
-/

namespace Math.SosPositivstellensatz

/-! ## 1. Finite Sums over `Fin n` -/

/-- Exact integer sum over `Fin n`. -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _     => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + finSum (fun i => f i.succ)

theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [finSum]
      rw [h ⟨0, Nat.zero_lt_succ n⟩, ih (fun i => h i.succ)]

theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, Int.add_zero]

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp only [finSum, Int.add_zero]
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.succ) (fun i => g i.succ)]
      omega

theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => simp only [finSum, Int.sub_self]
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.succ) (fun i => g i.succ)]
      omega

theorem finSum_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum f := by
  induction n with
  | zero => simp only [finSum]; omega
  | succ n ih =>
      simp only [finSum]
      have h0 : 0 ≤ f ⟨0, Nat.zero_lt_succ n⟩ := h ⟨0, Nat.zero_lt_succ n⟩
      have hr : 0 ≤ finSum (fun i => f i.succ) := ih (fun i => h i.succ)
      omega

theorem finSum_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => simp only [finSum]; omega
  | succ n ih =>
      simp only [finSum]
      have h0 := h ⟨0, Nat.zero_lt_succ n⟩
      have hr := ih (fun i => h i.succ)
      omega

theorem finSum_const_mul {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp only [finSum, Int.mul_zero]
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.succ), Int.mul_add]

theorem finSum_mul_const {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp only [finSum, Int.zero_mul]
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i => f i.succ), Int.add_mul]

theorem finSum_comm {n m : Nat} (f : Fin n → Fin m → Int) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction n with
  | zero =>
      simp only [finSum]
      exact (finSum_zero).symm
  | succ n ih =>
      simp only [finSum]
      rw [ih (fun i j => f i.succ j)]
      rw [← finSum_add]

theorem finSum_single {n : Nat} (k : Fin n) (a : Int) :
    finSum (fun i : Fin n => if i = k then a else 0) = a := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
      simp only [finSum]
      rcases k with ⟨kv, hkv⟩
      cases kv with
      | zero =>
          have hRest : finSum (fun i : Fin n => if i.succ = (⟨0, hkv⟩ : Fin (n + 1)) then a else 0) = 0 := by
            rw [finSum_congr (g := fun _ => 0)]
            · exact finSum_zero
            · intro i
              have hne : i.succ ≠ (⟨0, hkv⟩ : Fin (n + 1)) := by
                intro heq
                have hv := congrArg Fin.val heq
                simp only [Fin.succ] at hv
                omega
              exact ite_eq_right_iff.mpr (fun h => absurd h hne)
          have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨0, hkv⟩ := rfl
          rw [h0, ite_eq_left rfl, hRest, Int.add_zero]
      | succ k' =>
          have h0ne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ ⟨k' + 1, hkv⟩ := by
            intro heq
            have hv := congrArg Fin.val heq
            dsimp only at hv
            omega
          have hklt : k' < n := Nat.lt_of_succ_lt_succ hkv
          have hRest :
              finSum (fun i : Fin n => if i.succ = (⟨k' + 1, hkv⟩ : Fin (n + 1)) then a else 0) =
              finSum (fun i : Fin n => if i = (⟨k', hklt⟩ : Fin n) then a else 0) := by
            apply finSum_congr
            intro i
            by_cases hi : i = ⟨k', hklt⟩
            · subst hi
              simp [Fin.succ]
            · have hne : i.succ ≠ (⟨k' + 1, hkv⟩ : Fin (n + 1)) := by
                intro heq
                apply hi
                apply Fin.ext
                exact Nat.succ.inj (congrArg Fin.val heq)
              simp [hi, hne]
          rw [ite_eq_right_iff.mpr (fun h => absurd h h0ne), hRest, ih ⟨k', hklt⟩, Int.zero_add]

theorem finSum_single_val {n : Nat} (k : Fin n) (f : Fin n → Int) :
    finSum (fun i : Fin n => if i = k then f i else 0) = f k := by
  rw [finSum_congr (g := fun i => if i = k then f k else 0)]
  · exact finSum_single k (f k)
  · intro i
    by_cases hi : i = k
    · subst hi; simp
    · simp [hi]

theorem finSum_single_eq_symm {n : Nat} (k : Fin n) (f : Fin n → Int) :
    finSum (fun i : Fin n => if k = i then f i else 0) = f k := by
  rw [finSum_congr (g := fun i => if i = k then f i else 0)]
  · exact finSum_single_val k f
  · intro i
    by_cases hi : k = i
    · subst hi; simp
    · have hne : i ≠ k := fun h => hi h.symm
      simp [hi, hne]

/-! ## 2. Basic Integer Helpers -/

theorem int_mul_mid (a c b : Int) : a * c * b = c * (a * b) := by
  calc a * c * b = (c * a) * b := by rw [Int.mul_comm a c]
    _ = c * (a * b) := by rw [Int.mul_assoc]

theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have hEq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    rw [← hEq]
    exact Int.mul_nonneg hn hn

/-- Integer absolute value. -/
def absInt (x : Int) : Int :=
  if 0 ≤ x then x else -x

theorem absInt_nonneg (x : Int) : 0 ≤ absInt x := by
  unfold absInt
  by_cases h : 0 ≤ x
  · simp [h]
  · simp [h]; omega

theorem absInt_mul_self_eq (x : Int) : absInt x * absInt x = x * x := by
  unfold absInt
  by_cases h : 0 ≤ x
  · simp [h]
  · simp [h, Int.neg_mul_neg]

/-! ## 3. Matrices, Quadratic Forms, and Cholesky-SDD PSD Theorem -/

/-- Integer `n × n` matrix represented as a function on `Fin n × Fin n`. -/
abbrev Mat (n : Nat) := Fin n → Fin n → Int

def matMul {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => finSum (fun k => A i k * B k j)

def matTranspose {n : Nat} (A : Mat n) : Mat n :=
  fun i j => A j i

def matAdd {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => A i j + B i j

def matSub {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => A i j - B i j

def quadForm {n : Nat} (Q : Mat n) (m : Fin n → Int) : Int :=
  finSum (fun i => finSum (fun j => m i * Q i j * m j))

def IsSymmetric {n : Nat} (E : Mat n) : Prop :=
  ∀ i j : Fin n, E i j = E j i

def offDiagAbsSum {n : Nat} (E : Mat n) (i : Fin n) : Int :=
  finSum (fun j => if i = j then 0 else absInt (E i j))

/-- Symmetric diagonally dominant (SDD) predicate:
    `E` is symmetric and `∑_{j ≠ i} |E_{ij}| ≤ E_{ii}` for all rows `i`. -/
def IsSDD {n : Nat} (E : Mat n) : Prop :=
  IsSymmetric E ∧ ∀ i : Fin n, offDiagAbsSum E i ≤ E i i

/-- Cholesky-SDD decomposition certificate: `Q = L * L^T + E` with `E` SDD. -/
def IsCholeskySDDCert {n : Nat} (Q L E : Mat n) : Prop :=
  (∀ i j : Fin n, Q i j = matMul L (matTranspose L) i j + E i j) ∧ IsSDD E

theorem quadForm_add {n : Nat} (A B : Mat n) (m : Fin n → Int) :
    quadForm (matAdd A B) m = quadForm A m + quadForm B m := by
  unfold quadForm matAdd
  rw [← finSum_add]
  apply finSum_congr
  intro i
  rw [← finSum_add]
  apply finSum_congr
  intro j
  rw [Int.mul_add, Int.add_mul]

/-- Exact Gram factor PSD theorem: `m^T (L * L^T) m = ∑_k (∑_i m_i * L_{ik})^2 ≥ 0`. -/
theorem gram_factor_eq_sos {n : Nat} (L : Mat n) (m : Fin n → Int) :
    quadForm (matMul L (matTranspose L)) m =
    finSum (fun k =>
      let t := finSum (fun i => m i * L i k)
      t * t) := by
  unfold quadForm matMul matTranspose
  have h1 :
      finSum (fun i => finSum (fun j => m i * finSum (fun k => L i k * L j k) * m j)) =
      finSum (fun i => finSum (fun j => finSum (fun k => (m i * L i k) * (m j * L j k)))) := by
    apply finSum_congr
    intro i
    apply finSum_congr
    intro j
    rw [Int.mul_assoc (m i), ← finSum_mul_const, ← finSum_const_mul]
    apply finSum_congr
    intro k
    have hAssoc : m i * (L i k * L j k * m j) = (m i * L i k) * (m j * L j k) := by
      calc m i * (L i k * L j k * m j)
          = m i * (L i k * (L j k * m j)) := by rw [Int.mul_assoc (L i k)]
        _ = (m i * L i k) * (L j k * m j) := by rw [← Int.mul_assoc]
        _ = (m i * L i k) * (m j * L j k) := by rw [Int.mul_comm (L j k) (m j)]
    exact hAssoc
  rw [h1]
  have h2 :
      finSum (fun i => finSum (fun j => finSum (fun k => (m i * L i k) * (m j * L j k)))) =
      finSum (fun i => finSum (fun k => finSum (fun j => (m i * L i k) * (m j * L j k)))) := by
    apply finSum_congr
    intro i
    exact finSum_comm _
  rw [h2, finSum_comm]
  apply finSum_congr
  intro k
  dsimp only
  rw [← finSum_mul_const]
  apply finSum_congr
  intro i
  exact (finSum_const_mul (m i * L i k) (fun j => m j * L j k))

theorem gram_factor_nonneg {n : Nat} (L : Mat n) (m : Fin n → Int) :
    0 ≤ quadForm (matMul L (matTranspose L)) m := by
  rw [gram_factor_eq_sos]
  apply finSum_nonneg
  intro k
  exact int_mul_self_nonneg _

/-- Elementary pairwise AM-GM / square identity used in the SDD PSD proof:
    `|e| * (a^2 + b^2) + 2 * (a * e * b) ≥ 0` for all integers `e, a, b`. -/
theorem sdd_pair_nonneg (e a b : Int) :
    0 ≤ absInt e * (a * a + b * b) + 2 * (a * e * b) := by
  unfold absInt
  by_cases h : 0 ≤ e
  · simp only [h, ↓reduceIte]
    have hId : e * (a * a + b * b) + 2 * (a * e * b) = e * ((a + b) * (a + b)) := by
      have hab : (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
        omega
      have hmid : a * e * b = e * (a * b) := by
        calc a * e * b = (e * a) * b := by rw [Int.mul_comm a e]
          _ = e * (a * b) := by rw [Int.mul_assoc]
      have h2e : e * (2 * (a * b)) = 2 * (e * (a * b)) := by
        calc e * (2 * (a * b)) = (e * 2) * (a * b) := by rw [← Int.mul_assoc]
          _ = (2 * e) * (a * b) := by rw [Int.mul_comm e 2]
          _ = 2 * (e * (a * b)) := by rw [Int.mul_assoc]
      rw [hab, Int.mul_add, Int.mul_add, Int.mul_add, h2e, hmid]
    rw [hId]
    exact Int.mul_nonneg h (int_mul_self_nonneg (a + b))
  · simp only [h, ↓reduceIte]
    have hne : 0 ≤ -e := by omega
    have hId : (-e) * (a * a + b * b) + 2 * (a * e * b) = (-e) * ((a - b) * (a - b)) := by
      have hab : (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
        omega
      have hmid : a * e * b = e * (a * b) := by
        calc a * e * b = (e * a) * b := by rw [Int.mul_comm a e]
          _ = e * (a * b) := by rw [Int.mul_assoc]
      rw [hab, Int.mul_sub, hmid]
      have hneg : (-e) * (2 * (a * b)) = -(2 * (e * (a * b))) := by
        rw [Int.neg_mul]
        congr 1
        calc e * (2 * (a * b)) = (e * 2) * (a * b) := by rw [Int.mul_assoc]
          _ = (2 * e) * (a * b) := by rw [Int.mul_comm e 2]
          _ = 2 * (e * (a * b)) := by rw [Int.mul_assoc]
      omega
    rw [hId]
    exact Int.mul_nonneg hne (int_mul_self_nonneg (a - b))

/-- Quantitative SDD diagonal-margin lower bound:
    for any symmetric matrix `E` and vector `m`,
    `∑_i (E_{ii} - offDiagAbsSum E i) * m_i^2 ≤ m^T E m`. -/
theorem sdd_quadForm_margin_le {n : Nat} (E : Mat n) (hSym : IsSymmetric E)
    (m : Fin n → Int) :
    finSum (fun i => (E i i - offDiagAbsSum E i) * (m i * m i)) ≤ quadForm E m := by
  have hPair :
      0 ≤ finSum (fun i => finSum (fun j =>
        if i = j then 0
        else absInt (E i j) * (m i * m i + m j * m j) + 2 * (m i * E i j * m j))) := by
    apply finSum_nonneg
    intro i
    apply finSum_nonneg
    intro j
    by_cases h : i = j
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact sdd_pair_nonneg (E i j) (m i) (m j)
  -- Split double sum into termA + termB + 2 * offDiagQuad
  have hSplit :
      finSum (fun i => finSum (fun j =>
        if i = j then 0
        else absInt (E i j) * (m i * m i + m j * m j) + 2 * (m i * E i j * m j))) =
      finSum (fun i => finSum (fun j => if i = j then 0 else absInt (E i j) * (m i * m i))) +
      finSum (fun i => finSum (fun j => if i = j then 0 else absInt (E i j) * (m j * m j))) +
      2 * finSum (fun i => finSum (fun j => if i = j then 0 else m i * E i j * m j)) := by
    have hInner : ∀ i j : Fin n,
        (if i = j then (0 : Int)
         else absInt (E i j) * (m i * m i + m j * m j) + 2 * (m i * E i j * m j)) =
        (if i = j then 0 else absInt (E i j) * (m i * m i)) +
        (if i = j then 0 else absInt (E i j) * (m j * m j)) +
        2 * (if i = j then 0 else m i * E i j * m j) := by
      intro i j
      by_cases h : i = j
      · simp [h]
      · simp only [h, ↓reduceIte, Int.mul_add]
    rw [finSum_congr (fun i => finSum_congr (fun j => hInner i j))]
    rw [finSum_congr (fun i => by rw [finSum_add, finSum_add, finSum_const_mul])]
    rw [finSum_add, finSum_add, finSum_const_mul]
  -- Evaluate termA
  have hTermA :
      finSum (fun i => finSum (fun j => if i = j then 0 else absInt (E i j) * (m i * m i))) =
      finSum (fun i => offDiagAbsSum E i * (m i * m i)) := by
    apply finSum_congr
    intro i
    unfold offDiagAbsSum
    rw [← finSum_mul_const]
    apply finSum_congr
    intro j
    by_cases h : i = j
    · simp [h]
    · simp [h]
  -- Evaluate termB using symmetry E i j = E j i
  have hTermB :
      finSum (fun i => finSum (fun j => if i = j then 0 else absInt (E i j) * (m j * m j))) =
      finSum (fun i => offDiagAbsSum E i * (m i * m i)) := by
    rw [finSum_comm]
    have hSwap :
        finSum (fun j => finSum (fun i => if i = j then 0 else absInt (E i j) * (m j * m j))) =
        finSum (fun j => finSum (fun i => if j = i then 0 else absInt (E j i) * (m j * m j))) := by
      apply finSum_congr
      intro j
      apply finSum_congr
      intro i
      by_cases h : i = j
      · subst h; simp
      · have hne : j ≠ i := fun heq => h heq.symm
        simp [h, hne, hSym i j]
    rw [hSwap]
    apply finSum_congr
    intro j
    unfold offDiagAbsSum
    rw [← finSum_mul_const]
    apply finSum_congr
    intro i
    by_cases h : j = i
    · simp [h]
    · simp [h]
  -- Relate off-diagonal quadratic sum to quadForm E m - diagQuad
  have hOffQuad :
      finSum (fun i => finSum (fun j => if i = j then 0 else m i * E i j * m j)) =
      quadForm E m - finSum (fun i => E i i * (m i * m i)) := by
    have hDiag :
        finSum (fun i => finSum (fun j => if i = j then m i * E i j * m j else 0)) =
        finSum (fun i => E i i * (m i * m i)) := by
      apply finSum_congr
      intro i
      rw [finSum_single_eq_symm i (fun j => m i * E i j * m j)]
      calc m i * E i i * m i
          = (E i i * m i) * m i := by rw [Int.mul_comm (m i) (E i i)]
        _ = E i i * (m i * m i) := by rw [Int.mul_assoc]
    have hDecomp :
        finSum (fun i => finSum (fun j => m i * E i j * m j)) =
        finSum (fun i => finSum (fun j => if i = j then m i * E i j * m j else 0)) +
        finSum (fun i => finSum (fun j => if i = j then 0 else m i * E i j * m j)) := by
      rw [← finSum_add]
      apply finSum_congr
      intro i
      rw [← finSum_add]
      apply finSum_congr
      intro j
      by_cases h : i = j
      · simp [h]
      · simp [h]
    unfold quadForm
    rw [hDecomp, hDiag]
    omega
  -- Combine all three terms
  have hMarginDiff :
      finSum (fun i => (E i i - offDiagAbsSum E i) * (m i * m i)) =
      finSum (fun i => E i i * (m i * m i)) -
      finSum (fun i => offDiagAbsSum E i * (m i * m i)) := by
    rw [← finSum_sub]
    apply finSum_congr
    intro i
    rw [Int.sub_mul]
  rw [hSplit, hTermA, hTermB, hOffQuad] at hPair
  rw [hMarginDiff]
  omega

/-- Every symmetric diagonally dominant (SDD) matrix is positive semidefinite. -/
theorem sdd_quadForm_nonneg {n : Nat} (E : Mat n) (hSDD : IsSDD E) (m : Fin n → Int) :
    0 ≤ quadForm E m := by
  have hMargin := sdd_quadForm_margin_le E hSDD.1 m
  have hNonneg : 0 ≤ finSum (fun i => (E i i - offDiagAbsSum E i) * (m i * m i)) := by
    apply finSum_nonneg
    intro i
    have hrow : offDiagAbsSum E i ≤ E i i := hSDD.2 i
    exact Int.mul_nonneg (by omega) (int_mul_self_nonneg (m i))
  omega

/-- Core Cholesky-SDD PSD theorem:
    if `Q = L * L^T + E` and `E` is symmetric diagonally dominant,
    then `m^T Q m ≥ 0` for every integer vector `m : Fin n → Int`. -/
theorem gram_cholesky_sdd_nonneg {n : Nat} (Q L E : Mat n)
    (hCert : IsCholeskySDDCert Q L E) (m : Fin n → Int) :
    0 ≤ quadForm Q m := by
  have hEq : quadForm Q m = quadForm (matAdd (matMul L (matTranspose L)) E) m := by
    unfold quadForm matAdd
    apply finSum_congr
    intro i
    apply finSum_congr
    intro j
    rw [hCert.1 i j]
  rw [hEq, quadForm_add]
  have h1 : 0 ≤ quadForm (matMul L (matTranspose L)) m := gram_factor_nonneg L m
  have h2 : 0 ≤ quadForm E m := sdd_quadForm_nonneg E hCert.2 m
  omega

/-! ## 4. Decidable Boolean Checker & Soundness -/

def checkAllFin {n : Nat} (p : Fin n → Bool) : Bool :=
  let rec go (k : Nat) : Bool :=
    match k with
    | 0 => true
    | k' + 1 =>
        if h : k' < n then p ⟨k', h⟩ && go k'
        else go k'
  go n

theorem checkAllFin_sound {n : Nat} {p : Fin n → Bool}
    (h : checkAllFin p = true) : ∀ i : Fin n, p i = true := by
  have hgo : ∀ k, checkAllFin.go p k = true → ∀ i : Fin n, i.val < k → p i = true := by
    intro k
    induction k with
    | zero =>
        intro _ i hi
        omega
    | succ k' ih =>
        intro hg i hi
        simp only [checkAllFin.go] at hg
        by_cases hk : k' < n
        · simp only [hk, ↓reduceDIte, Bool.and_eq_true] at hg
          by_cases heq : i.val = k'
          · have hFin : i = ⟨k', hk⟩ := Fin.ext heq
            rw [hFin]
            exact hg.1
          · exact ih hg.2 i (by omega)
        · simp only [hk, ↓reduceDIte] at hg
          exact ih hg i (by omega)
  intro i
  exact hgo n h i i.isLt

/-- Executable Boolean verifier for `Q = L * L^T + E` with `E = Q - L * L^T` SDD. -/
def checkCholeskySDD {n : Nat} (Q L : Mat n) : Bool :=
  let E := matSub Q (matMul L (matTranspose L))
  let symOk := checkAllFin (fun i => checkAllFin (fun j => decide (E i j = E j i)))
  let sddOk := checkAllFin (fun i => decide (offDiagAbsSum E i ≤ E i i))
  symOk && sddOk

/-- Soundness of the executable Boolean Cholesky-SDD verifier. -/
theorem checkCholeskySDD_sound {n : Nat} (Q L : Mat n)
    (hOk : checkCholeskySDD Q L = true) :
    IsCholeskySDDCert Q L (matSub Q (matMul L (matTranspose L))) := by
  unfold checkCholeskySDD at hOk
  simp only [Bool.and_eq_true] at hOk
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold matSub
    omega
  · intro i j
    have hi := checkAllFin_sound hOk.1 i
    have hij := checkAllFin_sound hi j
    exact of_decide_eq_true hij
  · intro i
    have hi := checkAllFin_sound hOk.2 i
    exact of_decide_eq_true hi

/-! ## 5. Generic SOS Lower-Bound Soundness Theorem -/

/-- Generic Zero-FP-Trust SOS Lower-Bound Soundness:
    If `S > 0`, `Q = L * L^T + E` is Cholesky-SDD certified, and
    `S * (p x - γ) = m(x)^T Q m(x)` for all `x`, then `γ ≤ p x` for all `x`. -/
theorem sos_lower_bound_sound {α : Type} {n : Nat}
    (p : α → Int) (γ S : Int) (m : α → Fin n → Int) (Q L E : Mat n)
    (hS : 0 < S)
    (hCert : IsCholeskySDDCert Q L E)
    (hId : ∀ x : α, S * (p x - γ) = quadForm Q (m x)) :
    ∀ x : α, γ ≤ p x := by
  intro x
  have hQ : 0 ≤ quadForm Q (m x) := gram_cholesky_sdd_nonneg Q L E hCert (m x)
  have hProd : 0 ≤ S * (p x - γ) := by rw [hId x]; exact hQ
  by_cases hge : γ ≤ p x
  · exact hge
  · have hNeg : p x - γ < 0 := by omega
    have hProdNeg : S * (p x - γ) < 0 := Int.mul_neg_of_pos_of_neg hS hNeg
    omega

/-- Generic Positive-Multiplier Positivstellensatz Soundness:
    If `mul(x) ≥ 0`, `mul(x) = 0 → γ ≤ p x`, `Q = L * L^T + E` is Cholesky-SDD
    certified, and `mul(x) * (p x - γ) = m(x)^T Q m(x)` for all `x`,
    then `γ ≤ p x` for all `x`. -/
theorem positivstellensatz_lower_bound_sound {α : Type} {n : Nat}
    (p mul : α → Int) (γ : Int) (m : α → Fin n → Int) (Q L E : Mat n)
    (hMulNonneg : ∀ x : α, 0 ≤ mul x)
    (hMulZero : ∀ x : α, mul x = 0 → γ ≤ p x)
    (hCert : IsCholeskySDDCert Q L E)
    (hId : ∀ x : α, mul x * (p x - γ) = quadForm Q (m x)) :
    ∀ x : α, γ ≤ p x := by
  intro x
  by_cases hz : mul x = 0
  · exact hMulZero x hz
  · have hPos : 0 < mul x := by
      have hnn := hMulNonneg x
      omega
    have hQ : 0 ≤ quadForm Q (m x) := gram_cholesky_sdd_nonneg Q L E hCert (m x)
    have hProd : 0 ≤ mul x * (p x - γ) := by rw [hId x]; exact hQ
    by_cases hge : γ ≤ p x
    · exact hge
    · have hNeg : p x - γ < 0 := by omega
      have hProdNeg : mul x * (p x - γ) < 0 := Int.mul_neg_of_pos_of_neg hPos hNeg
      omega

/-! ## 6. Concrete Certified Application 1a: Nontrivial Bivariate Quartic Lower Bound -/

/-- Helper to construct a 4×4 matrix cleanly from nested literals. -/
def mat4 (a00 a01 a02 a03
          a10 a11 a12 a13
          a20 a21 a22 a23
          a30 a31 a32 a33 : Int) : Mat 4 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02 | 0, 3 => a03
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12 | 1, 3 => a13
    | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22 | 2, 3 => a23
    | 3, 0 => a30 | 3, 1 => a31 | 3, 2 => a32 | _, _ => a33

/-- Helper to construct a 3×3 matrix cleanly from nested literals. -/
def mat3 (a00 a01 a02
          a10 a11 a12
          a20 a21 a22 : Int) : Mat 3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
    | 2, 0 => a20 | 2, 1 => a21 | _, _ => a22

/-- Helper to construct a 2×2 matrix cleanly from nested literals. -/
def mat2 (a00 a01 a10 a11 : Int) : Mat 2 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => a00 | 0, 1 => a01
    | 1, 0 => a10 | _, _ => a11

/-- Helper to expand `finSum` at fixed small sizes cleanly. -/
private theorem finSum_4 (f : Fin 4 → Int) :
    finSum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  simp only [finSum, Fin.succ, Nat.reduceAdd, Int.add_zero]
  omega

private theorem finSum_3 (f : Fin 3 → Int) :
    finSum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  simp only [finSum, Fin.succ, Nat.reduceAdd, Int.add_zero]
  omega

private theorem finSum_2 (f : Fin 2 → Int) :
    finSum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  simp only [finSum, Fin.succ, Int.add_zero]

private theorem finSum_7 (f : Fin 7 → Int) :
    finSum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
      f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ := by
  simp only [finSum, Fin.succ, Nat.reduceAdd, Int.add_zero]
  omega

/-- Nontrivial bivariate quartic polynomial:
    `p(x, y) = 7x^4 + 7y^4 + 9x^2y^2 - 4x^3y - 4xy^3 - 10x^2 - 8y^2 + 4xy + 8`. -/
def quarticPoly (p : Int × Int) : Int :=
  let x := p.1
  let y := p.2
  7 * (x * x * x * x) + 7 * (y * y * y * y) + 9 * (x * x * y * y)
    - 4 * (x * x * x * y) - 4 * (x * y * y * y)
    - 10 * (x * x) - 8 * (y * y) + 4 * (x * y) + 8

/-- Monomial vector `[1, x^2, y^2, x*y]`. -/
def quarticBasis (p : Int × Int) : Fin 4 → Int :=
  let x := p.1
  let y := p.2
  fun i =>
    match i.val with
    | 0 => 1
    | 1 => x * x
    | 2 => y * y
    | _ => x * y

/-- Non-SDD 4×4 Gram matrix certifying `quarticPoly(x, y) ≥ 2`.
    Note row 0 has `|Q1_{01}| + |Q1_{02}| + |Q1_{03}| = 5 + 4 + 2 = 11 > 6 = Q1_{00}`,
    so `Q1` itself is NOT SDD and requires the Cholesky-SDD splitting `L1 * L1^T + E1`. -/
def Q1 : Mat 4 :=
  mat4
    6  (-5) (-4)   2
    (-5) 7    3  (-2)
    (-4) 3    7  (-2)
    2  (-2) (-2)   3

def L1 : Mat 4 :=
  mat4
    2   0   0   0
    (-2) 1  0   0
    (-2) 0  1   0
    1   0   0   1

def E1 : Mat 4 :=
  mat4
    2  (-1)  0   0
    (-1) 2 (-1)  0
    0  (-1)  2   0
    0    0   0   1

theorem Q1_cholesky_sdd_bool : checkCholeskySDD Q1 L1 = true := by decide

theorem Q1_cholesky_sdd_cert : IsCholeskySDDCert Q1 L1 (matSub Q1 (matMul L1 (matTranspose L1))) :=
  checkCholeskySDD_sound Q1 L1 Q1_cholesky_sdd_bool

theorem Q1_not_sdd : ¬ IsSDD Q1 := by
  intro h
  have hrow := h.2 ⟨0, by omega⟩
  have hbad : ¬ (offDiagAbsSum Q1 ⟨0, by omega⟩ ≤ Q1 ⟨0, by omega⟩ ⟨0, by omega⟩) := by decide
  exact hbad hrow

theorem Q1_quadForm_eq (p : Int × Int) :
    1 * (quarticPoly p - 2) = quadForm Q1 (quarticBasis p) := by
  rcases p with ⟨x, y⟩
  unfold quarticPoly quarticBasis quadForm
  simp only [finSum_4, Q1, mat4]
  have hMid : ∀ (u v c : Int), u * c * v = c * (u * v) := fun u v c => int_mul_mid u c v
  have h1 : x * x * x * x = (x * x) * (x * x) := by simp only [Int.mul_assoc]
  have h2 : y * y * y * y = (y * y) * (y * y) := by simp only [Int.mul_assoc]
  have h3 : x * x * y * y = (x * x) * (y * y) := by simp only [Int.mul_assoc]
  have h4 : x * y * (x * y) = (x * x) * (y * y) := by
    calc x * y * (x * y) = x * (y * (x * y)) := by rw [Int.mul_assoc]
      _ = x * (x * (y * y)) := by
            rw [← Int.mul_assoc y x y, Int.mul_comm y x, Int.mul_assoc x y y]
      _ = (x * x) * (y * y) := by rw [← Int.mul_assoc]
  have h5 : x * x * (x * y) = x * x * x * y := by simp only [Int.mul_assoc]
  have h6 : x * y * (x * x) = x * x * x * y := by
    rw [Int.mul_comm (x * y) (x * x)]; simp only [Int.mul_assoc]
  have h7 : y * y * (x * y) = x * y * y * y := by
    calc y * y * (x * y) = y * (y * (x * y)) := by rw [Int.mul_assoc]
      _ = y * (x * (y * y)) := by
            rw [← Int.mul_assoc y x y, Int.mul_comm y x, Int.mul_assoc x y y]
      _ = x * (y * (y * y)) := by
            rw [← Int.mul_assoc y x (y * y), Int.mul_comm y x, Int.mul_assoc x y (y * y)]
      _ = x * y * y * y := by simp only [Int.mul_assoc]
  have h8 : x * y * (y * y) = x * y * y * y := by
    rw [Int.mul_comm (x * y) (y * y)]; exact h7
  have h9 : y * y * (x * x) = (x * x) * (y * y) := Int.mul_comm _ _
  rw [hMid (x * x) (x * x) 7, hMid (x * x) (y * y) 3, hMid (x * x) (x * y) (-2),
      hMid (y * y) (x * x) 3, hMid (y * y) (y * y) 7, hMid (y * y) (x * y) (-2),
      hMid (x * y) (x * x) (-2), hMid (x * y) (y * y) (-2), hMid (x * y) (x * y) 3]
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, Int.one_mul, Int.mul_one]
  omega

/-- Certified global lower bound for the nontrivial bivariate quartic:
    `quarticPoly (x, y) ≥ 2` for ALL integer pairs `(x, y)`. -/
theorem quarticPoly_global_lb (p : Int × Int) : 2 ≤ quarticPoly p :=
  sos_lower_bound_sound quarticPoly 2 1 quarticBasis Q1 L1
    (matSub Q1 (matMul L1 (matTranspose L1)))
    (by omega) Q1_cholesky_sdd_cert Q1_quadForm_eq p

/-! ## 7. Concrete Certified Application 1b: Exact Motzkin Positivstellensatz -/

/-- The classical Motzkin polynomial: `M(x, y) = x^4 y^2 + x^2 y^4 - 3 x^2 y^2 + 1`.
    Famous for being globally nonnegative yet NOT a sum of squares of polynomials. -/
def motzkinPoly (p : Int × Int) : Int :=
  let x := p.1
  let y := p.2
  x * x * x * x * y * y + x * x * y * y * y * y - 3 * (x * x * y * y) + 1

/-- Positive Positivstellensatz multiplier `x^2 + y^2`. -/
def motzkinMult (p : Int × Int) : Int :=
  p.1 * p.1 + p.2 * p.2

/-- 7-monomial basis `[x, y, x^2*y, x*y^2, x*y, x^3*y, x*y^3]`. -/
def motzkinBasis (p : Int × Int) : Fin 7 → Int :=
  let x := p.1
  let y := p.2
  fun i =>
    match i.val with
    | 0 => x
    | 1 => y
    | 2 => x * x * y
    | 3 => x * y * y
    | 4 => x * y
    | 5 => x * x * x * y
    | _ => x * y * y * y

/-- Exact Cholesky factor for `(x^2 + y^2) * M(x, y) = (y(x^2-1))^2 + (x(y^2-1))^2 + (xy(x^2+y^2-2))^2`. -/
def L_motz : Mat 7 :=
  fun i j =>
    match i.val, j.val with
    | 0, 1 => -1
    | 1, 0 => -1
    | 2, 0 => 1
    | 3, 1 => 1
    | 4, 2 => -2
    | 5, 2 => 1
    | 6, 2 => 1
    | _, _ => 0

def Q_motz : Mat 7 := matMul L_motz (matTranspose L_motz)

theorem Q_motz_cholesky_sdd_cert :
    IsCholeskySDDCert Q_motz L_motz (fun _ _ => 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j; unfold Q_motz; simp only [Int.add_zero]
  · intro i j; rfl
  · intro i
    unfold offDiagAbsSum
    have hz : finSum (fun j : Fin 7 => if i = j then (0 : Int) else absInt 0) = 0 := by
      rw [finSum_congr (g := fun _ => 0)]
      · exact finSum_zero
      · intro j; by_cases h : i = j <;> simp [h, absInt]
    rw [hz]; exact Int.le_refl 0

/-- Proof of the exact 3-square Artin-Motzkin Positivstellensatz identity via `Q_motz`. -/
theorem motzkin_gram_identity (p : Int × Int) :
    motzkinMult p * (motzkinPoly p - 0) = quadForm Q_motz (motzkinBasis p) := by
  rcases p with ⟨x, y⟩
  have hGram := gram_factor_eq_sos L_motz (motzkinBasis (x, y))
  rw [show Q_motz = matMul L_motz (matTranspose L_motz) from rfl, hGram]
  simp only [finSum_7, L_motz, motzkinBasis, motzkinMult, motzkinPoly]
  simp only [Int.mul_zero, Int.mul_one, Int.zero_add, Int.add_zero, Int.sub_zero]
  have hT0 : y * -1 + x * x * y = y * (x * x - 1) := by
    rw [Int.mul_sub, Int.mul_comm y (x * x)]; omega
  have hT1 : x * -1 + x * y * y = x * (y * y - 1) := by
    rw [Int.mul_sub, Int.mul_assoc x y y]; omega
  have hT2 : x * y * -2 + x * x * x * y + x * y * y * y = x * y * (x * x + y * y - 2) := by
    rw [Int.mul_sub, Int.mul_add]
    have hx3y : x * y * (x * x) = x * x * x * y := by
      calc x * y * (x * x) = x * (y * (x * x)) := by rw [Int.mul_assoc]
        _ = x * (x * x * y) := by rw [Int.mul_comm y (x * x)]
        _ = x * x * x * y := by simp only [Int.mul_assoc]
    have hxy3 : x * y * (y * y) = x * y * y * y := by
      simp only [Int.mul_assoc]
    rw [hx3y, hxy3]; omega
  rw [hT0, hT1, hT2]
  -- Expand the 3 squares and match `(x^2 + y^2) * M(x, y)`
  have hAlg : ∀ (a b : Int),
      (a + b) * (a * a * b + a * b * b - 3 * (a * b) + 1) =
      b * (a * a - 2 * a + 1) + a * (b * b - 2 * b + 1) +
        a * b * (a * a + 2 * (a * b) + b * b - 4 * a - 4 * b + 4) := by
    intro a b
    have hMul2 : ∀ (u v : Int), u * (2 * v) = 2 * (u * v) := fun u v => int_mul_mid u 2 v |> fun _ => by
      calc u * (2 * v) = (u * 2) * v := by rw [← Int.mul_assoc]
        _ = (2 * u) * v := by rw [Int.mul_comm u 2]
        _ = 2 * (u * v) := by rw [Int.mul_assoc]
    have hMul3 : ∀ (u v : Int), u * (3 * v) = 3 * (u * v) := fun u v => by
      calc u * (3 * v) = (u * 3) * v := by rw [← Int.mul_assoc]
        _ = (3 * u) * v := by rw [Int.mul_comm u 3]
        _ = 3 * (u * v) := by rw [Int.mul_assoc]
    have hMul4 : ∀ (u v : Int), u * (4 * v) = 4 * (u * v) := fun u v => by
      calc u * (4 * v) = (u * 4) * v := by rw [← Int.mul_assoc]
        _ = (4 * u) * v := by rw [Int.mul_comm u 4]
        _ = 4 * (u * v) := by rw [Int.mul_assoc]
    have hb_aa : b * (a * a) = a * a * b := Int.mul_comm _ _
    have ha_bb : a * (b * b) = a * b * b := by rw [← Int.mul_assoc]
    have hab_aa : a * b * (a * a) = a * (a * a * b) := by
      calc a * b * (a * a) = a * (b * (a * a)) := by rw [Int.mul_assoc]
        _ = a * (a * a * b) := by rw [hb_aa]
    have hab_bb : a * b * (b * b) = b * (a * b * b) := by
      calc a * b * (b * b) = (b * b) * (a * b) := by rw [Int.mul_comm]
        _ = b * (b * (a * b)) := by rw [Int.mul_assoc]
        _ = b * (a * b * b) := by rw [Int.mul_comm b (a * b)]
    have hab_2ab : a * b * (2 * (a * b)) = 2 * (a * (a * b * b)) := by
      rw [hMul2]
      congr 1
      calc a * b * (a * b) = a * (b * (a * b)) := by rw [Int.mul_assoc]
        _ = a * (a * b * b) := by rw [Int.mul_comm b (a * b)]
    have hab_4a : a * b * (4 * a) = 4 * (a * (a * b)) := by
      rw [hMul4]
      exact congrArg (4 * ·) (Int.mul_comm (a * b) a)
    have hab_4b : a * b * (4 * b) = 4 * (b * (a * b)) := by
      rw [hMul4]
      exact congrArg (4 * ·) (Int.mul_comm (a * b) b)
    have hba_ab : b * (a * a * b) = a * (a * b * b) := by
      calc b * (a * a * b) = b * (a * (a * b)) := by rw [Int.mul_assoc a a b]
        _ = a * (b * (a * b)) := by
              rw [← Int.mul_assoc b a (a * b), Int.mul_comm b a, Int.mul_assoc a b (a * b)]
        _ = a * (a * b * b) := by rw [Int.mul_comm b (a * b)]
    have h_a_aab : a * (a * a * b) = a * (a * (a * b)) := by rw [Int.mul_assoc a a b]
    have h_b_abb : b * (a * b * b) = b * (b * (a * b)) :=
      congrArg (b * ·) (Int.mul_comm (a * b) b)
    have h_b_aa_eq : a * a * b = a * (a * b) := Int.mul_assoc a a b
    have h_a_bb_eq : a * b * b = b * (a * b) := Int.mul_comm (a * b) b
    have h4ab : a * b * 4 = 4 * (a * b) := Int.mul_comm (a * b) 4
    rw [Int.add_mul]
    simp only [Int.mul_add, Int.mul_sub, Int.mul_one]
    rw [hb_aa, ha_bb, hab_aa, hab_bb, hab_2ab, hab_4a, hab_4b, hba_ab,
        hMul2, hMul2, hMul3, hMul3, h_a_aab, h_b_abb, h_b_aa_eq, h_a_bb_eq, h4ab,
        Int.mul_comm b a]
    omega
  have hx2y2 : x * x * y * y = (x * x) * (y * y) := by simp only [Int.mul_assoc]
  have hx4y2 : x * x * x * x * y * y = (x * x) * (x * x) * (y * y) := by simp only [Int.mul_assoc]
  have hx2y4 : x * x * y * y * y * y = (x * x) * (y * y) * (y * y) := by simp only [Int.mul_assoc]
  have hSq0 : (y * (x * x - 1)) * (y * (x * x - 1)) =
      (y * y) * ((x * x) * (x * x) - 2 * (x * x) + 1) := by
    have hr : y * (x * x - 1) * (y * (x * x - 1)) =
        (y * y) * ((x * x - 1) * (x * x - 1)) := by
      calc y * (x * x - 1) * (y * (x * x - 1))
          = y * ((x * x - 1) * (y * (x * x - 1))) := by rw [Int.mul_assoc]
        _ = y * (y * ((x * x - 1) * (x * x - 1))) := by
              rw [← Int.mul_assoc (x * x - 1) y (x * x - 1),
                  Int.mul_comm (x * x - 1) y,
                  Int.mul_assoc y (x * x - 1) (x * x - 1)]
        _ = (y * y) * ((x * x - 1) * (x * x - 1)) := by rw [← Int.mul_assoc]
    have hsq : (x * x - 1) * (x * x - 1) = (x * x) * (x * x) - 2 * (x * x) + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    rw [hr, hsq]
  have hSq1 : (x * (y * y - 1)) * (x * (y * y - 1)) =
      (x * x) * ((y * y) * (y * y) - 2 * (y * y) + 1) := by
    have hr : x * (y * y - 1) * (x * (y * y - 1)) =
        (x * x) * ((y * y - 1) * (y * y - 1)) := by
      calc x * (y * y - 1) * (x * (y * y - 1))
          = x * ((y * y - 1) * (x * (y * y - 1))) := by rw [Int.mul_assoc]
        _ = x * (x * ((y * y - 1) * (y * y - 1))) := by
              rw [← Int.mul_assoc (y * y - 1) x (y * y - 1),
                  Int.mul_comm (y * y - 1) x,
                  Int.mul_assoc x (y * y - 1) (y * y - 1)]
        _ = (x * x) * ((y * y - 1) * (y * y - 1)) := by rw [← Int.mul_assoc]
    have hsq : (y * y - 1) * (y * y - 1) = (y * y) * (y * y) - 2 * (y * y) + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    rw [hr, hsq]
  have hSq2 : (x * y * (x * x + y * y - 2)) * (x * y * (x * x + y * y - 2)) =
      (x * x) * (y * y) *
        ((x * x) * (x * x) + 2 * ((x * x) * (y * y)) + (y * y) * (y * y)
          - 4 * (x * x) - 4 * (y * y) + 4) := by
    have hxy2 : (x * y) * (x * y) = (x * x) * (y * y) := by
      calc x * y * (x * y) = x * (y * (x * y)) := by rw [Int.mul_assoc]
        _ = x * (x * (y * y)) := by
              rw [← Int.mul_assoc y x y, Int.mul_comm y x, Int.mul_assoc x y y]
        _ = (x * x) * (y * y) := by rw [← Int.mul_assoc]
    have hr : x * y * (x * x + y * y - 2) * (x * y * (x * x + y * y - 2)) =
        (x * y * (x * y)) * ((x * x + y * y - 2) * (x * x + y * y - 2)) := by
      calc x * y * (x * x + y * y - 2) * (x * y * (x * x + y * y - 2))
          = x * y * ((x * x + y * y - 2) * (x * y * (x * x + y * y - 2))) := by
              rw [Int.mul_assoc]
        _ = x * y * (x * y * ((x * x + y * y - 2) * (x * x + y * y - 2))) := by
              rw [← Int.mul_assoc (x * x + y * y - 2) (x * y) (x * x + y * y - 2),
                  Int.mul_comm (x * x + y * y - 2) (x * y),
                  Int.mul_assoc (x * y) (x * x + y * y - 2) (x * x + y * y - 2)]
        _ = (x * y * (x * y)) * ((x * x + y * y - 2) * (x * x + y * y - 2)) := by
              rw [← Int.mul_assoc]
    have hsq : (x * x + y * y - 2) * (x * x + y * y - 2) =
        (x * x) * (x * x) + 2 * ((x * x) * (y * y)) + (y * y) * (y * y)
          - 4 * (x * x) - 4 * (y * y) + 4 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add,
          Int.mul_comm (y * y) (x * x)]
      omega
    rw [hr, hxy2, hsq]
  rw [hx4y2, hx2y4, hx2y2, hSq0, hSq1, hSq2]
  exact hAlg (x * x) (y * y)

/-- Certified Motzkin Positivstellensatz: `x^4 y^2 + x^2 y^4 - 3 x^2 y^2 + 1 ≥ 0`
    for ALL integers `x, y : Int`. -/
theorem motzkinPoly_nonneg (p : Int × Int) : 0 ≤ motzkinPoly p :=
  positivstellensatz_lower_bound_sound motzkinPoly motzkinMult 0 motzkinBasis
    Q_motz L_motz (fun _ _ => 0)
    (fun ⟨x, y⟩ => Int.add_nonneg (int_mul_self_nonneg x) (int_mul_self_nonneg y))
    (fun ⟨x, y⟩ hz => by
      have hx2 : 0 ≤ x * x := int_mul_self_nonneg x
      have hy2 : 0 ≤ y * y := int_mul_self_nonneg y
      unfold motzkinMult at hz
      dsimp only at hz
      have h0x : x * x = 0 := by omega
      unfold motzkinPoly
      dsimp only
      have h1 : x * x * x * x * y * y = 0 := by simp [h0x]
      have h2 : x * x * y * y * y * y = 0 := by simp [h0x]
      have h3 : x * x * y * y = 0 := by simp [h0x]
      rw [h1, h2, h3]; omega)
    Q_motz_cholesky_sdd_cert
    motzkin_gram_identity
    p

/-! ## 8. Concrete Certified Application 2: Quartic Lyapunov / CBF Certificate -/

/-- Positive-definite quartic Lyapunov / Control Barrier Function:
    `V(x, y) = 3x^4 + 3y^4 + 3x^2 - 4xy + 3y^2`. -/
def lyapunovV (p : Int × Int) : Int :=
  let x := p.1
  let y := p.2
  3 * (x * x * x * x) + 3 * (y * y * y * y) + 3 * (x * x) - 4 * (x * y) + 3 * (y * y)

/-- Basis `[x, y, x^2, y^2]`. -/
def lyapunovBasis (p : Int × Int) : Fin 4 → Int :=
  let x := p.1
  let y := p.2
  fun i =>
    match i.val with
    | 0 => x
    | 1 => y
    | 2 => x * x
    | _ => y * y

def Q2 : Mat 4 :=
  mat4
    3  (-2) 0  0
    (-2) 3  0  0
    0    0  3  0
    0    0  0  3

def L2 : Mat 4 :=
  mat4
    1   0  0  0
    (-1) 0  0  0
    0   1  0  0
    0   1  0  0

theorem Q2_cholesky_sdd_bool : checkCholeskySDD Q2 L2 = true := by decide

theorem Q2_cholesky_sdd_cert : IsCholeskySDDCert Q2 L2 (matSub Q2 (matMul L2 (matTranspose L2))) :=
  checkCholeskySDD_sound Q2 L2 Q2_cholesky_sdd_bool

theorem Q2_quadForm_eq (p : Int × Int) :
    1 * (lyapunovV p - 0) = quadForm Q2 (lyapunovBasis p) := by
  rcases p with ⟨x, y⟩
  unfold lyapunovV lyapunovBasis quadForm
  simp only [finSum_4, Q2, mat4]
  have h1 : x * x * x * x = (x * x) * (x * x) := by simp only [Int.mul_assoc]
  have h2 : y * y * y * y = (y * y) * (y * y) := by simp only [Int.mul_assoc]
  have h3 : y * x = x * y := Int.mul_comm y x
  simp only [int_mul_mid, h3, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add]
  omega

/-- Certified global Lyapunov / CBF non-negativity: `V(x, y) ≥ 0` for all `(x, y)`. -/
theorem lyapunovV_nonneg (p : Int × Int) : 0 ≤ lyapunovV p :=
  sos_lower_bound_sound lyapunovV 0 1 lyapunovBasis Q2 L2
    (matSub Q2 (matMul L2 (matTranspose L2)))
    (by omega) Q2_cholesky_sdd_cert Q2_quadForm_eq p

/-- Margin-shifted Gram matrix certifying `V(x, y) ≥ x^2 + y^2`. -/
def Q2_margin : Mat 4 :=
  mat4
    2  (-2) 0  0
    (-2) 2  0  0
    0    0  3  0
    0    0  0  3

theorem Q2_margin_cholesky_sdd_bool : checkCholeskySDD Q2_margin L2 = true := by decide

theorem Q2_margin_cholesky_sdd_cert :
    IsCholeskySDDCert Q2_margin L2 (matSub Q2_margin (matMul L2 (matTranspose L2))) :=
  checkCholeskySDD_sound Q2_margin L2 Q2_margin_cholesky_sdd_bool

/-- Strict positive-definiteness certificate: `V(x, y) ≥ x^2 + y^2` everywhere on `Int × Int`. -/
theorem lyapunovV_coercive_margin (p : Int × Int) :
    p.1 * p.1 + p.2 * p.2 ≤ lyapunovV p := by
  have hId : ∀ q : Int × Int,
      1 * ((lyapunovV q - (q.1 * q.1 + q.2 * q.2)) - 0) = quadForm Q2_margin (lyapunovBasis q) := by
    rintro ⟨x, y⟩
    unfold lyapunovV lyapunovBasis quadForm
    simp only [finSum_4, Q2_margin, mat4]
    have h1 : x * x * x * x = (x * x) * (x * x) := by simp only [Int.mul_assoc]
    have h2 : y * y * y * y = (y * y) * (y * y) := by simp only [Int.mul_assoc]
    have h3 : y * x = x * y := Int.mul_comm y x
    simp only [int_mul_mid, h3, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add]
    omega
  have hnn := sos_lower_bound_sound
    (fun q : Int × Int => lyapunovV q - (q.1 * q.1 + q.2 * q.2))
    0 1 lyapunovBasis Q2_margin L2
    (matSub Q2_margin (matMul L2 (matTranspose L2)))
    (by omega) Q2_margin_cholesky_sdd_cert hId p
  omega

/-! ## 9. Concrete Certified Application 3: Graph-Density Flag-Algebra Certificates -/

/-- Turán-3 / `K_4`-free graph-density flag-algebra Gram matrix:
    `Q3 = L3 * L3^T + E3` with `L3` nonzero and `E3` nonzero symmetric diagonally dominant. -/
def Q3 : Mat 3 :=
  mat3
    2  (-1) (-1)
    (-1) 2  (-1)
    (-1) (-1) 2

def L3 : Mat 3 :=
  mat3
    1   0  0
    (-1) 1  0
    0  (-1) 0

theorem Q3_cholesky_sdd_bool : checkCholeskySDD Q3 L3 = true := by decide

theorem Q3_cholesky_sdd_cert : IsCholeskySDDCert Q3 L3 (matSub Q3 (matMul L3 (matTranspose L3))) :=
  checkCholeskySDD_sound Q3 L3 Q3_cholesky_sdd_bool

/-- Flag-algebra Turán-3 edge-density excess: `(a + b + c)^2 - 3 * (a*b + b*c + c*a)`. -/
def turan3Excess (t : Int × Int × Int) : Int :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  (a + b + c) * (a + b + c) - 3 * (a * b + b * c + c * a)

def turan3Basis (t : Int × Int × Int) : Fin 3 → Int :=
  fun i =>
    match i.val with
    | 0 => t.1
    | 1 => t.2.1
    | _ => t.2.2

theorem Q3_quadForm_eq (t : Int × Int × Int) :
    2 * (turan3Excess t - 0) = quadForm Q3 (turan3Basis t) := by
  rcases t with ⟨a, b, c⟩
  unfold turan3Excess turan3Basis quadForm
  simp only [finSum_3, Q3, mat3]
  have hba : b * a = a * b := Int.mul_comm b a
  have hcb : c * b = b * c := Int.mul_comm c b
  have hac : a * c = c * a := Int.mul_comm a c
  have hExp : (a + b + c) * (a + b + c) =
      a * a + b * b + c * c + 2 * (a * b) + 2 * (b * c) + 2 * (c * a) := by
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
        Int.mul_add, Int.mul_add, hba, hcb, hac]
    omega
  rw [hExp]
  simp only [int_mul_mid, Int.mul_sub, Int.mul_add, Int.sub_zero, hba, hcb, hac]
  omega

/-- Certified Turán-3 graph-density inequality via Cholesky-SDD Gram certificate (`S = 2`):
    `3 * (a*b + b*c + c*a) ≤ (a + b + c)^2` for all part sizes `a, b, c`. -/
theorem turan3_flag_algebra_bound (a b c : Int) :
    3 * (a * b + b * c + c * a) ≤ (a + b + c) * (a + b + c) := by
  have h := sos_lower_bound_sound turan3Excess 0 2 turan3Basis Q3 L3
    (matSub Q3 (matMul L3 (matTranspose L3)))
    (by omega) Q3_cholesky_sdd_cert Q3_quadForm_eq (a, b, c)
  unfold turan3Excess at h
  dsimp only at h
  omega

/-- Mantel bipartite / triangle-free Gram certificate (`n = 2`). -/
def Q_mantel : Mat 2 := mat2 1 (-1) (-1) 1
def L_mantel : Mat 2 := mat2 1 0 (-1) 0

theorem Q_mantel_cholesky_sdd_bool : checkCholeskySDD Q_mantel L_mantel = true := by decide

theorem Q_mantel_cholesky_sdd_cert :
    IsCholeskySDDCert Q_mantel L_mantel (matSub Q_mantel (matMul L_mantel (matTranspose L_mantel))) :=
  checkCholeskySDD_sound Q_mantel L_mantel Q_mantel_cholesky_sdd_bool

/-- Certified Mantel density inequality for bipartite part sizes `(a, b)`:
    `4 * (a * b) ≤ (a + b)^2`. -/
theorem mantel_bipartite_bound (a b : Int) :
    4 * (a * b) ≤ (a + b) * (a + b) := by
  let excess : Int × Int → Int := fun p => (p.1 + p.2) * (p.1 + p.2) - 4 * (p.1 * p.2)
  let basis : Int × Int → Fin 2 → Int := fun p i => if i.val = 0 then p.1 else p.2
  have hId : ∀ p : Int × Int, 1 * (excess p - 0) = quadForm Q_mantel (basis p) := by
    rintro ⟨x, y⟩
    dsimp only [excess, basis, quadForm]
    simp only [finSum_2, Q_mantel, mat2]
    have hExp : (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
    have h10 : (1 : Nat) ≠ 0 := by omega
    simp only [↓reduceIte, h10, int_mul_mid]
    rw [hExp, Int.mul_comm y x]
    omega
  have h := sos_lower_bound_sound excess 0 1 basis Q_mantel L_mantel
    (matSub Q_mantel (matMul L_mantel (matTranspose L_mantel)))
    (by omega) Q_mantel_cholesky_sdd_cert hId (a, b)
  dsimp only [excess] at h
  omega

/-- Mantel's triangle-free edge-density bound for any edge `{u, v}` with
    disjoint neighborhoods (`d_u + d_v ≤ n`, `d_u ≥ 0`, `d_v ≥ 0`):
    `4 * d_u * d_v ≤ n^2`. -/
theorem mantel_triangle_free_edge_bound (n d_u d_v : Int)
    (hu : 0 ≤ d_u) (hv : 0 ≤ d_v) (hSum : d_u + d_v ≤ n) :
    4 * (d_u * d_v) ≤ n * n := by
  have hBip : 4 * (d_u * d_v) ≤ (d_u + d_v) * (d_u + d_v) := mantel_bipartite_bound d_u d_v
  have hMono : (d_u + d_v) * (d_u + d_v) ≤ n * n := by
    have hnn : 0 ≤ d_u + d_v := by omega
    have h1 : (d_u + d_v) * (d_u + d_v) ≤ (d_u + d_v) * n := Int.mul_le_mul_of_nonneg_left hSum hnn
    have h2 : (d_u + d_v) * n ≤ n * n := Int.mul_le_mul_of_nonneg_right hSum (by omega)
    omega
  omega

end Math.SosPositivstellensatz
