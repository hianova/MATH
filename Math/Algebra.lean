/-
  Math.Algebra — Layer 0 First-Principles Foundations (from `1 + 1 = 2` to Unimodular GL_2(Z))
  =============================================================================================
  Pure Lean 4 formalization (`Init` only, zero `import Mathlib`, zero `sorryAx`).
  Proves elementary Peano addition, quadratic parity mod 2, exact 2x2 determinant invariants
  under transpose, multiplication, and elementary row operations over Z, unimodular adjugate
  inverses in SL_2(Z), and Bezout coprimality soundness.
-/
namespace Math.Algebra

/-- 1. Base axiom check: Peano arithmetic grounding from `1 + 1 = 2`. -/
theorem one_plus_one_eq_two : (1 : Nat) + 1 = 2 := by
  decide

/-- Exact 2x2 integer matrix over Z. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving Repr, DecidableEq, Inhabited

/-- 2x2 identity matrix. -/
def id2 : Mat2 :=
  { a := 1, b := 0, c := 0, d := 1 }

/-- Exact determinant of a 2x2 integer matrix. -/
def det2 (m : Mat2) : Int :=
  m.a * m.d - m.b * m.c

/-- Transpose of a 2x2 integer matrix. -/
def transpose2 (m : Mat2) : Mat2 :=
  { a := m.a, b := m.c, c := m.b, d := m.d }

/-- Matrix product of two 2x2 integer matrices. -/
def mul2 (x y : Mat2) : Mat2 :=
  { a := x.a * y.a + x.b * y.c
  , b := x.a * y.b + x.b * y.d
  , c := x.c * y.a + x.d * y.c
  , d := x.c * y.b + x.d * y.d }

/-- Elementary row swap operation over Z. -/
def rowSwap2 (m : Mat2) : Mat2 :=
  { a := m.c, b := m.d, c := m.a, d := m.b }

/-- Elementary unimodular shear: add `k * row1` to `row2`. -/
def rowAdd2 (m : Mat2) (k : Int) : Mat2 :=
  { a := m.a, b := m.b, c := m.c + k * m.a, d := m.d + k * m.b }

/-- Exact classical adjugate matrix over Z (`m * adj2 m = det2 m * I`). -/
def adj2 (m : Mat2) : Mat2 :=
  { a := m.d, b := -m.b, c := -m.c, d := m.a }

/-- 2. Squares over Z only take residues `0` or `1` modulo 2. -/
theorem int_sq_mod2_eq (x : Int) : (x * x) % 2 = 0 ∨ (x * x) % 2 = 1 := by
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with he | ho
  · left
    have hk : ∃ k : Int, x = 2 * k := ⟨x / 2, by omega⟩
    obtain ⟨k, rfl⟩ := hk
    have hmul : (2 * k) * (2 * k) = 2 * (2 * (k * k)) := by
      rw [Int.mul_assoc, Int.mul_left_comm k 2 k, ← Int.mul_assoc 2 2 (k * k)]
    omega
  · right
    have hk : ∃ k : Int, x = 2 * k + 1 := ⟨x / 2, by omega⟩
    obtain ⟨k, rfl⟩ := hk
    have hmul : (2 * k + 1) * (2 * k + 1) = 2 * (2 * (k * k) + 2 * k) + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hkk : (2 * k) * (2 * k) = 2 * (2 * (k * k)) := by
        rw [Int.mul_assoc, Int.mul_left_comm k 2 k, ← Int.mul_assoc]
      omega
    omega

/-- 3. Identity matrix has determinant 1. -/
theorem det2_id : det2 id2 = 1 := by
  decide

/-- 4. Determinant is invariant under matrix transposition. -/
theorem det2_transpose (m : Mat2) : det2 (transpose2 m) = det2 m := by
  unfold det2 transpose2
  dsimp only
  rw [Int.mul_comm m.c m.b]

/-- 5. Determinant is strictly multiplicative over Z. -/
theorem det2_mul (x y : Mat2) : det2 (mul2 x y) = det2 x * det2 y := by
  unfold det2 mul2
  dsimp only
  simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.sub_mul]
  have h1 : x.a * y.a * (x.c * y.b) = x.a * y.b * (x.c * y.a) := by
    rw [Int.mul_assoc x.a y.a (x.c * y.b), Int.mul_left_comm y.a x.c y.b]
    rw [← Int.mul_assoc x.a x.c (y.a * y.b), Int.mul_comm y.a y.b]
    rw [Int.mul_assoc x.a x.c (y.b * y.a), Int.mul_left_comm x.c y.b y.a]
    rw [← Int.mul_assoc x.a y.b (x.c * y.a)]
  have h2 : x.b * y.c * (x.d * y.d) = x.b * y.d * (x.d * y.c) := by
    rw [Int.mul_assoc x.b y.c (x.d * y.d), Int.mul_left_comm y.c x.d y.d]
    rw [← Int.mul_assoc x.b x.d (y.c * y.d), Int.mul_comm y.c y.d]
    rw [Int.mul_assoc x.b x.d (y.d * y.c), Int.mul_left_comm x.d y.d y.c]
    rw [← Int.mul_assoc x.b y.d (x.d * y.c)]
  have h3 : x.a * y.a * (x.d * y.d) = x.a * x.d * (y.a * y.d) := by
    rw [Int.mul_assoc x.a y.a (x.d * y.d), Int.mul_left_comm y.a x.d y.d, ← Int.mul_assoc]
  have h4 : x.b * y.c * (x.c * y.b) = x.b * x.c * (y.b * y.c) := by
    rw [Int.mul_assoc x.b y.c (x.c * y.b), Int.mul_left_comm y.c x.c y.b, Int.mul_comm y.c y.b, ← Int.mul_assoc]
  have h5 : x.a * y.b * (x.d * y.c) = x.a * x.d * (y.b * y.c) := by
    rw [Int.mul_assoc x.a y.b (x.d * y.c), Int.mul_left_comm y.b x.d y.c, ← Int.mul_assoc]
  have h6 : x.b * y.d * (x.c * y.a) = x.b * x.c * (y.a * y.d) := by
    rw [Int.mul_assoc x.b y.d (x.c * y.a), Int.mul_left_comm y.d x.c y.a, Int.mul_comm y.d y.a, ← Int.mul_assoc]
  omega

/-- 6. Swapping two rows negates the determinant. -/
theorem det2_rowSwap (m : Mat2) : det2 (rowSwap2 m) = -det2 m := by
  unfold det2 rowSwap2
  dsimp only
  rw [Int.mul_comm m.c m.b, Int.mul_comm m.d m.a]
  omega

/-- 7. Unimodular row shear leaves determinant invariant. -/
theorem det2_rowAdd_invariant (m : Mat2) (k : Int) : det2 (rowAdd2 m k) = det2 m := by
  unfold det2 rowAdd2
  dsimp only
  rw [Int.mul_add, Int.mul_add]
  have hcross : m.a * (k * m.b) = m.b * (k * m.a) := by
    rw [← Int.mul_assoc m.a k m.b, Int.mul_comm m.a k, Int.mul_comm (k * m.a) m.b]
  omega

/-- 8. Bilinear congruence transformation preserves determinant up to a square factor. -/
theorem det2_congruence_sq (p q : Mat2) :
    det2 (mul2 (transpose2 p) (mul2 q p)) = det2 p * det2 p * det2 q := by
  rw [det2_mul, det2_mul, det2_transpose]
  rw [← Int.mul_assoc (det2 p) (det2 q) (det2 p), Int.mul_right_comm (det2 p) (det2 q) (det2 p)]

/-- 9. Every SL_2(Z) matrix has right integer inverse equal to its adjugate. -/
theorem unimodular2_inv_right (m : Mat2) (h : det2 m = 1) :
    mul2 m (adj2 m) = id2 := by
  unfold det2 at h
  unfold mul2 adj2 id2
  dsimp only
  have ha : m.a * m.d + m.b * -m.c = 1 := by
    rw [Int.mul_neg]
    omega
  have hab : m.a * (-m.b) + m.b * m.a = 0 := by
    rw [Int.mul_neg, Int.mul_comm m.b m.a]
    omega
  have hcd : m.c * m.d + m.d * (-m.c) = 0 := by
    rw [Int.mul_neg, Int.mul_comm m.d m.c]
    omega
  have hd : m.c * -m.b + m.d * m.a = 1 := by
    rw [Int.mul_neg, Int.mul_comm m.c m.b, Int.mul_comm m.d m.a]
    omega
  congr 1

/-- 10. Every SL_2(Z) matrix has left integer inverse equal to its adjugate. -/
theorem unimodular2_inv_left (m : Mat2) (h : det2 m = 1) :
    mul2 (adj2 m) m = id2 := by
  unfold det2 at h
  unfold mul2 adj2 id2
  dsimp only
  have h1 : m.d * m.a + -m.b * m.c = 1 := by
    rw [Int.neg_mul, Int.mul_comm m.d m.a]
    omega
  have h2 : m.d * m.b + -m.b * m.d = 0 := by
    rw [Int.neg_mul, Int.mul_comm m.d m.b]
    omega
  have h3 : -m.c * m.a + m.a * m.c = 0 := by
    rw [Int.neg_mul, Int.mul_comm m.c m.a]
    omega
  have h4 : -m.c * m.b + m.a * m.d = 1 := by
    rw [Int.neg_mul, Int.mul_comm m.c m.b]
    omega
  congr 1

/-- 11. Sum of even integers preserves even parity mod 2. -/
theorem even_sum_preserves_parity (a b : Int) (ha : a % 2 = 0) (hb : b % 2 = 0) :
    (a + b) % 2 = 0 := by
  omega

/-- 12. Bezout soundness: any integer divisor witnessing a 1-linear-combination is a unit (`±1`). -/
theorem bezout_coprime_witness_sound (a b u v d : Int)
    (hBez : u * a + v * b = 1)
    (hda : ∃ ka : Int, a = d * ka)
    (hdb : ∃ kb : Int, b = d * kb) :
    d = 1 ∨ d = -1 := by
  obtain ⟨ka, rfl⟩ := hda
  obtain ⟨kb, rfl⟩ := hdb
  have hfac : d * (u * ka + v * kb) = 1 := by
    rw [Int.mul_add, ← Int.mul_assoc d u ka, Int.mul_comm d u, Int.mul_assoc u d ka]
    rw [← Int.mul_assoc d v kb, Int.mul_comm d v, Int.mul_assoc v d kb]
    exact hBez
  have hnat : d.natAbs * (u * ka + v * kb).natAbs = 1 := by
    rw [← Int.natAbs_mul, hfac]
    rfl
  have hdabs : d.natAbs = 1 := by
    cases hd : d.natAbs with
    | zero => simp [hd] at hnat
    | succ k =>
      cases k with
      | zero => rfl
      | succ m =>
        have hnz : (u * ka + v * kb).natAbs ≠ 0 := by
          intro hz
          simp [hz] at hnat
        have h1 : 1 ≤ (u * ka + v * kb).natAbs := Nat.pos_of_ne_zero hnz
        have h2 : 2 ≤ (m + 2) * (u * ka + v * kb).natAbs :=
          Nat.le_trans (by omega) (Nat.mul_le_mul_left (m + 2) h1)
        rw [hd] at hnat
        rw [hnat] at h2
        omega
  omega

/-- Exact finite integer sum `sum_{i=0}^{n-1} f(i)` over `Fin n`. -/
def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFin (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Exact integer inner product `sum_{i=0}^{n-1} u(i) * v(i)`. -/
def dotInt {n : Nat} (u v : Fin n → Int) : Int :=
  sumFin (fun i => u i * v i)

/-- Sum of nonnegative terms is nonnegative. -/
theorem sumFin_nonneg : ∀ {n : Nat} (f : Fin n → Int), (∀ i, 0 ≤ f i) → 0 ≤ sumFin f
  | 0, _, _ => Int.le_refl 0
  | m + 1, f, hf => by
    unfold sumFin
    have h0 : 0 ≤ f ⟨0, Nat.zero_lt_succ m⟩ := hf _
    have hr := sumFin_nonneg (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun i => hf _)
    omega

/-- Pointwise dominance `f <= g` lifts to `sumFin f <= sumFin g`. -/
theorem sumFin_le_sumFin : ∀ {n : Nat} (f g : Fin n → Int), (∀ i, f i ≤ g i) → sumFin f ≤ sumFin g
  | 0, _, _, _ => Int.le_refl 0
  | m + 1, f, g, hfg => by
    unfold sumFin
    have h0 := hfg ⟨0, Nat.zero_lt_succ m⟩
    have hr := sumFin_le_sumFin
      (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => hfg _)
    omega

/-- Additivity of `sumFin`. -/
theorem sumFin_add : ∀ {n : Nat} (f g : Fin n → Int),
    sumFin (fun i => f i + g i) = sumFin f + sumFin g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    unfold sumFin
    dsimp only
    rw [sumFin_add (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
    omega

/-- Left scalar linearity of `sumFin`. -/
theorem sumFin_mul_left : ∀ {n : Nat} (a : Int) (f : Fin n → Int),
    sumFin (fun i => a * f i) = a * sumFin f
  | 0, a, _ => (Int.mul_zero a).symm
  | _ + 1, a, f => by
    unfold sumFin
    rw [sumFin_mul_left a (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), Int.mul_add]

/-- Right scalar linearity of `sumFin`. -/
theorem sumFin_mul_right : ∀ {n : Nat} (f : Fin n → Int) (b : Int),
    sumFin (fun i => f i * b) = sumFin f * b
  | 0, _, b => (Int.zero_mul b).symm
  | _ + 1, f, b => by
    unfold sumFin
    rw [sumFin_mul_right (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) b, Int.add_mul]

private theorem sumFin_zero : ∀ {n : Nat}, sumFin (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | _ + 1 => by
    unfold sumFin
    dsimp only
    rw [sumFin_zero]
    omega

/-- Fubini sum interchange over `Fin m × Fin n` (`sum_i sum_j F i j = sum_j sum_i F i j`). -/
theorem sumFin_swap : ∀ {m n : Nat} (F : Fin m → Fin n → Int),
    sumFin (fun i => sumFin (fun j => F i j)) = sumFin (fun j => sumFin (fun i => F i j))
  | 0, _, _ => by
    change 0 = sumFin (fun _ => 0)
    exact sumFin_zero.symm
  | _, 0, _ => by
    change sumFin (fun _ => 0) = 0
    exact sumFin_zero
  | _ + 1, _ + 1, F => by
    change (F ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ +
        sumFin (fun j => F ⟨0, Nat.zero_lt_succ _⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) +
        sumFin (fun i =>
          F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.zero_lt_succ _⟩ +
          sumFin (fun j => F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) =
      (F ⟨0, Nat.zero_lt_succ _⟩ ⟨0, Nat.zero_lt_succ _⟩ +
        sumFin (fun i => F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.zero_lt_succ _⟩)) +
        sumFin (fun j =>
          F ⟨0, Nat.zero_lt_succ _⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ +
          sumFin (fun i => F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))
    rw [sumFin_add, sumFin_add]
    rw [sumFin_swap (fun i j =>
      F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)]
    omega

/-! ## 2x2 Integer Quadratic Form & Gram Congruence -/

/-- Evaluating a 2x2 quadratic form `x^T Q x` at vector `(vx, vy)`. -/
def quadForm2 (q : Mat2) (vx vy : Int) : Int :=
  vx * (q.a * vx + q.b * vy) + vy * (q.c * vx + q.d * vy)

/-- Gram congruence `U^T Q U` preserves determinant for unimodular `det(U) in {1, -1}`. -/
theorem quadform2_gram_congruence_det (u q : Mat2) (hu : det2 u = 1 ∨ det2 u = -1) :
    det2 (mul2 (transpose2 u) (mul2 q u)) = det2 q := by
  rw [det2_congruence_sq]
  rcases hu with h1 | hm1
  · rw [h1]; omega
  · rw [hm1]; omega

private theorem quadform2_lhs_term (v1 u1 q1 u2 v2 : Int) :
    v1 * (u1 * (q1 * u2) * v2) = q1 * (u1 * (u2 * (v1 * v2))) := by
  rw [Int.mul_assoc u1 (q1 * u2) v2, Int.mul_assoc q1 u2 v2]
  rw [Int.mul_left_comm u1 q1 (u2 * v2)]
  rw [Int.mul_left_comm v1 q1 (u1 * (u2 * v2))]
  rw [Int.mul_left_comm v1 u1 (u2 * v2), Int.mul_left_comm v1 u2 v2]

private theorem quadform2_rhs_term (u1 v1 q1 u2 v2 : Int) :
    u1 * v1 * (q1 * (u2 * v2)) = q1 * (u1 * (u2 * (v1 * v2))) := by
  rw [Int.mul_assoc u1 v1 (q1 * (u2 * v2))]
  rw [Int.mul_left_comm v1 q1 (u2 * v2), Int.mul_left_comm u1 q1 (v1 * (u2 * v2))]
  rw [Int.mul_left_comm v1 u2 v2]

/-- Gram congruence identity `v^T (U^T Q U) v = (U v)^T Q (U v)` in 2D exact integer coordinates. -/
theorem quadform2_congruence (u q : Mat2) (vx vy : Int) :
    quadForm2 (mul2 (transpose2 u) (mul2 q u)) vx vy =
      quadForm2 q (u.a * vx + u.b * vy) (u.c * vx + u.d * vy) := by
  have hl :
      quadForm2 (mul2 (transpose2 u) (mul2 q u)) vx vy =
      (q.a * (u.a * (u.a * (vx * vx))) + q.b * (u.a * (u.c * (vx * vx))) +
       q.c * (u.c * (u.a * (vx * vx))) + q.d * (u.c * (u.c * (vx * vx))) +
       q.a * (u.a * (u.b * (vx * vy))) + q.b * (u.a * (u.d * (vx * vy))) +
       q.c * (u.c * (u.b * (vx * vy))) + q.d * (u.c * (u.d * (vx * vy))) +
       q.a * (u.b * (u.a * (vy * vx))) + q.b * (u.b * (u.c * (vy * vx))) +
       q.c * (u.d * (u.a * (vy * vx))) + q.d * (u.d * (u.c * (vy * vx))) +
       q.a * (u.b * (u.b * (vy * vy))) + q.b * (u.b * (u.d * (vy * vy))) +
       q.c * (u.d * (u.b * (vy * vy))) + q.d * (u.d * (u.d * (vy * vy)))) := by
    unfold quadForm2 mul2 transpose2
    simp only [Int.add_mul, Int.mul_add]
    repeat rw [quadform2_lhs_term]
    omega
  have hr :
      quadForm2 q (u.a * vx + u.b * vy) (u.c * vx + u.d * vy) =
      (q.a * (u.a * (u.a * (vx * vx))) + q.b * (u.a * (u.c * (vx * vx))) +
       q.c * (u.c * (u.a * (vx * vx))) + q.d * (u.c * (u.c * (vx * vx))) +
       q.a * (u.a * (u.b * (vx * vy))) + q.b * (u.a * (u.d * (vx * vy))) +
       q.c * (u.c * (u.b * (vx * vy))) + q.d * (u.c * (u.d * (vx * vy))) +
       q.a * (u.b * (u.a * (vy * vx))) + q.b * (u.b * (u.c * (vy * vx))) +
       q.c * (u.d * (u.a * (vy * vx))) + q.d * (u.d * (u.c * (vy * vx))) +
       q.a * (u.b * (u.b * (vy * vy))) + q.b * (u.b * (u.d * (vy * vy))) +
       q.c * (u.d * (u.b * (vy * vy))) + q.d * (u.d * (u.d * (vy * vy)))) := by
    unfold quadForm2
    simp only [Int.add_mul, Int.mul_add]
    repeat rw [quadform2_rhs_term]
    omega
  rw [hl, hr]

end Math.Algebra
