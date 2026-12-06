/-
  Math.Ring0Core — Shared Pure-Init Fixed-Point, Interval & Monotonic Frontier Core
  ================================================================================
  Pure-`Init` Lean 4 core lemma library (zero Mathlib, zero sorry, zero axiom,
  zero native_decide) extracted for cross-domain reuse:
    1. Canonical fixed-point scales (`Q16_SCALE`, `Q30_SCALE`) & `clampInt` bounds
    2. Sound integer intervals (`CertInterval`) under addition, subtraction & intersection
    3. Monotonic Track F frontier advancement (`LB`/`UB` transitivity & gap shrinkage)
-/

namespace Math.Ring0Core

def Q16_SCALE : Int := 65536
def Q30_SCALE : Int := 1073741824

theorem q16_scale_pos : 0 < Q16_SCALE := by decide

theorem q30_scale_pos : 0 < Q30_SCALE := by decide

theorem q30_eq_q16_mul : Q30_SCALE = Q16_SCALE * 16384 := by decide

/-- Clamp integer `x` to `[lo, hi]`. -/
def clampInt (lo hi x : Int) : Int :=
  if x < lo then lo else if hi < x then hi else x

theorem clampInt_ge_lo (lo hi x : Int) (h_le : lo ≤ hi) :
    lo ≤ clampInt lo hi x := by
  unfold clampInt
  by_cases h1 : x < lo
  · simp [h1]
  · by_cases h2 : hi < x
    · simp [h1, h2]; exact h_le
    · simp [h1, h2]; omega

theorem clampInt_le_hi (lo hi x : Int) (h_le : lo ≤ hi) :
    clampInt lo hi x ≤ hi := by
  unfold clampInt
  by_cases h1 : x < lo
  · simp [h1]; exact h_le
  · by_cases h2 : hi < x
    · simp [h1, h2]
    · simp [h1, h2]; omega

theorem clampInt_id_of_bounds (lo hi x : Int) (h_lo : lo ≤ x) (h_hi : x ≤ hi) :
    clampInt lo hi x = x := by
  unfold clampInt
  have h1 : ¬ x < lo := by omega
  have h2 : ¬ hi < x := by omega
  simp [h1, h2]

theorem clampInt_idem (lo hi x : Int) (h_le : lo ≤ hi) :
    clampInt lo hi (clampInt lo hi x) = clampInt lo hi x :=
  clampInt_id_of_bounds lo hi (clampInt lo hi x)
    (clampInt_ge_lo lo hi x h_le)
    (clampInt_le_hi lo hi x h_le)

/-- Certified non-empty closed integer interval `[lo, hi]`. -/
structure CertInterval where
  lo : Int
  hi : Int
  h_le : lo ≤ hi

def CertInterval.contains (I : CertInterval) (x : Int) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

def CertInterval.width (I : CertInterval) : Int :=
  I.hi - I.lo

theorem width_nonneg (I : CertInterval) : 0 ≤ I.width := by
  unfold CertInterval.width
  have := I.h_le
  omega

theorem contains_lo (I : CertInterval) : I.contains I.lo :=
  ⟨Int.le_refl _, I.h_le⟩

theorem contains_hi (I : CertInterval) : I.contains I.hi :=
  ⟨I.h_le, Int.le_refl _⟩

def CertInterval.add (A B : CertInterval) : CertInterval :=
  { lo := A.lo + B.lo
    hi := A.hi + B.hi
    h_le := Int.add_le_add A.h_le B.h_le }

theorem add_sound (A B : CertInterval) (x y : Int)
    (hx : A.contains x) (hy : B.contains y) :
    (A.add B).contains (x + y) :=
  ⟨Int.add_le_add hx.1 hy.1, Int.add_le_add hx.2 hy.2⟩

def CertInterval.sub (A B : CertInterval) : CertInterval :=
  { lo := A.lo - B.hi
    hi := A.hi - B.lo
    h_le := Int.sub_le_sub A.h_le B.h_le }

theorem sub_sound (A B : CertInterval) (x y : Int)
    (hx : A.contains x) (hy : B.contains y) :
    (A.sub B).contains (x - y) :=
  ⟨Int.sub_le_sub hx.1 hy.2, Int.sub_le_sub hx.2 hy.1⟩

def CertInterval.tighten (A B : CertInterval) (h_ov : max A.lo B.lo ≤ min A.hi B.hi) :
    CertInterval :=
  { lo := max A.lo B.lo
    hi := min A.hi B.hi
    h_le := h_ov }

theorem tighten_sound (A B : CertInterval) (h_ov : max A.lo B.lo ≤ min A.hi B.hi)
    (x : Int) (hxA : A.contains x) (hxB : B.contains x) :
    (A.tighten B h_ov).contains x := by
  unfold CertInterval.contains CertInterval.tighten at *
  dsimp only
  constructor <;> omega

theorem tighten_width_le (A B : CertInterval) (h_ov : max A.lo B.lo ≤ min A.hi B.hi) :
    (A.tighten B h_ov).width ≤ A.width ∧ (A.tighten B h_ov).width ≤ B.width := by
  unfold CertInterval.width CertInterval.tighten
  dsimp only
  constructor <;> omega

theorem abs_sub_le_width (I : CertInterval) (x y : Int)
    (hx : I.contains x) (hy : I.contains y) :
    x - y ≤ I.width ∧ y - x ≤ I.width := by
  unfold CertInterval.contains CertInterval.width at *
  constructor <;> omega

theorem lb_advance_trans {a b c : Int} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c :=
  Int.le_trans hab hbc

theorem ub_tighten_trans {a b c : Int} (hab : c ≤ b) (hbc : b ≤ a) : c ≤ a :=
  Int.le_trans hab hbc

theorem gap_shrink_of_ub_tighten (lb ub0 ub1 : Int) (hub : ub1 ≤ ub0) :
    ub1 - lb ≤ ub0 - lb :=
  by omega

theorem gap_shrink_of_lb_advance (lb0 lb1 ub : Int) (hlb : lb0 ≤ lb1) :
    ub - lb1 ≤ ub - lb0 :=
  by omega

theorem nat_mul_le_mul_of_le {a b c d : Nat} (hac : a ≤ c) (hbd : b ≤ d) :
    a * b ≤ c * d :=
  Nat.mul_le_mul hac hbd

end Math.Ring0Core
