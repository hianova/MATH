/-
  Math.TensorGeometry — Pure-Init Euclidean Positioned-Tensor Geometry Proofs
  ================================================================================
  Pure-`Init` Lean 4.36.0 formalization (zero Mathlib, zero sorry, zero axiom,
  zero native_decide) of the Ring-0 Q16.16 Euclidean tensor geometry invariants:
    1. 2D squared distance & cross-product antisymmetry / translation invariance
    2. 3-site Gromov-product decomposition, triangle non-negativity & price bounds
    3. Exact CAT(0) non-positive curvature parallelogram identity & Euclidean equality
    4. Perimeter mean-width monotonicity/additivity & concrete geometric witnesses
-/

namespace Math.TensorGeometry

/-! ## 1. 2D Point, Squared Distance & Cross-Product Algebra -/

structure Pt2D where
  x : Int
  y : Int

def dist2 (p q : Pt2D) : Int :=
  (p.x - q.x) * (p.x - q.x) + (p.y - q.y) * (p.y - q.y)

def cross2D (o a b : Pt2D) : Int :=
  (a.x - o.x) * (b.y - o.y) - (a.y - o.y) * (b.x - o.x)

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with ha | ha
  · exact Int.mul_nonneg ha ha
  · have hna : 0 ≤ -a := Int.neg_nonneg_of_nonpos ha
    have heq : a * a = (-a) * (-a) := by rw [Int.neg_mul_neg]
    rw [heq]
    exact Int.mul_nonneg hna hna

private theorem int_sq_neg_eq (a : Int) : (-a) * (-a) = a * a :=
  Int.neg_mul_neg a a

theorem dist2_nonneg (p q : Pt2D) : 0 ≤ dist2 p q := by
  unfold dist2
  exact Int.add_nonneg (int_sq_nonneg _) (int_sq_nonneg _)

theorem dist2_symm (p q : Pt2D) : dist2 p q = dist2 q p := by
  unfold dist2
  have hx : p.x - q.x = -(q.x - p.x) := by omega
  have hy : p.y - q.y = -(q.y - p.y) := by omega
  rw [hx, hy, int_sq_neg_eq, int_sq_neg_eq]

theorem dist2_self (p : Pt2D) : dist2 p p = 0 := by
  unfold dist2
  have hx : p.x - p.x = 0 := by omega
  have hy : p.y - p.y = 0 := by omega
  rw [hx, hy]
  decide

theorem cross2D_antisymm (o a b : Pt2D) : cross2D o a b = -cross2D o b a := by
  unfold cross2D
  have hc1 : (a.x - o.x) * (b.y - o.y) = (b.y - o.y) * (a.x - o.x) := Int.mul_comm _ _
  have hc2 : (a.y - o.y) * (b.x - o.x) = (b.x - o.x) * (a.y - o.y) := Int.mul_comm _ _
  omega

theorem cross2D_self (o a : Pt2D) : cross2D o a a = 0 := by
  unfold cross2D
  have hc : (a.x - o.x) * (a.y - o.y) = (a.y - o.y) * (a.x - o.x) := Int.mul_comm _ _
  omega

theorem cross2D_translate (o a b t : Pt2D) :
    cross2D ⟨o.x + t.x, o.y + t.y⟩ ⟨a.x + t.x, a.y + t.y⟩ ⟨b.x + t.x, b.y + t.y⟩ =
      cross2D o a b := by
  unfold cross2D
  have h1 : (a.x + t.x) - (o.x + t.x) = a.x - o.x := by omega
  have h2 : (b.y + t.y) - (o.y + t.y) = b.y - o.y := by omega
  have h3 : (a.y + t.y) - (o.y + t.y) = a.y - o.y := by omega
  have h4 : (b.x + t.x) - (o.x + t.x) = b.x - o.x := by omega
  rw [h1, h2, h3, h4]

/-! ## 2. 3-Site Gromov-Product Decomposition & Triangle Pricing -/

/-- Twice the 3-site Gromov product `2 * theta_i = d_ij + d_ik - d_jk` (division-free). -/
def gromov2 (dij dik djk : Int) : Int :=
  dij + dik - djk

theorem gromov2_pair_sum (dab dbc dca : Int) :
    gromov2 dab dca dbc + gromov2 dab dbc dca = 2 * dab := by
  unfold gromov2
  omega

theorem gromov2_total_sum (dab dbc dca : Int) :
    gromov2 dab dca dbc + gromov2 dab dbc dca + gromov2 dbc dca dab = dab + dbc + dca := by
  unfold gromov2
  omega

theorem gromov2_nonneg_of_triangle (dab dbc dca : Int)
    (h1 : dbc ≤ dab + dca) (h2 : dca ≤ dab + dbc) (h3 : dab ≤ dbc + dca) :
    0 ≤ gromov2 dab dca dbc ∧ 0 ≤ gromov2 dab dbc dca ∧ 0 ≤ gromov2 dbc dca dab := by
  unfold gromov2
  omega

theorem gromov_weighted_price_bounds (ga gb gc wa wb wc wmin wmax : Int)
    (hga : 0 ≤ ga) (hgb : 0 ≤ gb) (hgc : 0 ≤ gc)
    (ha : wmin ≤ wa ∧ wa ≤ wmax) (hb : wmin ≤ wb ∧ wb ≤ wmax)
    (hc : wmin ≤ wc ∧ wc ≤ wmax) :
    wmin * (ga + gb + gc) ≤ ga * wa + gb * wb + gc * wc ∧
      ga * wa + gb * wb + gc * wc ≤ wmax * (ga + gb + gc) := by
  have hlo_a : ga * wmin ≤ ga * wa := Int.mul_le_mul_of_nonneg_left ha.1 hga
  have hlo_b : gb * wmin ≤ gb * wb := Int.mul_le_mul_of_nonneg_left hb.1 hgb
  have hlo_c : gc * wmin ≤ gc * wc := Int.mul_le_mul_of_nonneg_left hc.1 hgc
  have hhi_a : ga * wa ≤ ga * wmax := Int.mul_le_mul_of_nonneg_left ha.2 hga
  have hhi_b : gb * wb ≤ gb * wmax := Int.mul_le_mul_of_nonneg_left hb.2 hgb
  have hhi_c : gc * wc ≤ gc * wmax := Int.mul_le_mul_of_nonneg_left hc.2 hgc
  have hdist_lo : wmin * (ga + gb + gc) = ga * wmin + gb * wmin + gc * wmin := by
    rw [Int.mul_comm wmin (ga + gb + gc), Int.add_mul, Int.add_mul]
  have hdist_hi : wmax * (ga + gb + gc) = ga * wmax + gb * wmax + gc * wmax := by
    rw [Int.mul_comm wmax (ga + gb + gc), Int.add_mul, Int.add_mul]
  omega

/-! ## 3. Exact 128-Bit CAT(0) Parallelogram Identity & Euclidean Equality -/

def cat0Slack (d2xm d2xy d2xz d2yz : Int) : Int :=
  2 * d2xy + 2 * d2xz - (4 * d2xm + d2yz)

theorem cat0_iff_slack_nonneg (d2xm d2xy d2xz d2yz : Int) :
    4 * d2xm + d2yz ≤ 2 * d2xy + 2 * d2xz ↔ 0 ≤ cat0Slack d2xm d2xy d2xz d2yz := by
  unfold cat0Slack
  omega

private theorem sq_sub_expand (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hc : b * a = a * b := Int.mul_comm b a
  omega

private theorem sq_add_expand (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hc : b * a = a * b := Int.mul_comm b a
  omega

theorem euclidean_cat0_1d_exact (x y z : Int) :
    (2 * x - (y + z)) * (2 * x - (y + z)) + (y - z) * (y - z) =
      2 * ((x - y) * (x - y)) + 2 * ((x - z) * (x - z)) := by
  rw [sq_sub_expand (2 * x) (y + z), sq_add_expand y z, sq_sub_expand y z,
      sq_sub_expand x y, sq_sub_expand x z]
  have h1 : (2 * x) * (2 * x) = 4 * (x * x) := by
    rw [Int.mul_assoc, Int.mul_comm x (2 * x), Int.mul_assoc]
    have hx2 : 2 * (x * x) = x * x + x * x := by omega
    omega
  have h2 : (2 * x) * (y + z) = 2 * (x * y) + 2 * (x * z) := by
    rw [Int.mul_assoc, Int.mul_add]
    omega
  omega

theorem euclidean_cat0_2d_exact (x y z : Pt2D) :
    dist2 ⟨2 * x.x, 2 * x.y⟩ ⟨y.x + z.x, y.y + z.y⟩ + dist2 y z =
      2 * dist2 x y + 2 * dist2 x z := by
  unfold dist2
  dsimp only
  have hx := euclidean_cat0_1d_exact x.x y.x z.x
  have hy := euclidean_cat0_1d_exact x.y y.y z.y
  omega

theorem euclidean_cat0_midpoint_zero_slack (x y z m : Pt2D)
    (hm : 2 * m.x = y.x + z.x ∧ 2 * m.y = y.y + z.y) :
    cat0Slack (dist2 x m) (dist2 x y) (dist2 x z) (dist2 y z) = 0 := by
  have hex := euclidean_cat0_2d_exact x y z
  have h4 : 4 * dist2 x m = dist2 ⟨2 * x.x, 2 * x.y⟩ ⟨y.x + z.x, y.y + z.y⟩ := by
    unfold dist2
    dsimp only
    have hmx : 2 * x.x - (y.x + z.x) = 2 * (x.x - m.x) := by omega
    have hmy : 2 * x.y - (y.y + z.y) = 2 * (x.y - m.y) := by omega
    have hsx : (2 * (x.x - m.x)) * (2 * (x.x - m.x)) = 4 * ((x.x - m.x) * (x.x - m.x)) := by
      rw [Int.mul_assoc, Int.mul_comm (x.x - m.x) (2 * (x.x - m.x)), Int.mul_assoc]
      omega
    have hsy : (2 * (x.y - m.y)) * (2 * (x.y - m.y)) = 4 * ((x.y - m.y) * (x.y - m.y)) := by
      rw [Int.mul_assoc, Int.mul_comm (x.y - m.y) (2 * (x.y - m.y)), Int.mul_assoc]
      omega
    rw [hmx, hmy, hsx, hsy]
    omega
  unfold cat0Slack
  omega

/-! ## 4. Mean-Width Monotonicity, Additivity & Concrete Geometric Witnesses -/

theorem mean_width_monotone_of_perim_le (p1 p2 invPi : Int)
    (hinv : 0 ≤ invPi) (hp : p1 ≤ p2) :
    p1 * invPi ≤ p2 * invPi :=
  Int.mul_le_mul_of_nonneg_right hp hinv

theorem mean_width_additive_exact (p1 p2 invPi : Int) :
    (p1 + p2) * invPi = p1 * invPi + p2 * invPi :=
  Int.add_mul p1 p2 invPi

theorem tri345_gromov_witness :
    gromov2 3 4 5 = 2 ∧ gromov2 3 5 4 = 4 ∧ gromov2 5 4 3 = 6 := by
  decide

theorem euclidean_cat0_witness :
    cat0Slack (dist2 ⟨-5, 7⟩ ⟨5, 1⟩) (dist2 ⟨-5, 7⟩ ⟨2, -4⟩)
      (dist2 ⟨-5, 7⟩ ⟨8, 6⟩) (dist2 ⟨2, -4⟩ ⟨8, 6⟩) = 0 := by
  decide

theorem tree_tripod_cat0_strict_witness :
    0 < cat0Slack 4 16 16 16 ∧ 4 * 4 + 16 ≤ 2 * 16 + 2 * 16 := by
  decide

theorem sphere_cat0_violation_witness :
    cat0Slack 4 4 4 4 < 0 ∧ ¬ (4 * 4 + 4 ≤ 2 * 4 + 2 * 4) := by
  decide

end Math.TensorGeometry
