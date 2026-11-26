/-
  Math.Lattice — Layer 1 Unimodular Lattices, Evenness, Signature & Smooth 4-Manifold Obstructions
  ==================================================================================================
  Pure Lean 4 formalization (`Init` only) connecting quadratic forms over Z to 4-manifold invariants:
    - Exact 8x8 E_8 Cartan matrix symmetry, evenness, and unit-vector impossibility (`x^T E8 x ≠ 1`)
    - Unimodular form invariants (`rank`, `bPlus`, `bMinus`, `isEven`, `isUnimodular`, `signature`)
    - Rokhlin mod-16 divisibility, Donaldson definite diagonalizability obstruction,
      Furuta 10/8+2 theorem, and the open 11/8 conjecture boundary (`K3` saturation).
-/
import Math.Algebra

namespace Math.Lattice

/-- Specification of a nondegenerate symmetric bilinear form Q over Z. -/
structure SymFormSpec where
  rank : Nat
  bPlus : Nat
  bMinus : Nat
  isEven : Bool
  isUnimodular : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Exact signature σ(Q) = b2+ - b2-. -/
def signature (s : SymFormSpec) : Int :=
  (s.bPlus : Int) - (s.bMinus : Int)

/-- Definite iff either b2+ = 0 or b2- = 0. -/
def isDefinite (s : SymFormSpec) : Bool :=
  s.bPlus == 0 || s.bMinus == 0

/-- Rokhlin (1952): any smooth closed spin (even) 4-manifold has σ(M) ≡ 0 (mod 16). -/
def passesRokhlin (s : SymFormSpec) : Bool :=
  !s.isEven || (signature s % 16 == 0)

/-- Donaldson (1983): a definite smooth 4-manifold form must diagonalize to ±I (never non-trivial even). -/
def passesDonaldsonDefinite (s : SymFormSpec) : Bool :=
  !(isDefinite s && s.isEven && s.rank > 0)

/-- Furuta (2001) 10/8+2 theorem for even smooth 4-manifolds with nontrivial signature. -/
def passesFuruta10_8 (s : SymFormSpec) : Bool :=
  !s.isEven || signature s == 0 || 8 * s.rank ≥ 10 * (signature s).natAbs + 16

/-- 11/8 conjecture boundary (Matsumoto / Furuta): b2 >= (11/8) * |σ| for even smooth 4-manifolds. -/
def passesElevenEighths (s : SymFormSpec) : Bool :=
  !s.isEven || 8 * s.rank ≥ 11 * (signature s).natAbs

/-- Direct sum of two symmetric bilinear form specs. -/
def formDirectSum (x y : SymFormSpec) : SymFormSpec :=
  { rank := x.rank + y.rank
  , bPlus := x.bPlus + y.bPlus
  , bMinus := x.bMinus + y.bMinus
  , isEven := x.isEven && y.isEven
  , isUnimodular := x.isUnimodular && y.isUnimodular }

/-- Canonical indefinite even rank-2 hyperbolic plane H (`σ = 0`). -/
def formH : SymFormSpec :=
  { rank := 2, bPlus := 1, bMinus := 1, isEven := true, isUnimodular := true }

/-- Positive definite E_8 lattice (`rank = 8, σ = +8`). -/
def formE8 : SymFormSpec :=
  { rank := 8, bPlus := 8, bMinus := 0, isEven := true, isUnimodular := true }

/-- Negative definite -E_8 lattice (`rank = 8, σ = -8`). -/
def formNegE8 : SymFormSpec :=
  { rank := 8, bPlus := 0, bMinus := 8, isEven := true, isUnimodular := true }

/-- Odd positive unimodular rank-1 form `<+1>` realizing CP^2. -/
def formCP2 : SymFormSpec :=
  { rank := 1, bPlus := 1, bMinus := 0, isEven := false, isUnimodular := true }

/-- K3 surface intersection form `2(-E_8) ⊕ 3H` (`b2 = 22, σ = -16`). -/
def formK3 : SymFormSpec :=
  formDirectSum (formDirectSum formNegE8 formNegE8)
    (formDirectSum formH (formDirectSum formH formH))

/-- Standard E_8 Cartan matrix entry `(i, j)` in Dynkin numbering with branch at node 2 to 7. -/
def e8Entry (i j : Fin 8) : Int :=
  if i == j then 2
  else if (i.val == 0 && j.val == 1) || (i.val == 1 && j.val == 0) ||
          (i.val == 1 && j.val == 2) || (i.val == 2 && j.val == 1) ||
          (i.val == 2 && j.val == 3) || (i.val == 3 && j.val == 2) ||
          (i.val == 3 && j.val == 4) || (i.val == 4 && j.val == 3) ||
          (i.val == 4 && j.val == 5) || (i.val == 5 && j.val == 4) ||
          (i.val == 5 && j.val == 6) || (i.val == 6 && j.val == 5) ||
          (i.val == 2 && j.val == 7) || (i.val == 7 && j.val == 2)
  then -1 else 0

/-- Exact E_8 quadratic form v^T E_8 v expanded directly as sum of squares and edge terms. -/
def e8Quad (v : Fin 8 → Int) : Int :=
  let v0 := v 0; let v1 := v 1; let v2 := v 2; let v3 := v 3
  let v4 := v 4; let v5 := v 5; let v6 := v 6; let v7 := v 7
  2 * (v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3 + v4 * v4 + v5 * v5 + v6 * v6 + v7 * v7) -
    2 * (v0 * v1 + v1 * v2 + v2 * v3 + v3 * v4 + v4 * v5 + v5 * v6 + v2 * v7)

/-- 1. The E_8 Cartan matrix is symmetric across all 64 entries. -/
theorem e8_symm : ∀ i j : Fin 8, e8Entry i j = e8Entry j i := by
  decide

/-- 2. Every diagonal entry of E_8 equals 2. -/
theorem e8_diag_two : ∀ i : Fin 8, e8Entry i i = 2 := by
  decide

/-- 3. Every integer vector evaluates to an even norm under E_8 (`x^T E_8 x ≡ 0 mod 2`). -/
theorem e8_quad_even (v : Fin 8 → Int) : e8Quad v % 2 = 0 := by
  unfold e8Quad
  dsimp only
  omega

/-- 4. E_8 represents no unit-norm vector (`x^T E_8 x ≠ 1`), proving algebraic separation from ±I. -/
theorem e8_no_unit_vector (v : Fin 8 → Int) : e8Quad v ≠ 1 := by
  have he : e8Quad v % 2 = 0 := e8_quad_even v
  omega

/-- 5. Hyperbolic plane H is even unimodular with signature 0. -/
theorem formH_unimodular_even_sig0 :
    formH.isUnimodular = true ∧ formH.isEven = true ∧ signature formH = 0 := by
  decide

/-- 6. E_8 violates Rokhlin's mod-16 divisibility (`σ = 8 ≢ 0 mod 16`). -/
theorem formE8_fails_rokhlin : passesRokhlin formE8 = false := by
  decide

/-- 7. E_8 violates Donaldson's definite diagonalizability theorem. -/
theorem formE8_fails_donaldson : passesDonaldsonDefinite formE8 = false := by
  decide

/-- 8. Direct sum E_8 ⊕ E_8 satisfies Rokhlin mod-16 (`σ = 16`) yet still fails Donaldson definite. -/
theorem two_e8_passes_rokhlin :
    passesRokhlin (formDirectSum formE8 formE8) = true ∧
      passesDonaldsonDefinite (formDirectSum formE8 formE8) = false := by
  decide

/-- 9. K3 form `2(-E_8) ⊕ 3H` satisfies both Rokhlin (`σ = -16`) and Donaldson indefiniteness. -/
theorem k3_passes_rokhlin :
    signature formK3 = -16 ∧ passesRokhlin formK3 = true ∧ passesDonaldsonDefinite formK3 = true := by
  decide

/-- 10. K3 satisfies Furuta's 10/8+2 bound (`8 * 22 = 176 >= 10 * 16 + 16 = 176`). -/
theorem k3_passes_furuta_10_8 : passesFuruta10_8 formK3 = true := by
  decide

/-- 11. K3 exactly saturates the open 11/8 conjecture (`8 * 22 = 176 = 11 * 16`). -/
theorem k3_saturates_eleven_eighths :
    passesElevenEighths formK3 = true ∧
      8 * formK3.rank = 11 * (signature formK3).natAbs := by
  decide

/-- 12. Signature is additive under direct sum of intersection forms. -/
theorem directSum_signature_add (x y : SymFormSpec) :
    signature (formDirectSum x y) = signature x + signature y := by
  unfold signature formDirectSum
  dsimp only
  omega

/-- 13. Adding a hyperbolic copy H strictly adds 0 signature while increasing rank by 2,
        preserving the 11/8 conjecture bound whenever it already held. -/
theorem directSum_H_preserves_eleven_eighths (s : SymFormSpec)
    (h : passesElevenEighths s = true) :
    passesElevenEighths (formDirectSum s formH) = true := by
  revert h
  unfold passesElevenEighths formDirectSum formH signature
  dsimp only
  cases s.isEven with
  | false => intro _; rfl
  | true =>
    simp only [Bool.and_true, Bool.not_true, Bool.false_or, decide_eq_true_eq]
    intro h
    have hs : ((s.bPlus + 1 : Nat) : Int) - ((s.bMinus + 1 : Nat) : Int) =
        (s.bPlus : Int) - (s.bMinus : Int) := by omega
    rw [hs]
    omega

/-- 14. Any nontrivial positive-rank even unimodular definite form is blocked by Donaldson's criterion. -/
theorem even_definite_nontrivial_obstructed (s : SymFormSpec)
    (heven : s.isEven = true) (hdef : isDefinite s = true) (hrank : 0 < s.rank) :
    passesDonaldsonDefinite s = false := by
  unfold passesDonaldsonDefinite
  simp [heven, hdef, hrank]

end Math.Lattice
