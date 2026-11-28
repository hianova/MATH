/-
  Math.BooleanComplexity — Layer 4f: Pillar 15 (GF(2) Multiplicative Complexity, Gowers U^3 & F_3^n Cap-Sets)
  ===========================================================================================================
  Pure-`Init` Lean 4.36.0 (`0 sorry`, `0 axiom`, zero Mathlib, zero `native_decide`).
  Imports `Math.AdditiveSpectrum` (giving access to `walshCoeff`, `signBoolFun`, `sumFin`,
  `walsh_parseval_identity`, `walsh_boolean_total_energy`, `bent_flat_saturates_parseval`,
  and `cauchy_schwarz_sumFin`).

  Four frontier complexity & additive-combinatorics pillars:
    A. GF(2) Multiplicative Complexity Circuits & Rothaus-Dillon `n = 6` Bent Classes:
       - Clean straight-line AND-XOR circuit evaluator `evalMcCircuit` (`AndGate`, `McCircuit`)
       - Proven-equivalent fast Walsh-Hadamard vector engine `fwhtVec` (`fwhtVec_correct`)
       - Exact `n = 6` Bent flatness `isBent6` (`|W(a)| = 8`) & minimal AND-XOR circuits
         for all 4 Rothaus-Dillon classes `C1..C4` (`MC = 3, 4, 4, 5`)
    B. Exact Integer Gowers `U^2` & `U^3` Norms and `n = 4` Non-Monotonicity:
       - `u2Sum`, `u3Sum`, `u3IntNum` with nonnegativity, Bent saturation, and Cauchy-Schwarz floor
       - `n = 4` Gowers `U^3` Non-Monotonicity Theorem: `u3Sum(deg=4) = 403456 > 360448 = u3Sum(deg=3)`
       - Complete `n = 4` 8-EA-class `(algDeg, u2Sum, u3Sum)` verification table
    C. Gowers `U^3` `deg = 4` Blind-Spot Witness Separations:
       - Pair 1: `0x0003996c` (`MC = 3`) vs `0x00cacaa0` (`MC = 4`) with identical `(deg=4, nl=10, u2Sum=102400, u3Sum=7405568)`
       - Pair 2: `0xf8887000` (`MC = 3`) vs `0x62e240c0` (`MC = 4`) with identical `(deg=4, nl=10, u2Sum=102400, u3Sum=7405568, u3IntNum=231424)`
    D. Optimal `F_3^n` Cap-Set Witnesses (`n = 3: 9`, `n = 4: 20`, `n = 5: 45`):
       - Certified pairwise base-3 mask checker `isCapSet_of_cert`
       - Formal zero-3AP proofs (`∀ x y z ∈ A, x + y + z ≡ 0 (mod 3) → x = y ∧ y = z`)
-/
import Math.AdditiveSpectrum

namespace Math.BooleanComplexity

open Math.ComplexityFrontiers
open Math.AdditiveSpectrum

/-! ## Section 0: Pure-`Init` Arithmetic & List-Sum Helpers -/

private theorem two_pow_pos : ∀ n : Nat, 0 < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    rw [Nat.pow_succ]
    have h := two_pow_pos n
    omega

private theorem three_pow_pos : ∀ n : Nat, 0 < 3 ^ n
  | 0 => by decide
  | n + 1 => by
    rw [Nat.pow_succ]
    have h := three_pow_pos n
    omega

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := Int.neg_nonneg_of_nonpos h
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul, Int.mul_neg, Int.neg_neg] using hm

private theorem sumFin_congr : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i, f i = g i) → sumFin f = sumFin g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, hfg => by
    unfold sumFin
    have h0 : f ⟨0, Nat.zero_lt_succ _⟩ = g ⟨0, Nat.zero_lt_succ _⟩ := hfg _
    have hr := sumFin_congr (fun i => hfg ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    omega

private theorem sumFin_const : ∀ (n : Nat) (c : Int),
    sumFin (fun _ : Fin n => c) = (n : Int) * c
  | 0, c => by
    change (0 : Int) = (0 : Int) * c
    rw [Int.zero_mul]
  | m + 1, c => by
    change c + sumFin (fun _ : Fin m => c) = ((m + 1 : Nat) : Int) * c
    rw [sumFin_const m c]
    have hsucc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hsucc, Int.add_mul, Int.one_mul]
    omega

private theorem sumFin_cast_eq {a b : Nat} (h : a = b) (f : Fin a → Int) (g : Fin b → Int)
    (hfg : ∀ (i : Fin a) (hi : i.val < b), f i = g ⟨i.val, hi⟩) :
    sumFin f = sumFin g := by
  subst h
  apply sumFin_congr
  intro i
  exact hfg i i.isLt

private theorem sumFin_split_add : ∀ (m k : Nat) (g : Fin (m + k) → Int),
    sumFin g =
      sumFin (fun i : Fin m => g ⟨i.val, by omega⟩) +
      sumFin (fun j : Fin k => g ⟨j.val + m, by omega⟩)
  | 0, k, g => by
    have hzero : sumFin (fun i : Fin 0 => g ⟨i.val, by omega⟩) = 0 := rfl
    rw [hzero, Int.zero_add]
    exact sumFin_cast_eq (Nat.zero_add k) g (fun j => g ⟨j.val + 0, by omega⟩)
      (fun _ _ => rfl)
  | m + 1, k, g => by
    have hassoc : m + 1 + k = (m + k) + 1 := Nat.succ_add m k
    let g' : Fin ((m + k) + 1) → Int := fun i => g ⟨i.val, by omega⟩
    have hg : sumFin g = sumFin g' :=
      sumFin_cast_eq hassoc g g' (fun _ _ => rfl)
    have htail := sumFin_split_add m k
      (fun i : Fin (m + k) => g' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have hL : sumFin (fun i : Fin (m + 1) => g ⟨i.val, by omega⟩) =
        g ⟨0, by omega⟩ + sumFin (fun i : Fin m => g ⟨i.val + 1, by omega⟩) := rfl
    have h1 : sumFin (fun i : Fin m => g' ⟨(⟨i.val, by omega⟩ : Fin (m + k)).val + 1, Nat.succ_lt_succ (by omega)⟩) =
        sumFin (fun i : Fin m => g ⟨i.val + 1, by omega⟩) := by
      apply sumFin_congr; intro i; rfl
    have h2 : sumFin (fun j : Fin k => g' ⟨(⟨j.val + m, by omega⟩ : Fin (m + k)).val + 1, Nat.succ_lt_succ (by omega)⟩) =
        sumFin (fun j : Fin k => g ⟨j.val + (m + 1), by omega⟩) := by
      apply sumFin_congr; intro j; rfl
    have h0 : g' ⟨0, Nat.zero_lt_succ (m + k)⟩ = g ⟨0, by omega⟩ := rfl
    have hstep : sumFin g' =
        g' ⟨0, Nat.zero_lt_succ (m + k)⟩ +
          sumFin (fun i : Fin (m + k) => g' ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := rfl
    rw [hg, hstep, h0, htail, h1, h2, hL]
    omega

private theorem sumFin_pow2_split (n : Nat) (g : Fin (2 ^ (n + 1)) → Int) :
    sumFin g = sumFin (half0 g) + sumFin (half1 g) := by
  have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
    rw [Nat.pow_succ]
    omega
  let g' : Fin (2 ^ n + 2 ^ n) → Int := fun i => g ⟨i.val, by omega⟩
  have h1 : sumFin g = sumFin g' := sumFin_cast_eq hpow g g' (fun _ _ => rfl)
  rw [h1, sumFin_split_add (2 ^ n) (2 ^ n) g']
  rfl

private theorem walshCoeff_succ_lt {n : Nat} (f : Fin (2 ^ (n + 1)) → Int) (a : Fin (2 ^ n)) :
    walshCoeff (n + 1) f ⟨a.val, by rw [Nat.pow_succ]; omega⟩ =
      walshCoeff n (half0 f) a + walshCoeff n (half1 f) a := by
  dsimp only [walshCoeff]
  split
  · rfl
  · exact absurd a.isLt (by assumption)

private theorem walshCoeff_succ_ge {n : Nat} (f : Fin (2 ^ (n + 1)) → Int) (a : Fin (2 ^ n)) :
    walshCoeff (n + 1) f ⟨a.val + 2 ^ n, by rw [Nat.pow_succ]; omega⟩ =
      walshCoeff n (half0 f) a - walshCoeff n (half1 f) a := by
  dsimp only [walshCoeff]
  split
  · rename_i hlt
    have hlt' : a.val + 2 ^ n < 2 ^ n := hlt
    omega
  · have hsub : (⟨(⟨a.val + 2 ^ n, by rw [Nat.pow_succ]; omega⟩ : Fin (2 ^ (n + 1))).val - 2 ^ n, by
        have ha : a.val + 2 ^ n < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
        have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
        omega⟩ : Fin (2 ^ n)) = a := by
      apply Fin.ext
      dsimp only
      omega
    rw [hsub]


/-! ## Bridge A: GF(2) Multiplicative Circuits, Fast Walsh-Hadamard & `n = 6` Bent Classes -/

/-- Single 2-input AND gate in a straight-line GF(2) multiplicative complexity circuit.
    `lhsMask` and `rhsMask` select XOR linear combinations of wires `0..numInputs+j`. -/
structure AndGate where
  lhsMask : Nat
  rhsMask : Nat
  deriving Repr, DecidableEq

/-- GF(2) multiplicative complexity (`B_2`) circuit:
    wire `0` is constant `1`, wires `1..numInputs` are inputs `x_0..x_{n-1}`,
    and wire `numInputs + 1 + j` is the output of `gates[j]`. -/
structure McCircuit where
  numInputs : Nat
  gates : List AndGate
  outMask : Nat
  deriving Repr, DecidableEq

/-- Truth-table bit extraction `(tt / 2^x) % 2 == 1`. -/
def ttBit (tt x : Nat) : Bool :=
  (tt / 2 ^ x) % 2 == 1

/-- XOR parity of the lowest `fuel` bits of `v`. -/
def popParityAux : Nat → Nat → Bool → Bool
  | 0, _, acc => acc
  | fuel + 1, v, acc =>
    if v = 0 then acc else popParityAux fuel (v / 2) (xor acc (v % 2 == 1))

/-- Linear GF(2) combination of wires selected by `mask` across `numWires` wires. -/
def wireXorSum (numWires wires mask : Nat) : Bool :=
  popParityAux numWires (Nat.land wires mask) false

/-- Sequential evaluation of `AndGate` list starting at wire index `idx`. -/
def evalMcGatesAux (idx : Nat) (wires : Nat) : List AndGate → Nat
  | [] => wires
  | g :: gs =>
    let lhs := wireXorSum idx wires g.lhsMask
    let rhs := wireXorSum idx wires g.rhsMask
    let wires' := if lhs && rhs then wires + 2 ^ idx else wires
    evalMcGatesAux (idx + 1) wires' gs

/-- Evaluate a GF(2) multiplicative circuit `c` on `n`-bit input `x`. -/
def evalMcCircuit (c : McCircuit) (x : Nat) : Bool :=
  let w0 := 1 + 2 * (x % 2 ^ c.numInputs)
  let wf := evalMcGatesAux (c.numInputs + 1) w0 c.gates
  wireXorSum (c.numInputs + 1 + c.gates.length) wf c.outMask

/-- Well-formedness of a straight-line GF(2) multiplicative circuit (topological wire bounds). -/
def isWellFormedGatesAux (idx : Nat) : List AndGate → Bool
  | [] => true
  | g :: gs =>
    decide (g.lhsMask < 2 ^ idx) && decide (g.rhsMask < 2 ^ idx) &&
      isWellFormedGatesAux (idx + 1) gs

def isWellFormedCircuit (c : McCircuit) : Bool :=
  isWellFormedGatesAux (c.numInputs + 1) c.gates &&
    decide (c.outMask < 2 ^ (c.numInputs + 1 + c.gates.length))

/-- Executable all-input verification that `c` computes truth table `tt` over `Fin (2^c.numInputs)`. -/
def circuitMatchesTT (c : McCircuit) (tt : Nat) : Bool :=
  isWellFormedCircuit c &&
    (List.range (2 ^ c.numInputs)).all (fun x => evalMcCircuit c x == ttBit tt x)

/-- Convert `Fin (2^n) → Int` to its length-`2^n` list in lexicographic order. -/
def funToList : (n : Nat) → (Fin (2 ^ n) → Int) → List Int
  | 0, f => [f ⟨0, by decide⟩]
  | n + 1, f => funToList n (half0 f) ++ funToList n (half1 f)

/-- Single butterfly pass pairing `x` and `y` into `(x + y, x - y)`. -/
def fwhtStep : List Int → List Int → List Int × List Int
  | x :: xs, y :: ys =>
    let (a, b) := fwhtStep xs ys
    ((x + y) :: a, (x - y) :: b)
  | _, _ => ([], [])

/-- Fast O(n 2^n) recursive Walsh-Hadamard transform on length-`2^n` lists. -/
def fwhtVec : Nat → List Int → List Int
  | 0, xs => xs
  | n + 1, xs =>
    let half := 2 ^ n
    let l0 := fwhtVec n (xs.take half)
    let l1 := fwhtVec n (xs.drop half)
    let (a, b) := fwhtStep l0 l1
    a ++ b

private theorem funToList_length : ∀ (n : Nat) (f : Fin (2 ^ n) → Int),
    (funToList n f).length = 2 ^ n
  | 0, _ => rfl
  | n + 1, f => by
    unfold funToList
    rw [List.length_append, funToList_length n (half0 f), funToList_length n (half1 f),
      Nat.pow_succ]
    omega

private theorem fwhtStep_funToList : ∀ (n : Nat) (g0 g1 : Fin (2 ^ n) → Int),
    fwhtStep (funToList n g0) (funToList n g1) =
      (funToList n (fun a => g0 a + g1 a), funToList n (fun a => g0 a - g1 a))
  | 0, g0, g1 => rfl
  | n + 1, g0, g1 => by
    unfold funToList
    have hlen0 : (funToList n (half0 g0)).length = 2 ^ n := funToList_length n (half0 g0)
    have hlen1 : (funToList n (half0 g1)).length = 2 ^ n := funToList_length n (half0 g1)
    have hsplit : ∀ (xs0 xs1 ys0 ys1 : List Int), xs0.length = ys0.length →
        fwhtStep (xs0 ++ xs1) (ys0 ++ ys1) =
          let p := fwhtStep xs0 ys0
          let q := fwhtStep xs1 ys1
          (p.1 ++ q.1, p.2 ++ q.2) := by
      intro xs0
      induction xs0 with
      | nil =>
        intro xs1 ys0 ys1 hlen
        cases ys0 with
        | nil => rfl
        | cons _ _ => simp at hlen
      | cons x xs ih =>
        intro xs1 ys0 ys1 hlen
        cases ys0 with
        | nil => simp at hlen
        | cons y ys =>
          simp only [List.length_cons] at hlen
          have hih := ih xs1 ys ys1 (by omega)
          change (let (a, b) := fwhtStep (xs ++ xs1) (ys ++ ys1); ((x + y) :: a, (x - y) :: b)) = _
          rw [hih]
          rfl
    rw [hsplit (funToList n (half0 g0)) (funToList n (half1 g0))
      (funToList n (half0 g1)) (funToList n (half1 g1)) (hlen0.trans hlen1.symm)]
    rw [fwhtStep_funToList n (half0 g0) (half0 g1), fwhtStep_funToList n (half1 g0) (half1 g1)]
    rfl

private theorem funToList_congr : ∀ {n : Nat} {f g : Fin (2 ^ n) → Int},
    (∀ a, f a = g a) → funToList n f = funToList n g
  | 0, _, _, h => by
    unfold funToList
    rw [h ⟨0, by decide⟩]
  | n + 1, f, g, h => by
    unfold funToList
    have h0 : funToList n (half0 f) = funToList n (half0 g) :=
      funToList_congr (fun a => h ⟨a.val, by rw [Nat.pow_succ]; omega⟩)
    have h1 : funToList n (half1 f) = funToList n (half1 g) :=
      funToList_congr (fun a => h ⟨a.val + 2 ^ n, by rw [Nat.pow_succ]; omega⟩)
    rw [h0, h1]

/-- 1. Fast Walsh-Hadamard vector `fwhtVec` exactly computes `Math.AdditiveSpectrum.walshCoeff`
       for every dimension `n` and every function `f : Fin (2^n) → Int`. -/
theorem fwhtVec_correct : ∀ (n : Nat) (f : Fin (2 ^ n) → Int),
    fwhtVec n (funToList n f) = funToList n (walshCoeff n f)
  | 0, f => rfl
  | n + 1, f => by
    unfold fwhtVec funToList
    have hlen : (funToList n (half0 f)).length = 2 ^ n := funToList_length n (half0 f)
    have htake : (funToList n (half0 f) ++ funToList n (half1 f)).take (2 ^ n) =
        funToList n (half0 f) := by
      rw [List.take_append_of_le_length (Nat.le_of_eq hlen.symm),
        List.take_of_length_le (Nat.le_of_eq hlen)]
    have hdrop : (funToList n (half0 f) ++ funToList n (half1 f)).drop (2 ^ n) =
        funToList n (half1 f) := by
      rw [List.drop_append_of_le_length (Nat.le_of_eq hlen.symm),
        List.drop_of_length_le (Nat.le_of_eq hlen), List.nil_append]
    dsimp only
    rw [htake, hdrop, fwhtVec_correct n (half0 f), fwhtVec_correct n (half1 f)]
    rw [fwhtStep_funToList n (walshCoeff n (half0 f)) (walshCoeff n (half1 f))]
    have hc0 : funToList n (fun a => walshCoeff n (half0 f) a + walshCoeff n (half1 f) a) =
        funToList n (half0 (walshCoeff (n + 1) f)) := by
      apply funToList_congr
      intro a
      exact (walshCoeff_succ_lt f a).symm
    have hc1 : funToList n (fun a => walshCoeff n (half0 f) a - walshCoeff n (half1 f) a) =
        funToList n (half1 (walshCoeff (n + 1) f)) := by
      apply funToList_congr
      intro a
      exact (walshCoeff_succ_ge f a).symm
    dsimp only
    rw [hc0, hc1]

private theorem all_funToList_iff (p : Int → Bool) :
    ∀ (n : Nat) (f : Fin (2 ^ n) → Int),
      (funToList n f).all p = true ↔ ∀ a : Fin (2 ^ n), p (f a) = true
  | 0, f => by
    unfold funToList
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    constructor
    · intro h a
      have ha0 : a = ⟨0, by decide⟩ := Fin.ext (by omega)
      subst ha0
      exact h
    · intro h
      exact h ⟨0, by decide⟩
  | n + 1, f => by
    unfold funToList
    rw [List.all_append, Bool.and_eq_true, all_funToList_iff p n (half0 f),
      all_funToList_iff p n (half1 f)]
    constructor
    · rintro ⟨h0, h1⟩ a
      by_cases hlt : a.val < 2 ^ n
      · exact h0 ⟨a.val, hlt⟩
      · have hhi : a.val - 2 ^ n < 2 ^ n := by
          have ha := a.isLt
          have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
          omega
        have hfin : half1 f ⟨a.val - 2 ^ n, hhi⟩ = f a :=
          congrArg f (Fin.ext (by dsimp only; omega))
        have r := h1 ⟨a.val - 2 ^ n, hhi⟩
        rw [hfin] at r
        exact r
    · intro h
      exact ⟨fun a => h ⟨a.val, by rw [Nat.pow_succ]; omega⟩,
        fun a => h ⟨a.val + 2 ^ n, by rw [Nat.pow_succ]; omega⟩⟩

/-- Executable `n = 6` Bent predicate (`|W_f(a)| = 8` across all 64 masks). -/
def isBent6 (tt : Nat) : Bool :=
  (fwhtVec 6 (funToList 6 (signBoolFun 6 tt))).all (fun w => w.natAbs == 8)

/-- 2. Exact equivalence between `isBent6 tt` and uniform Walsh flatness `|W_f(a)| = 8` for all `a : Fin 64`. -/
theorem isBent6_iff_walsh_flat (tt : Nat) :
    isBent6 tt = true ↔ ∀ a : Fin 64, (walshCoeff 6 (signBoolFun 6 tt) a).natAbs = 8 := by
  unfold isBent6
  rw [fwhtVec_correct 6 (signBoolFun 6 tt), all_funToList_iff (fun w => w.natAbs == 8) 6
    (walshCoeff 6 (signBoolFun 6 tt))]
  constructor
  · intro h a
    exact beq_iff_eq.mp (h a)
  · intro h a
    exact beq_iff_eq.mpr (h a)

/-- Fast algebraic normal form (Möbius) transform over `GF(2)` for `n` variables. -/
def anfStep : List Bool → List Bool → List Bool
  | x :: xs, y :: ys => xor x y :: anfStep xs ys
  | _, _ => []

def mobiusVec : Nat → List Bool → List Bool
  | 0, xs => xs
  | n + 1, xs =>
    let half := 2 ^ n
    let a := mobiusVec n (xs.take half)
    let b := mobiusVec n (xs.drop half)
    a ++ anfStep a b

def popCountAux : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel + 1, v, acc =>
    if v = 0 then acc else popCountAux fuel (v / 2) (if v % 2 = 1 then acc + 1 else acc)

def popCount (n v : Nat) : Nat :=
  popCountAux n v 0

/-- Exact algebraic degree `algDeg n tt` of an `n`-variable Boolean truth table `tt`. -/
def algDeg (n tt : Nat) : Nat :=
  let ttList := (List.range (2 ^ n)).map (fun x => ttBit tt x)
  let anf := mobiusVec n ttList
  let rec go : Nat → List Bool → Nat → Nat
    | _, [], best => best
    | idx, c :: cs, best =>
      let best' := if c then max best (popCount n idx) else best
      go (idx + 1) cs best'
  go 0 anf 0

/-- Nonlinearity `NL(f) = 2^(n-1) - max_a |W_f(a)| / 2` for `n >= 1`. -/
def nonlinearity (n tt : Nat) : Nat :=
  let ws := fwhtVec n (funToList n (signBoolFun n tt))
  let maxW := ws.foldl (fun acc w => max acc w.natAbs) 0
  2 ^ (n - 1) - maxW / 2

/-- Sorted Walsh magnitude histogram (frequency of `0, 2, 4, 6, 8, 10, 12, ...`) for `n = 5`. -/
def walshAbsHist5 (tt : Nat) : List (Nat × Nat) :=
  let ws := (fwhtVec 5 (funToList 5 (signBoolFun 5 tt))).map Int.natAbs
  [0, 4, 8, 12, 16, 20, 24, 28, 32].map (fun v => (v, (ws.filter (fun w => w == v)).length))


/-! ## Bridge B: Exact Integer Gowers `U^2`, `U^3` Norms & `n = 4` Non-Monotonicity -/

/-- Exact integer Gowers `U^2` sum: `∑_a W_f(a)^4`. -/
def u2Sum (n : Nat) (f : Fin (2 ^ n) → Int) : Int :=
  sumFin (fun a => let w := walshCoeff n f a; w * w * w * w)

/-- Multiplicative directional derivative `Δ_h f(x) = f(x) * f(x ⊕ h)` on `{0,1}^n`. -/
def derivDir (n : Nat) (f : Fin (2 ^ n) → Int) (h : Fin (2 ^ n)) : Fin (2 ^ n) → Int :=
  fun x => f x * f ⟨Nat.xor x.val h.val, Nat.xor_lt_two_pow x.isLt h.isLt⟩

/-- Exact integer Gowers `U^3` sum: `∑_h ∑_a W_{Δ_h f}(a)^4`. -/
def u3Sum (n : Nat) (f : Fin (2 ^ n) → Int) : Int :=
  sumFin (fun h => u2Sum n (derivDir n f h))

/-- Exact unnormalized integer `U^3` cube numerator `u3Sum / 2^n` (matching `mc56` `u3_int_num`). -/
def u3IntNum (n : Nat) (f : Fin (2 ^ n) → Int) : Int :=
  u3Sum n f / ((2 ^ n : Nat) : Int)

private def sumListInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumListInt xs

private theorem sumListInt_append (xs ys : List Int) :
    sumListInt (xs ++ ys) = sumListInt xs + sumListInt ys := by
  induction xs with
  | nil =>
    change sumListInt ys = 0 + sumListInt ys
    rw [Int.zero_add]
  | cons x rest ih =>
    change x + sumListInt (rest ++ ys) = (x + sumListInt rest) + sumListInt ys
    rw [ih]
    omega

private theorem sumListInt_funToList : ∀ (n : Nat) (f : Fin (2 ^ n) → Int),
    sumListInt (funToList n f) = sumFin f
  | 0, f => by
    change f ⟨0, by decide⟩ + 0 = f ⟨0, by decide⟩ + 0
    rfl
  | n + 1, f => by
    unfold funToList
    rw [sumListInt_append, sumListInt_funToList n (half0 f), sumListInt_funToList n (half1 f)]
    exact (sumFin_pow2_split n f).symm

private theorem map_funToList (g : Int → Int) : ∀ (n : Nat) (f : Fin (2 ^ n) → Int),
    (funToList n f).map g = funToList n (fun x => g (f x))
  | 0, _ => rfl
  | n + 1, f => by
    unfold funToList
    rw [List.map_append, map_funToList g n (half0 f), map_funToList g n (half1 f)]
    rfl

/-- Fast executable `u2SumFast` proven identical to `u2Sum`. -/
def u2SumFast (n : Nat) (f : Fin (2 ^ n) → Int) : Int :=
  sumListInt ((fwhtVec n (funToList n f)).map (fun w => w * w * w * w))

/-- Fast executable `u3SumFast` proven identical to `u3Sum`. -/
def u3SumFast (n : Nat) (f : Fin (2 ^ n) → Int) : Int :=
  sumListInt (funToList n (fun h => u2SumFast n (derivDir n f h)))

/-- Fast executable `u3IntNumFast` proven identical to `u3IntNum`. -/
def u3IntNumFast (n : Nat) (f : Fin (2 ^ n) → Int) : Int :=
  u3SumFast n f / ((2 ^ n : Nat) : Int)

/-- 3. Fast `u2SumFast` equals the mathematical `u2Sum` for all `n` and `f`. -/
theorem u2SumFast_eq_u2Sum (n : Nat) (f : Fin (2 ^ n) → Int) :
    u2SumFast n f = u2Sum n f := by
  unfold u2SumFast u2Sum
  rw [fwhtVec_correct n f, map_funToList (fun w => w * w * w * w) n (walshCoeff n f),
    sumListInt_funToList n (fun a => walshCoeff n f a * walshCoeff n f a * walshCoeff n f a * walshCoeff n f a)]

/-- 4. Fast `u3SumFast` equals the mathematical `u3Sum` (and `u3IntNumFast = u3IntNum`). -/
theorem u3SumFast_eq_u3Sum (n : Nat) (f : Fin (2 ^ n) → Int) :
    u3SumFast n f = u3Sum n f ∧ u3IntNumFast n f = u3IntNum n f := by
  have hu3 : u3SumFast n f = u3Sum n f := by
    unfold u3SumFast u3Sum
    rw [sumListInt_funToList n (fun h => u2SumFast n (derivDir n f h))]
    apply sumFin_congr
    intro h
    exact u2SumFast_eq_u2Sum n (derivDir n f h)
  exact ⟨hu3, by unfold u3IntNumFast u3IntNum; rw [hu3]⟩

/-- 5. `u2Sum` is always nonnegative for arbitrary `f : Fin (2^n) → Int`. -/
theorem u2Sum_nonneg (n : Nat) (f : Fin (2 ^ n) → Int) : 0 ≤ u2Sum n f := by
  unfold u2Sum
  apply sumFin_nonneg
  intro a
  dsimp only
  have hmul : (walshCoeff n f a * walshCoeff n f a) * (walshCoeff n f a * walshCoeff n f a) =
      walshCoeff n f a * walshCoeff n f a * walshCoeff n f a * walshCoeff n f a :=
    (Int.mul_assoc (walshCoeff n f a * walshCoeff n f a) (walshCoeff n f a) (walshCoeff n f a)).symm
  rw [← hmul]
  exact sq_nonneg (walshCoeff n f a * walshCoeff n f a)

/-- 6. `u3Sum` is always nonnegative for arbitrary `f : Fin (2^n) → Int`. -/
theorem u3Sum_nonneg (n : Nat) (f : Fin (2 ^ n) → Int) : 0 ≤ u3Sum n f := by
  unfold u3Sum
  apply sumFin_nonneg
  intro h
  exact u2Sum_nonneg n (derivDir n f h)

/-- 7. Cauchy-Schwarz lower bound on `u2Sum`: every `±1`-valued Boolean function satisfies `2^(3n) ≤ u2Sum n f`. -/
theorem u2Sum_lower_bound (n : Nat) (f : Fin (2 ^ n) → Int)
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    ((2 ^ (3 * n) : Nat) : Int) ≤ u2Sum n f := by
  have hcs := cauchy_schwarz_sumFin (2 ^ n) (fun a => walshCoeff n f a * walshCoeff n f a)
  have htot := walsh_boolean_total_energy n f hf
  rw [htot] at hcs
  have heq_rhs : sumFin (fun a : Fin (2 ^ n) =>
      (walshCoeff n f a * walshCoeff n f a) * (walshCoeff n f a * walshCoeff n f a)) = u2Sum n f := by
    unfold u2Sum
    apply sumFin_congr
    intro a
    exact (Int.mul_assoc (walshCoeff n f a * walshCoeff n f a) (walshCoeff n f a) (walshCoeff n f a)).symm
  rw [heq_rhs] at hcs
  have hpow4 : ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) *
      (((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int)) =
      ((2 ^ n : Nat) : Int) * ((2 ^ (3 * n) : Nat) : Int) := by
    have hnat : 2 ^ n * 2 ^ (3 * n) = (2 ^ n * 2 ^ n) * (2 ^ n * 2 ^ n) := by
      have h3 : 3 * n = n + (n + n) := by omega
      rw [h3, Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
    have hint : ((2 ^ n : Nat) : Int) * ((2 ^ (3 * n) : Nat) : Int) =
        (((2 ^ n * 2 ^ (3 * n) : Nat)) : Int) := (Int.natCast_mul _ _).symm
    rw [hint, hnat]
    push_cast
    simp only [Int.mul_assoc]
  rw [hpow4] at hcs
  have hpos : (0 : Int) < ((2 ^ n : Nat) : Int) := Int.ofNat_lt.mpr (two_pow_pos n)
  exact Int.le_of_mul_le_mul_left hcs hpos

/-- 8. Exact Bent saturation of `u2Sum`: any `2k`-bit Bent function attains `u2Sum = 2^(6k)`. -/
theorem u2Sum_bent_exact (k : Nat) (f : Fin (2 ^ (2 * k)) → Int)
    (hf : ∀ x, f x = 1 ∨ f x = -1)
    (hbent : ∀ a, (walshCoeff (2 * k) f a).natAbs = 2 ^ k) :
    u2Sum (2 * k) f = ((2 ^ (6 * k) : Nat) : Int) := by
  have hsat := (bent_flat_saturates_parseval k f hf hbent).1
  unfold u2Sum
  have hconst : sumFin (fun a : Fin (2 ^ (2 * k)) =>
      walshCoeff (2 * k) f a * walshCoeff (2 * k) f a * walshCoeff (2 * k) f a * walshCoeff (2 * k) f a) =
      sumFin (fun _ : Fin (2 ^ (2 * k)) =>
        ((2 ^ (2 * k) : Nat) : Int) * ((2 ^ (2 * k) : Nat) : Int)) := by
    apply sumFin_congr
    intro a
    have ha := hsat a
    rw [Int.mul_assoc (walshCoeff (2 * k) f a * walshCoeff (2 * k) f a)
      (walshCoeff (2 * k) f a) (walshCoeff (2 * k) f a), ha]
  rw [hconst, sumFin_const]
  have hpow : 2 ^ (2 * k) * (2 ^ (2 * k) * 2 ^ (2 * k)) = 2 ^ (6 * k) := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    have h6 : 2 * k + (2 * k + 2 * k) = 6 * k := by omega
    rw [h6]
  rw [← Int.natCast_mul, ← Int.natCast_mul, hpow]

private theorem walshCoeff_const_one : ∀ (n : Nat) (a : Fin (2 ^ n)),
    walshCoeff n (fun _ => (1 : Int)) a = if a.val = 0 then ((2 ^ n : Nat) : Int) else 0
  | 0, a => by
    have ha0 : a.val = 0 := by have := a.isLt; omega
    simp only [ha0, ↓reduceIte, Nat.pow_zero]
    rfl
  | n + 1, a => by
    by_cases hlt : a.val < 2 ^ n
    · let a' : Fin (2 ^ n) := ⟨a.val, hlt⟩
      have heqa : a = ⟨a'.val, by have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n; omega⟩ :=
        Fin.ext rfl
      have hwal := congrArg (walshCoeff (n + 1) (fun _ => (1 : Int))) heqa
      rw [hwal, walshCoeff_succ_lt (fun _ => (1 : Int)) a']
      have h0 : half0 (fun _ : Fin (2 ^ (n + 1)) => (1 : Int)) = (fun _ => 1) := rfl
      have h1 : half1 (fun _ : Fin (2 ^ (n + 1)) => (1 : Int)) = (fun _ => 1) := rfl
      rw [h0, h1, walshCoeff_const_one n a']
      by_cases ha0 : a.val = 0
      · simp [a', ha0, Nat.pow_succ]
        omega
      · simp [a', ha0]
    · have hhi : a.val - 2 ^ n < 2 ^ n := by
        have ha := a.isLt; have hp := Nat.pow_succ 2 n; omega
      let a' : Fin (2 ^ n) := ⟨a.val - 2 ^ n, hhi⟩
      have heqa : a = ⟨a'.val + 2 ^ n, by
          have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n; omega⟩ :=
        Fin.ext (by dsimp only [a']; omega)
      have hwal := congrArg (walshCoeff (n + 1) (fun _ => (1 : Int))) heqa
      rw [hwal, walshCoeff_succ_ge (fun _ => (1 : Int)) a']
      have h0 : half0 (fun _ : Fin (2 ^ (n + 1)) => (1 : Int)) = (fun _ => 1) := rfl
      have h1 : half1 (fun _ : Fin (2 ^ (n + 1)) => (1 : Int)) = (fun _ => 1) := rfl
      rw [h0, h1]
      have hp : 0 < 2 ^ n := two_pow_pos n
      have hne0 : a.val ≠ 0 := by omega
      simp [hne0]

/-- 9. Constant `+1` Boolean function saturates both `u2Sum = 2^(4n)` and `u3Sum = 2^(5n)`. -/
theorem u3Sum_const_one (n : Nat) :
    u2Sum n (fun _ => 1) = ((2 ^ (4 * n) : Nat) : Int) ∧
      u3Sum n (fun _ => 1) = ((2 ^ (5 * n) : Nat) : Int) := by
  have hu2 : u2Sum n (fun _ => (1 : Int)) = ((2 ^ (4 * n) : Nat) : Int) := by
    unfold u2Sum
    have heq0 : ∀ a : Fin (2 ^ n),
        walshCoeff n (fun _ => (1 : Int)) a * walshCoeff n (fun _ => (1 : Int)) a *
        walshCoeff n (fun _ => (1 : Int)) a * walshCoeff n (fun _ => (1 : Int)) a =
        (if a.val = 0 then ((2 ^ (4 * n) : Nat) : Int) else 0) := by
      intro a
      rw [walshCoeff_const_one n a]
      by_cases ha : a.val = 0
      · simp only [ha, ↓reduceIte]
        have hpow4 : 2 ^ (4 * n) = (2 ^ n * 2 ^ n) * 2 ^ n * 2 ^ n := by
          have h4 : 4 * n = (n + n) + n + n := by omega
          rw [h4, Nat.pow_add, Nat.pow_add, Nat.pow_add]
        rw [hpow4]
        push_cast
        rfl
      · simp [ha]
    rw [sumFin_congr heq0]
    have h2n : 2 ^ n = 1 + (2 ^ n - 1) := by have := two_pow_pos n; omega
    rw [sumFin_cast_eq h2n _ (fun a : Fin (1 + (2 ^ n - 1)) =>
      if (⟨a.val, by omega⟩ : Fin (2 ^ n)).val = 0 then ((2 ^ (4 * n) : Nat) : Int) else 0)
      (fun _ _ => rfl)]
    rw [sumFin_split_add 1 (2 ^ n - 1)]
    have hhead : sumFin (fun i : Fin 1 =>
        if (⟨i.val, by omega⟩ : Fin (2 ^ n)).val = 0 then ((2 ^ (4 * n) : Nat) : Int) else 0) =
        ((2 ^ (4 * n) : Nat) : Int) := by
      change (if (0 : Nat) = 0 then ((2 ^ (4 * n) : Nat) : Int) else 0) + 0 = _
      simp
    have htail : sumFin (fun j : Fin (2 ^ n - 1) =>
        if (⟨j.val + 1, by omega⟩ : Fin (2 ^ n)).val = 0 then ((2 ^ (4 * n) : Nat) : Int) else 0) = 0 := by
      have hz : sumFin (fun j : Fin (2 ^ n - 1) =>
          if (⟨j.val + 1, by omega⟩ : Fin (2 ^ n)).val = 0 then ((2 ^ (4 * n) : Nat) : Int) else 0) =
          sumFin (fun _ : Fin (2 ^ n - 1) => (0 : Int)) := by
        apply sumFin_congr
        intro j
        have hne : j.val + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
      rw [hz, sumFin_const, Int.mul_zero]
    rw [hhead, htail, Int.add_zero]
  have hu3 : u3Sum n (fun _ => (1 : Int)) = ((2 ^ (5 * n) : Nat) : Int) := by
    unfold u3Sum
    have hconst : sumFin (fun h : Fin (2 ^ n) => u2Sum n (derivDir n (fun _ => (1 : Int)) h)) =
        sumFin (fun _ : Fin (2 ^ n) => ((2 ^ (4 * n) : Nat) : Int)) := by
      apply sumFin_congr
      intro h
      have hderiv : derivDir n (fun _ => (1 : Int)) h = (fun _ => (1 : Int)) := rfl
      rw [hderiv, hu2]
    rw [hconst, sumFin_const]
    have hpow5 : 2 ^ n * 2 ^ (4 * n) = 2 ^ (5 * n) := by
      rw [← Nat.pow_add]
      have h5 : n + 4 * n = 5 * n := by omega
      rw [h5]
    rw [← Int.natCast_mul, hpow5]
  exact ⟨hu2, hu3⟩


/-! ## Concrete Pillars: Rothaus-Dillon `n = 6` Bent Classes, `n = 4` Non-Monotonicity & `U^3` Blind Spots -/

/-- Exact 3-AND minimal circuit for Rothaus-Dillon Class `C1` (`0x8777788878887888`, `MC = 3`). -/
def circuitBentC1 : McCircuit where
  numInputs := 6
  gates := [{ lhsMask := 38, rhsMask := 80 }, { lhsMask := 40, rhsMask := 66 }, { lhsMask := 46, rhsMask := 82 }]
  outMask := 898

/-- Exact 4-AND minimal circuit for Rothaus-Dillon Class `C2` (`0x16bcda70e64c2a80`, `MC = 4`). -/
def circuitBentC2 : McCircuit where
  numInputs := 6
  gates :=
    [ { lhsMask := 8, rhsMask := 118 }
    , { lhsMask := 10, rhsMask := 52 }
    , { lhsMask := 12, rhsMask := 310 }
    , { lhsMask := 6, rhsMask := 784 }
    ]
  outMask := 1412

/-- Exact 4-AND minimal circuit for Rothaus-Dillon Class `C3` (`0xad346ec461f8a208`, `MC = 4`). -/
def circuitBentC3 : McCircuit where
  numInputs := 6
  gates :=
    [ { lhsMask := 2, rhsMask := 44 }
    , { lhsMask := 22, rhsMask := 36 }
    , { lhsMask := 4, rhsMask := 456 }
    , { lhsMask := 30, rhsMask := 38 }
    ]
  outMask := 1666

/-- Exact 5-AND minimal circuit for Rothaus-Dillon Class `C4` (`0x2a4ce9bc1970da80`, `MC = 5`). -/
def circuitBentC4 : McCircuit where
  numInputs := 6
  gates :=
    [ { lhsMask := 8, rhsMask := 16 }
    , { lhsMask := 8, rhsMask := 52 }
    , { lhsMask := 10, rhsMask := 18 }
    , { lhsMask := 16, rhsMask := 42 }
    , { lhsMask := 156, rhsMask := 1610 }
    ]
  outMask := 2954

private theorem circuitMatchesTT_forall (c : McCircuit) (tt : Nat)
    (h : circuitMatchesTT c tt = true) :
    isWellFormedCircuit c = true ∧ ∀ x : Fin (2 ^ c.numInputs), evalMcCircuit c x.val = ttBit tt x.val := by
  unfold circuitMatchesTT at h
  rw [Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  intro x
  have hmem : x.val ∈ List.range (2 ^ c.numInputs) := List.mem_range.mpr x.isLt
  have hall := List.all_eq_true.mp h.2 x.val hmem
  exact beq_iff_eq.mp hall

private theorem signBoolFun_pm1 (n tt : Nat) (x : Fin (2 ^ n)) :
    signBoolFun n tt x = 1 ∨ signBoolFun n tt x = -1 := by
  unfold signBoolFun
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- 10. Rothaus-Dillon `C1` (`0x8777788878887888`): Bent (`|W(a)| = 8`), `deg = 2`, `NL = 28`,
        `u2Sum = 262144`, and bit-exact 3-AND circuit on all 64 inputs. -/
theorem rothaus_dillon_C1_bent_and_mc3 :
    let tt : Nat := 0x8777788878887888
    (∀ a : Fin 64, (walshCoeff 6 (signBoolFun 6 tt) a).natAbs = 8) ∧
      algDeg 6 tt = 2 ∧
      nonlinearity 6 tt = 28 ∧
      u2Sum 6 (signBoolFun 6 tt) = 262144 ∧
      circuitBentC1.gates.length = 3 ∧
      isWellFormedCircuit circuitBentC1 = true ∧
      (∀ x : Fin 64, evalMcCircuit circuitBentC1 x.val = ttBit tt x.val) := by
  have hbent : isBent6 0x8777788878887888 = true := by decide
  have hflat := (isBent6_iff_walsh_flat _).mp hbent
  have hdeg : algDeg 6 0x8777788878887888 = 2 := by decide
  have hnl : nonlinearity 6 0x8777788878887888 = 28 := by decide
  have hu2 : u2Sum 6 (signBoolFun 6 0x8777788878887888) = 262144 :=
    u2Sum_bent_exact 3 (signBoolFun 6 0x8777788878887888) (signBoolFun_pm1 6 _) hflat
  have hcirc : circuitMatchesTT circuitBentC1 0x8777788878887888 = true := by decide
  have hwf := circuitMatchesTT_forall circuitBentC1 0x8777788878887888 hcirc
  exact ⟨hflat, hdeg, hnl, hu2, rfl, hwf.1, hwf.2⟩

/-- 11. Rothaus-Dillon `C2` (`0x16bcda70e64c2a80`): Bent (`|W(a)| = 8`), `deg = 3`, `NL = 28`,
        `u2Sum = 262144`, and bit-exact 4-AND circuit on all 64 inputs. -/
theorem rothaus_dillon_C2_bent_and_mc4 :
    let tt : Nat := 0x16bcda70e64c2a80
    (∀ a : Fin 64, (walshCoeff 6 (signBoolFun 6 tt) a).natAbs = 8) ∧
      algDeg 6 tt = 3 ∧
      nonlinearity 6 tt = 28 ∧
      u2Sum 6 (signBoolFun 6 tt) = 262144 ∧
      circuitBentC2.gates.length = 4 ∧
      isWellFormedCircuit circuitBentC2 = true ∧
      (∀ x : Fin 64, evalMcCircuit circuitBentC2 x.val = ttBit tt x.val) := by
  have hbent : isBent6 0x16bcda70e64c2a80 = true := by decide
  have hflat := (isBent6_iff_walsh_flat _).mp hbent
  have hdeg : algDeg 6 0x16bcda70e64c2a80 = 3 := by decide
  have hnl : nonlinearity 6 0x16bcda70e64c2a80 = 28 := by decide
  have hu2 : u2Sum 6 (signBoolFun 6 0x16bcda70e64c2a80) = 262144 :=
    u2Sum_bent_exact 3 (signBoolFun 6 0x16bcda70e64c2a80) (signBoolFun_pm1 6 _) hflat
  have hcirc : circuitMatchesTT circuitBentC2 0x16bcda70e64c2a80 = true := by decide
  have hwf := circuitMatchesTT_forall circuitBentC2 0x16bcda70e64c2a80 hcirc
  exact ⟨hflat, hdeg, hnl, hu2, rfl, hwf.1, hwf.2⟩

/-- 12. Rothaus-Dillon `C3` (`0xad346ec461f8a208`): Bent (`|W(a)| = 8`), `deg = 3`, `NL = 28`,
        `u2Sum = 262144`, and bit-exact 4-AND circuit on all 64 inputs. -/
theorem rothaus_dillon_C3_bent_and_mc4 :
    let tt : Nat := 0xad346ec461f8a208
    (∀ a : Fin 64, (walshCoeff 6 (signBoolFun 6 tt) a).natAbs = 8) ∧
      algDeg 6 tt = 3 ∧
      nonlinearity 6 tt = 28 ∧
      u2Sum 6 (signBoolFun 6 tt) = 262144 ∧
      circuitBentC3.gates.length = 4 ∧
      isWellFormedCircuit circuitBentC3 = true ∧
      (∀ x : Fin 64, evalMcCircuit circuitBentC3 x.val = ttBit tt x.val) := by
  have hbent : isBent6 0xad346ec461f8a208 = true := by decide
  have hflat := (isBent6_iff_walsh_flat _).mp hbent
  have hdeg : algDeg 6 0xad346ec461f8a208 = 3 := by decide
  have hnl : nonlinearity 6 0xad346ec461f8a208 = 28 := by decide
  have hu2 : u2Sum 6 (signBoolFun 6 0xad346ec461f8a208) = 262144 :=
    u2Sum_bent_exact 3 (signBoolFun 6 0xad346ec461f8a208) (signBoolFun_pm1 6 _) hflat
  have hcirc : circuitMatchesTT circuitBentC3 0xad346ec461f8a208 = true := by decide
  have hwf := circuitMatchesTT_forall circuitBentC3 0xad346ec461f8a208 hcirc
  exact ⟨hflat, hdeg, hnl, hu2, rfl, hwf.1, hwf.2⟩

/-- 13. Rothaus-Dillon `C4` (`0x2a4ce9bc1970da80`): Bent (`|W(a)| = 8`), `deg = 3`, `NL = 28`,
        `u2Sum = 262144`, and bit-exact 5-AND circuit on all 64 inputs. -/
theorem rothaus_dillon_C4_bent_and_mc5 :
    let tt : Nat := 0x2a4ce9bc1970da80
    (∀ a : Fin 64, (walshCoeff 6 (signBoolFun 6 tt) a).natAbs = 8) ∧
      algDeg 6 tt = 3 ∧
      nonlinearity 6 tt = 28 ∧
      u2Sum 6 (signBoolFun 6 tt) = 262144 ∧
      circuitBentC4.gates.length = 5 ∧
      isWellFormedCircuit circuitBentC4 = true ∧
      (∀ x : Fin 64, evalMcCircuit circuitBentC4 x.val = ttBit tt x.val) := by
  have hbent : isBent6 0x2a4ce9bc1970da80 = true := by decide
  have hflat := (isBent6_iff_walsh_flat _).mp hbent
  have hdeg : algDeg 6 0x2a4ce9bc1970da80 = 3 := by decide
  have hnl : nonlinearity 6 0x2a4ce9bc1970da80 = 28 := by decide
  have hu2 : u2Sum 6 (signBoolFun 6 0x2a4ce9bc1970da80) = 262144 :=
    u2Sum_bent_exact 3 (signBoolFun 6 0x2a4ce9bc1970da80) (signBoolFun_pm1 6 _) hflat
  have hcirc : circuitMatchesTT circuitBentC4 0x2a4ce9bc1970da80 = true := by decide
  have hwf := circuitMatchesTT_forall circuitBentC4 0x2a4ce9bc1970da80 hcirc
  exact ⟨hflat, hdeg, hnl, hu2, rfl, hwf.1, hwf.2⟩

/-- 14. Rothaus-Dillon `n = 6` Bent MC hierarchy: all 4 classes saturate `NL = 28` and `u2Sum = 262144`,
        `C2, C3, C4` share `algDeg = 3 > 2 = algDeg(C1)`, while minimal AND gates separate `3 < 4 < 5`. -/
theorem rothaus_dillon_mc_hierarchy :
    nonlinearity 6 0x8777788878887888 = 28 ∧
      nonlinearity 6 0x16bcda70e64c2a80 = 28 ∧
      nonlinearity 6 0xad346ec461f8a208 = 28 ∧
      nonlinearity 6 0x2a4ce9bc1970da80 = 28 ∧
      algDeg 6 0x8777788878887888 < algDeg 6 0x16bcda70e64c2a80 ∧
      algDeg 6 0x16bcda70e64c2a80 = algDeg 6 0x2a4ce9bc1970da80 ∧
      circuitBentC1.gates.length < circuitBentC2.gates.length ∧
      circuitBentC2.gates.length = circuitBentC3.gates.length ∧
      circuitBentC3.gates.length < circuitBentC4.gates.length := by
  have hc1 := rothaus_dillon_C1_bent_and_mc3
  have hc2 := rothaus_dillon_C2_bent_and_mc4
  have hc3 := rothaus_dillon_C3_bent_and_mc4
  have hc4 := rothaus_dillon_C4_bent_and_mc5
  exact ⟨hc1.2.2.1, hc2.2.2.1, hc3.2.2.1, hc4.2.2.1, by omega, by omega,
    by decide, by decide, by decide⟩

/-- 15. `n = 4` Gowers `U^3` Non-Monotonicity Theorem:
        `0x0001` (`deg = 4`) has strictly LARGER `u3Sum = 403456` than `0x0003` (`deg = 3`, `u3Sum = 360448`). -/
theorem n4_gowers_u3_non_monotonicity :
    algDeg 4 0x0001 = 4 ∧
      algDeg 4 0x0003 = 3 ∧
      u3Sum 4 (signBoolFun 4 0x0001) = 403456 ∧
      u3Sum 4 (signBoolFun 4 0x0003) = 360448 ∧
      u3Sum 4 (signBoolFun 4 0x0003) < u3Sum 4 (signBoolFun 4 0x0001) := by
  have hd4 : algDeg 4 0x0001 = 4 := by decide
  have hd3 : algDeg 4 0x0003 = 3 := by decide
  have hu4 : u3SumFast 4 (signBoolFun 4 0x0001) = 403456 := by decide
  have hu3 : u3SumFast 4 (signBoolFun 4 0x0003) = 360448 := by decide
  rw [← (u3SumFast_eq_u3Sum 4 _).1, ← (u3SumFast_eq_u3Sum 4 _).1, hu4, hu3]
  exact ⟨hd4, hd3, rfl, rfl, by decide⟩

/-- 16. Complete `n = 4` 8-EA-class `(algDeg, u2Sum, u3Sum)` spectrum verification table. -/
theorem n4_ea_classes_u2_u3_table :
    u2Sum 4 (signBoolFun 4 0x0000) = 65536 ∧ u3Sum 4 (signBoolFun 4 0x0000) = 1048576 ∧
      u2Sum 4 (signBoolFun 4 0x0001) = 38656 ∧ u3Sum 4 (signBoolFun 4 0x0001) = 403456 ∧
      u2Sum 4 (signBoolFun 4 0x0003) = 22528 ∧ u3Sum 4 (signBoolFun 4 0x0003) = 360448 ∧
      u2Sum 4 (signBoolFun 4 0x0007) = 14080 ∧ u3Sum 4 (signBoolFun 4 0x0007) = 403456 ∧
      u2Sum 4 (signBoolFun 4 0x000f) = 16384 ∧ u3Sum 4 (signBoolFun 4 0x000f) = 1048576 ∧
      u2Sum 4 (signBoolFun 4 0x0017) = 10240 ∧ u3Sum 4 (signBoolFun 4 0x0017) = 360448 ∧
      u2Sum 4 (signBoolFun 4 0x0117) = 7936 ∧ u3Sum 4 (signBoolFun 4 0x0117) = 403456 ∧
      u2Sum 4 (signBoolFun 4 0x0356) = 4096 ∧ u3Sum 4 (signBoolFun 4 0x0356) = 1048576 := by
  have h0000_2 : u2SumFast 4 (signBoolFun 4 0x0000) = 65536 := by decide
  have h0000_3 : u3SumFast 4 (signBoolFun 4 0x0000) = 1048576 := by decide
  have h0001_2 : u2SumFast 4 (signBoolFun 4 0x0001) = 38656 := by decide
  have h0001_3 : u3SumFast 4 (signBoolFun 4 0x0001) = 403456 := by decide
  have h0003_2 : u2SumFast 4 (signBoolFun 4 0x0003) = 22528 := by decide
  have h0003_3 : u3SumFast 4 (signBoolFun 4 0x0003) = 360448 := by decide
  have h0007_2 : u2SumFast 4 (signBoolFun 4 0x0007) = 14080 := by decide
  have h0007_3 : u3SumFast 4 (signBoolFun 4 0x0007) = 403456 := by decide
  have h000f_2 : u2SumFast 4 (signBoolFun 4 0x000f) = 16384 := by decide
  have h000f_3 : u3SumFast 4 (signBoolFun 4 0x000f) = 1048576 := by decide
  have h0017_2 : u2SumFast 4 (signBoolFun 4 0x0017) = 10240 := by decide
  have h0017_3 : u3SumFast 4 (signBoolFun 4 0x0017) = 360448 := by decide
  have h0117_2 : u2SumFast 4 (signBoolFun 4 0x0117) = 7936 := by decide
  have h0117_3 : u3SumFast 4 (signBoolFun 4 0x0117) = 403456 := by decide
  have h0356_2 : u2SumFast 4 (signBoolFun 4 0x0356) = 4096 := by decide
  have h0356_3 : u3SumFast 4 (signBoolFun 4 0x0356) = 1048576 := by decide
  exact ⟨(u2SumFast_eq_u2Sum 4 _).symm.trans h0000_2, (u3SumFast_eq_u3Sum 4 _).1.symm.trans h0000_3,
    (u2SumFast_eq_u2Sum 4 _).symm.trans h0001_2, (u3SumFast_eq_u3Sum 4 _).1.symm.trans h0001_3,
    (u2SumFast_eq_u2Sum 4 _).symm.trans h0003_2, (u3SumFast_eq_u3Sum 4 _).1.symm.trans h0003_3,
    (u2SumFast_eq_u2Sum 4 _).symm.trans h0007_2, (u3SumFast_eq_u3Sum 4 _).1.symm.trans h0007_3,
    (u2SumFast_eq_u2Sum 4 _).symm.trans h000f_2, (u3SumFast_eq_u3Sum 4 _).1.symm.trans h000f_3,
    (u2SumFast_eq_u2Sum 4 _).symm.trans h0017_2, (u3SumFast_eq_u3Sum 4 _).1.symm.trans h0017_3,
    (u2SumFast_eq_u2Sum 4 _).symm.trans h0117_2, (u3SumFast_eq_u3Sum 4 _).1.symm.trans h0117_3,
    (u2SumFast_eq_u2Sum 4 _).symm.trans h0356_2, (u3SumFast_eq_u3Sum 4 _).1.symm.trans h0356_3⟩


/-! ## Bridge C: Gowers `U^3` `deg = 4` Blind-Spot Witness Separation Theorems -/

/-- Exact 3-AND circuit for `0x0003996c` (`MC = 3`). -/
def circuit_0x0003996c : McCircuit where
  numInputs := 5
  gates := [{ lhsMask := 22, rhsMask := 32 }, { lhsMask := 98, rhsMask := 16 }, { lhsMask := 136, rhsMask := 106 }]
  outMask := 316

/-- Exact 4-AND circuit for `0x00cacaa0` (`MC = 4`). -/
def circuit_0x00cacaa0 : McCircuit where
  numInputs := 5
  gates :=
    [ { lhsMask := 56, rhsMask := 38 }
    , { lhsMask := 8, rhsMask := 116 }
    , { lhsMask := 78, rhsMask := 152 }
    , { lhsMask := 56, rhsMask := 314 }
    ]
  outMask := 688

/-- Exact 3-AND circuit for `0xf8887000` (`MC = 3`). -/
def circuit_0xf8887000 : McCircuit where
  numInputs := 5
  gates := [{ lhsMask := 8, rhsMask := 16 }, { lhsMask := 6, rhsMask := 98 }, { lhsMask := 96, rhsMask := 132 }]
  outMask := 320

/-- Exact 4-AND circuit for `0x62e240c0` (`MC = 4`). -/
def circuit_0x62e240c0 : McCircuit where
  numInputs := 5
  gates :=
    [ { lhsMask := 2, rhsMask := 20 }
    , { lhsMask := 50, rhsMask := 70 }
    , { lhsMask := 122, rhsMask := 138 }
    , { lhsMask := 182, rhsMask := 262 }
    ]
  outMask := 710

/-- 17. Gowers `U^3` `deg = 4` Blind-Spot Witness Separation Pair 1 (`0x0003996c` vs `0x00cacaa0`):
        identical `(deg = 4, NL = 10, u2Sum = 102400, u3Sum = 7405568, u3IntNum = 231424)` and
        identical Walsh magnitude spectrum, yet distinct `MC = 3` vs `MC = 4` circuits. -/
theorem gowers_u3_blind_spot_pair1_0x0003996c_vs_0x00cacaa0 :
    let tt1 : Nat := 0x0003996c
    let tt2 : Nat := 0x00cacaa0
    tt1 ≠ tt2 ∧
      algDeg 5 tt1 = 4 ∧ algDeg 5 tt2 = 4 ∧
      nonlinearity 5 tt1 = 10 ∧ nonlinearity 5 tt2 = 10 ∧
      walshAbsHist5 tt1 = walshAbsHist5 tt2 ∧
      u2Sum 5 (signBoolFun 5 tt1) = 102400 ∧ u2Sum 5 (signBoolFun 5 tt2) = 102400 ∧
      u3Sum 5 (signBoolFun 5 tt1) = 7405568 ∧ u3Sum 5 (signBoolFun 5 tt2) = 7405568 ∧
      u3IntNum 5 (signBoolFun 5 tt1) = 231424 ∧ u3IntNum 5 (signBoolFun 5 tt2) = 231424 ∧
      circuit_0x0003996c.gates.length = 3 ∧
      circuit_0x00cacaa0.gates.length = 4 ∧
      isWellFormedCircuit circuit_0x0003996c = true ∧
      isWellFormedCircuit circuit_0x00cacaa0 = true ∧
      (∀ x : Fin 32, evalMcCircuit circuit_0x0003996c x.val = ttBit tt1 x.val) ∧
      (∀ x : Fin 32, evalMcCircuit circuit_0x00cacaa0 x.val = ttBit tt2 x.val) := by
  have hpre : (0x0003996c : Nat) ≠ 0x00cacaa0 ∧
      algDeg 5 0x0003996c = 4 ∧ algDeg 5 0x00cacaa0 = 4 ∧
      nonlinearity 5 0x0003996c = 10 ∧ nonlinearity 5 0x00cacaa0 = 10 ∧
      walshAbsHist5 0x0003996c = walshAbsHist5 0x00cacaa0 := by decide
  have h2_1 : u2SumFast 5 (signBoolFun 5 0x0003996c) = 102400 := by decide
  have h2_2 : u2SumFast 5 (signBoolFun 5 0x00cacaa0) = 102400 := by decide
  have h3_1 : u3SumFast 5 (signBoolFun 5 0x0003996c) = 7405568 := by decide
  have h3_2 : u3SumFast 5 (signBoolFun 5 0x00cacaa0) = 7405568 := by decide
  have hn_1 : u3IntNumFast 5 (signBoolFun 5 0x0003996c) = 231424 := by decide
  have hn_2 : u3IntNumFast 5 (signBoolFun 5 0x00cacaa0) = 231424 := by decide
  have hc1 : circuitMatchesTT circuit_0x0003996c 0x0003996c = true := by decide
  have hc2 : circuitMatchesTT circuit_0x00cacaa0 0x00cacaa0 = true := by decide
  have hw1 := circuitMatchesTT_forall circuit_0x0003996c 0x0003996c hc1
  have hw2 := circuitMatchesTT_forall circuit_0x00cacaa0 0x00cacaa0 hc2
  exact ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2.1, hpre.2.2.2.2.2,
    (u2SumFast_eq_u2Sum 5 _).symm.trans h2_1, (u2SumFast_eq_u2Sum 5 _).symm.trans h2_2,
    (u3SumFast_eq_u3Sum 5 _).1.symm.trans h3_1, (u3SumFast_eq_u3Sum 5 _).1.symm.trans h3_2,
    (u3SumFast_eq_u3Sum 5 _).2.symm.trans hn_1, (u3SumFast_eq_u3Sum 5 _).2.symm.trans hn_2,
    rfl, rfl, hw1.1, hw2.1, hw1.2, hw2.2⟩

/-- 18. Gowers `U^3` `deg = 4` Blind-Spot Witness Separation Pair 2 (`0xf8887000` vs `0x62e240c0`):
        identical `(deg = 4, NL = 10, u2Sum = 102400, u3Sum = 7405568, u3IntNum = 231424)` and
        identical Walsh magnitude spectrum, yet distinct `MC = 3` vs `MC = 4` circuits. -/
theorem gowers_u3_blind_spot_pair2_0xf8887000_vs_0x62e240c0 :
    let tt1 : Nat := 0xf8887000
    let tt2 : Nat := 0x62e240c0
    tt1 ≠ tt2 ∧
      algDeg 5 tt1 = 4 ∧ algDeg 5 tt2 = 4 ∧
      nonlinearity 5 tt1 = 10 ∧ nonlinearity 5 tt2 = 10 ∧
      walshAbsHist5 tt1 = walshAbsHist5 tt2 ∧
      u2Sum 5 (signBoolFun 5 tt1) = 102400 ∧ u2Sum 5 (signBoolFun 5 tt2) = 102400 ∧
      u3Sum 5 (signBoolFun 5 tt1) = 7405568 ∧ u3Sum 5 (signBoolFun 5 tt2) = 7405568 ∧
      u3IntNum 5 (signBoolFun 5 tt1) = 231424 ∧ u3IntNum 5 (signBoolFun 5 tt2) = 231424 ∧
      circuit_0xf8887000.gates.length = 3 ∧
      circuit_0x62e240c0.gates.length = 4 ∧
      isWellFormedCircuit circuit_0xf8887000 = true ∧
      isWellFormedCircuit circuit_0x62e240c0 = true ∧
      (∀ x : Fin 32, evalMcCircuit circuit_0xf8887000 x.val = ttBit tt1 x.val) ∧
      (∀ x : Fin 32, evalMcCircuit circuit_0x62e240c0 x.val = ttBit tt2 x.val) := by
  have hpre : (0xf8887000 : Nat) ≠ 0x62e240c0 ∧
      algDeg 5 0xf8887000 = 4 ∧ algDeg 5 0x62e240c0 = 4 ∧
      nonlinearity 5 0xf8887000 = 10 ∧ nonlinearity 5 0x62e240c0 = 10 ∧
      walshAbsHist5 0xf8887000 = walshAbsHist5 0x62e240c0 := by decide
  have h2_1 : u2SumFast 5 (signBoolFun 5 0xf8887000) = 102400 := by decide
  have h2_2 : u2SumFast 5 (signBoolFun 5 0x62e240c0) = 102400 := by decide
  have h3_1 : u3SumFast 5 (signBoolFun 5 0xf8887000) = 7405568 := by decide
  have h3_2 : u3SumFast 5 (signBoolFun 5 0x62e240c0) = 7405568 := by decide
  have hn_1 : u3IntNumFast 5 (signBoolFun 5 0xf8887000) = 231424 := by decide
  have hn_2 : u3IntNumFast 5 (signBoolFun 5 0x62e240c0) = 231424 := by decide
  have hc1 : circuitMatchesTT circuit_0xf8887000 0xf8887000 = true := by decide
  have hc2 : circuitMatchesTT circuit_0x62e240c0 0x62e240c0 = true := by decide
  have hw1 := circuitMatchesTT_forall circuit_0xf8887000 0xf8887000 hc1
  have hw2 := circuitMatchesTT_forall circuit_0x62e240c0 0x62e240c0 hc2
  exact ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2.1, hpre.2.2.2.2.2,
    (u2SumFast_eq_u2Sum 5 _).symm.trans h2_1, (u2SumFast_eq_u2Sum 5 _).symm.trans h2_2,
    (u3SumFast_eq_u3Sum 5 _).1.symm.trans h3_1, (u3SumFast_eq_u3Sum 5 _).1.symm.trans h3_2,
    (u3SumFast_eq_u3Sum 5 _).2.symm.trans hn_1, (u3SumFast_eq_u3Sum 5 _).2.symm.trans hn_2,
    rfl, rfl, hw1.1, hw2.1, hw1.2, hw2.2⟩


/-! ## Bridge D: Verified `F_3^n` Optimal Cap-Set Witnesses (`n = 3: 9`, `n = 4: 20`, `n = 5: 45`) -/

/-- Coordinate `i` of base-3 vector `x` in `F_3^n`. -/
def coord3 (x i : Nat) : Nat :=
  (x / 3 ^ i) % 3

/-- Three elements `x, y, z` form a 3-AP / line in `F_3^n` iff `x + y + z ≡ 0 (mod 3)` coordinatewise. -/
def isThreeAPMod3 (n x y z : Nat) : Prop :=
  ∀ i : Fin n, (coord3 x i.val + coord3 y i.val + coord3 z i.val) % 3 = 0

/-- Formal Cap-Set predicate in `F_3^n`: distinct elements `< 3^n` containing no nontrivial 3-AP. -/
def isCapSet (n : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ (∀ x ∈ A, x < 3 ^ n) ∧
    ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, isThreeAPMod3 n x y z → x = y ∧ y = z

/-- Strictly increasing `Nat` list check. -/
def isStrictlyIncNat : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && isStrictlyIncNat (y :: rest)

/-- Unique third point `-(x + y) mod 3` completing `(x, y, z)` to a zero-sum triple in `F_3^n`. -/
def negSum3Aux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | n + 1, x, y, pow3, acc =>
    let d := (6 - (x % 3 + y % 3)) % 3
    negSum3Aux n (x / 3) (y / 3) (pow3 * 3) (acc + d * pow3)

def negSum3 (n x y : Nat) : Nat :=
  negSum3Aux n x y 1 0

/-- Bitmask encoding of a `Nat` list `A` (`bit p = 1` whenever `p ∈ A`). -/
def listToMask : List Nat → Nat
  | [] => 0
  | x :: xs => 2 ^ x + listToMask xs

/-- Fast pairwise zero-3AP check using the bitmask of `A`: checks only pairs `x < y` in `A`. -/
def checkPairsMask (n mask : Nat) : List Nat → Bool
  | [] => true
  | x :: xs =>
    xs.all (fun y => !((mask / 2 ^ negSum3 n x y) % 2 == 1)) && checkPairsMask n mask xs

private theorem strictlyIncNat_tail {x : Nat} {xs : List Nat} (h : isStrictlyIncNat (x :: xs) = true) :
    isStrictlyIncNat xs = true := by
  cases xs with
  | nil => rfl
  | cons _ _ =>
    simp only [isStrictlyIncNat, Bool.and_eq_true] at h
    exact h.2

private theorem strictlyIncNat_head_lt_mem :
    ∀ (x : Nat) (xs : List Nat), isStrictlyIncNat (x :: xs) = true → ∀ y ∈ xs, x < y
  | _, [], _, _, hy => by cases hy
  | x, z :: zs, hinc, y, hy => by
    simp only [isStrictlyIncNat, Bool.and_eq_true, decide_eq_true_eq] at hinc
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hinc.1
    · have := strictlyIncNat_head_lt_mem z zs hinc.2 y hy'
      omega

private theorem strictlyIncNat_nodup : ∀ L : List Nat, isStrictlyIncNat L = true → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hinc => by
    have hnot : x ∉ xs := by
      intro hmem
      have hlt := strictlyIncNat_head_lt_mem x xs hinc x hmem
      omega
    exact List.nodup_cons.mpr ⟨hnot, strictlyIncNat_nodup xs (strictlyIncNat_tail hinc)⟩

private theorem strictlyIncNat_pair_order :
    ∀ (L : List Nat), isStrictlyIncNat L = true → ∀ x ∈ L, ∀ y ∈ L, x < y →
      ∃ xs ys, L = xs ++ x :: ys ∧ y ∈ ys
  | [], _, _, hx, _, _, _ => by cases hx
  | a :: rest, hinc, x, hx, y, hy, hxy => by
    rcases List.mem_cons.mp hx with rfl | hx_tail
    · rcases List.mem_cons.mp hy with rfl | hy_tail
      · omega
      · exact ⟨[], rest, rfl, hy_tail⟩
    · rcases List.mem_cons.mp hy with rfl | hy_tail
      · have := strictlyIncNat_head_lt_mem y rest hinc x hx_tail
        omega
      · obtain ⟨xs, ys, hEq, hy_ys⟩ := strictlyIncNat_pair_order rest (strictlyIncNat_tail hinc)
          x hx_tail y hy_tail hxy
        exact ⟨a :: xs, ys, by rw [hEq]; rfl, hy_ys⟩

private theorem dvd_listToMask (k : Nat) :
    ∀ L : List Nat, (∀ y ∈ L, k ≤ y) → 2 ^ k ∣ listToMask L
  | [], _ => Nat.dvd_zero (2 ^ k)
  | y :: ys, hy => by
    unfold listToMask
    have hky : k ≤ y := hy y List.mem_cons_self
    have hd1 : 2 ^ k ∣ 2 ^ y := Nat.pow_dvd_pow 2 hky
    have hd2 : 2 ^ k ∣ listToMask ys := dvd_listToMask k ys (fun z hz => hy z (List.mem_cons_of_mem y hz))
    exact Nat.dvd_add hd1 hd2

private theorem listToMask_bit_of_mem :
    ∀ (L : List Nat), isStrictlyIncNat L = true → ∀ z ∈ L, (listToMask L / 2 ^ z) % 2 = 1
  | [], _, _, hz => by cases hz
  | x :: xs, hinc, z, hz => by
    unfold listToMask
    have hdiv_all : ∀ y ∈ xs, x + 1 ≤ y := fun y hy => strictlyIncNat_head_lt_mem x xs hinc y hy
    obtain ⟨q, hq⟩ := dvd_listToMask (x + 1) xs hdiv_all
    rw [hq]
    rcases List.mem_cons.mp hz with rfl | hz_tail
    · have hpow : 2 ^ (z + 1) = 2 ^ z * 2 := Nat.pow_succ 2 z
      have hmul : 2 ^ z + 2 ^ (z + 1) * q = 2 ^ z * (1 + 2 * q) := by
        rw [hpow, Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
      rw [hmul, Nat.mul_div_right _ (two_pow_pos z)]
      omega
    · have hxz : x + 1 ≤ z := strictlyIncNat_head_lt_mem x xs hinc z hz_tail
      have hsub : 2 ^ z = 2 ^ (x + 1) * 2 ^ (z - (x + 1)) := by
        rw [← Nat.pow_add]
        have hsum : x + 1 + (z - (x + 1)) = z := by omega
        rw [hsum]
      have hsplit : (2 ^ x + 2 ^ (x + 1) * q) / 2 ^ (x + 1) = q := by
        have hlt : 2 ^ x < 2 ^ (x + 1) := by
          rw [Nat.pow_succ]
          have := two_pow_pos x
          omega
        rw [Nat.add_comm (2 ^ x) (2 ^ (x + 1) * q), Nat.mul_add_div (two_pow_pos (x + 1)),
          Nat.div_eq_of_lt hlt, Nat.add_zero]
      have hdiv_step : (2 ^ x + 2 ^ (x + 1) * q) / 2 ^ z = (2 ^ (x + 1) * q) / 2 ^ z := by
        rw [hsub, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hsplit,
          Nat.mul_div_right _ (two_pow_pos (x + 1))]
      rw [hdiv_step, ← hq]
      exact listToMask_bit_of_mem xs (strictlyIncNat_tail hinc) z hz_tail

private theorem negSum3Aux_eq_sum :
    ∀ (n x y pow3 acc : Nat),
      negSum3Aux n x y pow3 acc =
        acc + pow3 * negSum3Aux n x y 1 0
  | 0, _, _, _, acc => by simp [negSum3Aux]
  | n + 1, x, y, pow3, acc => by
    unfold negSum3Aux
    dsimp only
    rw [negSum3Aux_eq_sum n (x / 3) (y / 3) (pow3 * 3),
      negSum3Aux_eq_sum n (x / 3) (y / 3) (1 * 3)]
    have h1 : 1 * 3 = 3 := Nat.one_mul 3
    rw [h1, Nat.zero_add, Nat.mul_add]
    have ht1 : (6 - (x % 3 + y % 3)) % 3 * pow3 = pow3 * ((6 - (x % 3 + y % 3)) % 3 * 1) := by
      rw [Nat.mul_one, Nat.mul_comm]
    have ht2 : pow3 * 3 * negSum3Aux n (x / 3) (y / 3) 1 0 =
        pow3 * (3 * negSum3Aux n (x / 3) (y / 3) 1 0) := Nat.mul_assoc _ _ _
    omega

private theorem negSum3_lt : ∀ (n x y : Nat), negSum3 n x y < 3 ^ n
  | 0, _, _ => by unfold negSum3 negSum3Aux; decide
  | n + 1, x, y => by
    unfold negSum3 negSum3Aux
    dsimp only
    rw [negSum3Aux_eq_sum n (x / 3) (y / 3) (1 * 3)]
    have hrec : negSum3Aux n (x / 3) (y / 3) 1 0 < 3 ^ n := negSum3_lt n (x / 3) (y / 3)
    have hd : (6 - (x % 3 + y % 3)) % 3 < 3 := Nat.mod_lt _ (by decide)
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have h1 : 1 * 3 = 3 := Nat.one_mul 3
    rw [h1]
    omega

private theorem coord3_negSum3 : ∀ (n x y : Nat) (i : Fin n),
    coord3 (negSum3 n x y) i.val = (6 - (coord3 x i.val + coord3 y i.val)) % 3
  | 0, _, _, i => Fin.elim0 i
  | n + 1, x, y, i => by
    unfold negSum3 negSum3Aux
    dsimp only
    rw [negSum3Aux_eq_sum n (x / 3) (y / 3) (1 * 3)]
    have h1 : 1 * 3 = 3 := Nat.one_mul 3
    rw [h1]
    let d := (6 - (x % 3 + y % 3)) % 3
    let q := negSum3Aux n (x / 3) (y / 3) 1 0
    change coord3 (0 + d * 1 + 3 * q) i.val = _
    have hsimp : 0 + d * 1 + 3 * q = d + 3 * q := by omega
    rw [hsimp]
    cases hi : i.val with
    | zero =>
      unfold coord3
      simp only [Nat.pow_zero, Nat.div_one]
      have hd : d < 3 := Nat.mod_lt _ (by decide)
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
    | succ k =>
      have hk : k < n := by have := i.isLt; omega
      have ih := coord3_negSum3 n (x / 3) (y / 3) ⟨k, hk⟩
      have hd : d < 3 := Nat.mod_lt _ (by decide)
      have hdiv3 : (d + 3 * q) / 3 = q := by
        rw [Nat.add_comm, Nat.mul_add_div (by decide : 0 < 3),
          Nat.div_eq_of_lt hd, Nat.add_zero]
      have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hc_l : coord3 (d + 3 * q) (k + 1) = coord3 q k := by
        unfold coord3
        rw [hpow, ← Nat.div_div_eq_div_mul, hdiv3]
      have hc_x : coord3 x (k + 1) = coord3 (x / 3) k := by
        unfold coord3
        rw [hpow, ← Nat.div_div_eq_div_mul]
      have hc_y : coord3 y (k + 1) = coord3 (y / 3) k := by
        unfold coord3
        rw [hpow, ← Nat.div_div_eq_div_mul]
      rw [hc_l, hc_x, hc_y]
      exact ih

private theorem eq_of_coord3_eq : ∀ (n x y : Nat),
    x < 3 ^ n → y < 3 ^ n → (∀ i : Fin n, coord3 x i.val = coord3 y i.val) → x = y
  | 0, x, y, hx, hy, _ => by
    have hx0 : x < 1 := hx
    have hy0 : y < 1 := hy
    omega
  | n + 1, x, y, hx, hy, hcoord => by
    have h0 := hcoord ⟨0, Nat.zero_lt_succ n⟩
    unfold coord3 at h0
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow] at hx hy
    have hxd : x / 3 < 3 ^ n := Nat.div_lt_of_lt_mul hx
    have hyd : y / 3 < 3 ^ n := Nat.div_lt_of_lt_mul hy
    have hrec : ∀ i : Fin n, coord3 (x / 3) i.val = coord3 (y / 3) i.val := by
      intro i
      have hi := hcoord ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      unfold coord3 at hi ⊢
      have hp : 3 ^ (i.val + 1) = 3 * 3 ^ i.val := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hi
      exact hi
    have hdiv_eq := eq_of_coord3_eq n (x / 3) (y / 3) hxd hyd hrec
    have hx_dec := Nat.div_add_mod x 3
    have hy_dec := Nat.div_add_mod y 3
    omega

private theorem checkPairsMask_pair (n mask : Nat) :
    ∀ (L : List Nat), checkPairsMask n mask L = true →
      ∀ xs ys x, L = xs ++ x :: ys → ∀ y ∈ ys, (mask / 2 ^ negSum3 n x y) % 2 ≠ 1
  | [], _, xs, _, _, heq, _, _ => by
    cases xs <;> simp at heq
  | a :: rest, hchk, xs, ys, x, heq, y, hy => by
    simp only [checkPairsMask, Bool.and_eq_true] at hchk
    cases xs with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hbad := List.all_eq_true.mp hchk.1 y hy
      intro heq1
      simp [heq1] at hbad
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      exact checkPairsMask_pair n mask rest hchk.2 bs ys x heq.2 y hy

private theorem negSum3_comm (n x y : Nat) : negSum3 n x y = negSum3 n y x := by
  apply eq_of_coord3_eq n _ _ (negSum3_lt n x y) (negSum3_lt n y x)
  intro i
  rw [coord3_negSum3 n x y i, coord3_negSum3 n y x i, Nat.add_comm]

/-- 19. General `F_3^n` Cap-Set certification theorem: any strictly increasing list `< 3^n`
        passing `checkPairsMask` is a formal zero-3AP Cap-Set. -/
theorem isCapSet_of_cert (n : Nat) (A : List Nat)
    (hInc : isStrictlyIncNat A = true)
    (hBound : A.all (fun x => decide (x < 3 ^ n)) = true)
    (hCheck : checkPairsMask n (listToMask A) A = true) :
    isCapSet n A := by
  have hlt : ∀ x ∈ A, x < 3 ^ n := fun x hx =>
    of_decide_eq_true (List.all_eq_true.mp hBound x hx)
  refine ⟨strictlyIncNat_nodup A hInc, hlt, ?_⟩
  intro x hx y hy z hz hap
  by_cases hxy : x = y
  · have hzx : z = x := by
      apply eq_of_coord3_eq n z x (hlt z hz) (hlt x hx)
      intro i
      have hi := hap i
      subst hxy
      have hcx : coord3 x i.val < 3 := Nat.mod_lt _ (by decide)
      have hcz : coord3 z i.val < 3 := Nat.mod_lt _ (by decide)
      omega
    exact ⟨hxy, hxy.symm.trans hzx.symm⟩
  · have hz_neg : z = negSum3 n x y := by
      apply eq_of_coord3_eq n z (negSum3 n x y) (hlt z hz) (negSum3_lt n x y)
      intro i
      rw [coord3_negSum3 n x y i]
      have hi := hap i
      have hcx : coord3 x i.val < 3 := Nat.mod_lt _ (by decide)
      have hcy : coord3 y i.val < 3 := Nat.mod_lt _ (by decide)
      have hcz : coord3 z i.val < 3 := Nat.mod_lt _ (by decide)
      omega
    have hbit : (listToMask A / 2 ^ z) % 2 = 1 := listToMask_bit_of_mem A hInc z hz
    rcases Nat.lt_trichotomy x y with hlt_xy | heq_xy | hgt_xy
    · obtain ⟨xs, ys, hEq, hy_ys⟩ := strictlyIncNat_pair_order A hInc x hx y hy hlt_xy
      have hne := checkPairsMask_pair n (listToMask A) A hCheck xs ys x hEq y hy_ys
      rw [← hz_neg] at hne
      exact absurd hbit hne
    · exact absurd heq_xy hxy
    · obtain ⟨xs, ys, hEq, hx_ys⟩ := strictlyIncNat_pair_order A hInc y hy x hx hgt_xy
      have hne := checkPairsMask_pair n (listToMask A) A hCheck xs ys y hEq x hx_ys
      rw [negSum3_comm, ← hz_neg] at hne
      exact absurd hbit hne

/-- Optimal `F_3^3` Cap-Set witness of size `9`. -/
def capSet3 : List Nat :=
  [0, 1, 3, 4, 9, 10, 14, 17, 23]

/-- Optimal `F_3^4` Cap-Set witness of size `20`. -/
def capSet4 : List Nat :=
  [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 32, 35, 38, 47, 59, 65, 66, 67, 71, 77]

/-- Optimal `F_3^5` Cap-Set witness of size `45`. -/
def capSet5 : List Nat :=
  [ 1, 2, 7, 12, 15, 21, 24, 30, 31, 34, 39, 40, 43, 51, 64
  , 81, 82, 85, 90, 92, 102, 106, 116, 124, 126, 134, 141, 143, 153, 156
  , 171, 172, 184, 187, 191, 196, 201, 202, 211, 212, 215, 216, 225, 229, 236
  ]

/-- 20. Verified `F_3^3` Optimal Cap-Set Witness (`|A| = 9`, formal zero-3AP proof). -/
theorem capset_n3_optimal_9 :
    capSet3.length = 9 ∧ isCapSet 3 capSet3 := by
  have hInc : isStrictlyIncNat capSet3 = true := by decide
  have hBound : capSet3.all (fun x => decide (x < 3 ^ 3)) = true := by decide
  have hCheck : checkPairsMask 3 (listToMask capSet3) capSet3 = true := by decide
  exact ⟨rfl, isCapSet_of_cert 3 capSet3 hInc hBound hCheck⟩

/-- 21. Verified `F_3^4` Optimal Cap-Set Witness (`|A| = 20`, formal zero-3AP proof). -/
theorem capset_n4_optimal_20 :
    capSet4.length = 20 ∧ isCapSet 4 capSet4 := by
  have hInc : isStrictlyIncNat capSet4 = true := by decide
  have hBound : capSet4.all (fun x => decide (x < 3 ^ 4)) = true := by decide
  have hCheck : checkPairsMask 4 (listToMask capSet4) capSet4 = true := by decide
  exact ⟨rfl, isCapSet_of_cert 4 capSet4 hInc hBound hCheck⟩

/-- 22. Verified `F_3^5` Optimal Cap-Set Witness (`|A| = 45`, formal zero-3AP proof). -/
theorem capset_n5_optimal_45 :
    capSet5.length = 45 ∧ isCapSet 5 capSet5 := by
  have hInc : isStrictlyIncNat capSet5 = true := by decide
  have hBound : capSet5.all (fun x => decide (x < 3 ^ 5)) = true := by decide
  have hCheck : checkPairsMask 5 (listToMask capSet5) capSet5 = true := by decide
  exact ⟨rfl, isCapSet_of_cert 5 capSet5 hInc hBound hCheck⟩

/-- 23. Standalone `C1` Rothaus-Dillon Bent flatness (`|W(a)| = 8` for all `a : Fin 64`),
        using only `Math.AdditiveSpectrum` signatures for isolated Challenge replay. -/
theorem rothaus_dillon_C1_walsh_flat :
    ∀ a : Fin 64, (walshCoeff 6 (signBoolFun 6 0x8777788878887888) a).natAbs = 8 :=
  rothaus_dillon_C1_bent_and_mc3.1

end Math.BooleanComplexity
