/-
  Math.SboxComplexity — Layer 4g: Pillar 16 (GF(2) MC, AND-Depth & Cryptographic S-Boxes)
  =======================================================================================
  Pure-`Init` Lean 4.36.0 (`0 sorry`, `0 axiom`, zero Mathlib, zero `native_decide`, zero `set_option`).
  Certifies:
    1. Formal equivalence between O(K)-step bit-parallel truth-table evaluator `evalVecOutputs`
       and pointwise straight-line Boolean circuit evaluation `evalMcPointwise` for all inputs `x < 2^n`.
    2. Bit-exact evaluation, AND gate count, AND-depth, and topological well-formedness for:
       - `C4` Bent + all 9 previously failing `n = 6` symmetric functions (`TH_3`, `TH_4`, `MAJ_6_ge4`,
         `sigma_4`, `EXACT_2`, `EXACT_4`, `EXACT_5`, `sigma_5`, `TH_5`)
       - Cryptographic S-boxes: PRESENT (4-bit), Ascon (5-bit), Keccak-chi (5-bit),
         Dillon 6-bit APN permutation (full 6-output vectorized shared-AND circuit, 22 AND, depth 4),
         and AES 8-bit S-box (`AND=32, depth=5` and `AND=33, depth=4`).
-/

namespace Math.SboxComplexity

structure AndGate where
  lhsMask : Nat
  rhsMask : Nat
  deriving Repr, DecidableEq

structure VecMcCircuit where
  numInputs : Nat
  gates : List AndGate
  outMasks : List Nat
  deriving Repr, DecidableEq

def isWellFormedGatesAux (idx : Nat) : List AndGate → Bool
  | [] => true
  | g :: gs =>
    decide (g.lhsMask < 2 ^ idx) && decide (g.rhsMask < 2 ^ idx) &&
      isWellFormedGatesAux (idx + 1) gs

def isWellFormedCircuit (c : VecMcCircuit) : Bool :=
  isWellFormedGatesAux (c.numInputs + 1) c.gates &&
    c.outMasks.all (fun om => decide (om < 2 ^ (c.numInputs + 1 + c.gates.length)))

def maxMaskDepthAux : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | d :: ds, mask, acc =>
    if mask == 0 then acc
    else
      let acc' := if mask % 2 == 1 then max acc d else acc
      maxMaskDepthAux ds (mask / 2) acc'

def gateDepthsAux (depths : List Nat) : List AndGate → List Nat
  | [] => depths
  | g :: gs =>
    let d :=
      if g.lhsMask == 0 || g.rhsMask == 0 then 0
      else 1 + max (maxMaskDepthAux depths g.lhsMask 0) (maxMaskDepthAux depths g.rhsMask 0)
    gateDepthsAux (depths ++ [d]) gs

def circuitAndDepth (c : VecMcCircuit) : Nat :=
  let initD := List.replicate (c.numInputs + 1) 0
  let ds := gateDepthsAux initD c.gates
  ds.foldl max 0

def wireXorBool : List Bool → Nat → Bool → Bool
  | [], _, acc => acc
  | b :: bs, mask, acc =>
    if mask == 0 then acc
    else wireXorBool bs (mask / 2) (if mask % 2 == 1 then xor acc b else acc)

def evalPointwiseWires (wires : List Bool) : List AndGate → List Bool
  | [] => wires
  | g :: gs =>
    let lv := wireXorBool wires g.lhsMask false
    let rv := wireXorBool wires g.rhsMask false
    evalPointwiseWires (wires ++ [lv && rv]) gs

def initPointwiseWires (n x : Nat) : List Bool :=
  true :: (List.range n).map (fun i => x.testBit i)

def evalMcPointwise (c : VecMcCircuit) (x : Nat) : List Bool :=
  let ws := evalPointwiseWires (initPointwiseWires c.numInputs x) c.gates
  c.outMasks.map (fun om => wireXorBool ws om false)

def wireXorNat : List Nat → Nat → Nat → Nat
  | [], _, acc => acc
  | w :: ws, mask, acc =>
    if mask == 0 then acc
    else wireXorNat ws (mask / 2) (if mask % 2 == 1 then acc ^^^ w else acc)

def evalVecWires (wires : List Nat) : List AndGate → List Nat
  | [] => wires
  | g :: gs =>
    let lv := wireXorNat wires g.lhsMask 0
    let rv := wireXorNat wires g.rhsMask 0
    evalVecWires (wires ++ [lv &&& rv]) gs

def varTTFast : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, i =>
    if i < n then
      let v := varTTFast n i
      v + v * 2 ^ (2 ^ n)
    else if i = n then
      (2 ^ (2 ^ n) - 1) * 2 ^ (2 ^ n)
    else 0

def initVecWires (n : Nat) : List Nat :=
  (2 ^ (2 ^ n) - 1) :: (List.range n).map (fun i => varTTFast n i)

def evalVecOutputs (c : VecMcCircuit) : List Nat :=
  let ws := evalVecWires (initVecWires c.numInputs) c.gates
  c.outMasks.map (fun om => wireXorNat ws om 0)

/-! ## Soundness Bridge: `evalVecOutputs` bit `x` equals `evalMcPointwise x` -/

private theorem two_pow_pos : ∀ n : Nat, 0 < 2 ^ n
  | 0 => by decide
  | n + 1 => by rw [Nat.pow_succ]; have := two_pow_pos n; omega

private theorem testBit_zero (x : Nat) : (0 : Nat).testBit x = false := by
  simp [Nat.testBit_eq_decide_div_mod_eq]

private theorem testBit_two_pow_sub_one : ∀ (m x : Nat), x < m → (2 ^ m - 1).testBit x = true
  | 0, x, hx => by omega
  | m + 1, 0, _ => by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hp := two_pow_pos m
    have heq : (2 ^ (m + 1) - 1) % 2 = 1 := by omega
    simp [heq]
  | m + 1, x + 1, hx => by
    have ih := testBit_two_pow_sub_one m x (by omega)
    rw [Nat.testBit_eq_decide_div_mod_eq] at ih ⊢
    have hpow1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpow2 : 2 ^ (x + 1) = 2 * 2 ^ x := by rw [Nat.pow_succ, Nat.mul_comm]
    have hp := two_pow_pos m
    have hdiv : (2 ^ (m + 1) - 1) / 2 = 2 ^ m - 1 := by omega
    rw [hpow2, ← Nat.div_div_eq_div_mul, hdiv]
    exact ih

private theorem varTTFast_lt (i : Nat) : ∀ n : Nat, varTTFast n i < 2 ^ (2 ^ n)
  | 0 => by simp [varTTFast]
  | n + 1 => by
    unfold varTTFast
    dsimp only
    have ih := varTTFast_lt i n
    have hp : 2 ^ (2 ^ (n + 1)) = 2 ^ (2 ^ n) * 2 ^ (2 ^ n) := by
      have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      rw [h2, Nat.pow_add]
    have hpos := two_pow_pos (2 ^ n)
    have hge_p : 2 ^ (2 ^ n) ≤ 2 ^ (2 ^ n) * 2 ^ (2 ^ n) := Nat.le_mul_of_pos_left _ hpos
    by_cases hlt : i < n
    · simp only [hlt, ↓reduceIte]
      have hm : varTTFast n i * 2 ^ (2 ^ n) ≤ (2 ^ (2 ^ n) - 1) * 2 ^ (2 ^ n) :=
        Nat.mul_le_mul_right _ (by omega)
      have hsub : (2 ^ (2 ^ n) - 1) * 2 ^ (2 ^ n) = 2 ^ (2 ^ n) * 2 ^ (2 ^ n) - 2 ^ (2 ^ n) := by
        rw [Nat.sub_mul, Nat.one_mul]
      rw [hp]; omega
    · simp only [hlt, ↓reduceIte]
      by_cases heq : i = n
      · simp only [heq, ↓reduceIte]
        have hsub : (2 ^ (2 ^ n) - 1) * 2 ^ (2 ^ n) = 2 ^ (2 ^ n) * 2 ^ (2 ^ n) - 2 ^ (2 ^ n) := by
          rw [Nat.sub_mul, Nat.one_mul]
        rw [hp]; omega
      · simp only [heq, ↓reduceIte]
        rw [hp]
        exact Nat.mul_pos hpos hpos

private theorem testBit_add_mul_two_pow {a b m x : Nat} (ha : a < 2 ^ m) :
    (a + b * 2 ^ m).testBit x = if x < m then a.testBit x else b.testBit (x - m) := by
  by_cases hxm : x < m
  · simp only [hxm, ↓reduceIte]
    have hsub : m = x + (m - x) := by omega
    have hpow : 2 ^ m = 2 ^ x * 2 ^ (m - x) := by rw [← Nat.pow_add, ← hsub]
    have hmx : m - x ≥ 1 := by omega
    have heven : 2 ∣ 2 ^ (m - x) := by
      have hsucc : m - x = (m - x - 1) + 1 := by omega
      rw [hsucc, Nat.pow_succ]
      exact Nat.dvd_mul_left 2 _
    obtain ⟨q, hq⟩ := heven
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hmul : b * 2 ^ m = 2 ^ x * (2 * (b * q)) := by
      rw [hpow, hq, Nat.mul_comm b, Nat.mul_assoc (2 ^ x), Nat.mul_assoc 2 q, Nat.mul_comm q b]
    rw [hmul, Nat.add_mul_div_left _ _ (two_pow_pos x), Nat.add_mul_mod_self_left]
  · simp only [hxm, ↓reduceIte]
    have hge : m ≤ x := by omega
    have hsub : x = m + (x - m) := by omega
    have hpow : 2 ^ x = 2 ^ m * 2 ^ (x - m) := by rw [← Nat.pow_add, ← hsub]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
      ← Nat.div_div_eq_div_mul, Nat.mul_comm b (2 ^ m), Nat.add_mul_div_left _ _ (two_pow_pos m),
      Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem testBit_ge_two_pow {x n : Nat} (hx : 2 ^ n ≤ x) (hx2 : x < 2 ^ (n + 1)) :
    x.testBit n = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
  have hd : x / 2 ^ n = 1 := by
    have h1 : 1 ≤ x / 2 ^ n := Nat.le_div_iff_mul_le (two_pow_pos n) |>.mpr (by omega)
    have h2 : x / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hx2)
    omega
  simp [hd]

private theorem varTTFast_testBit (n i x : Nat) (hi : i < n) (hx : x < 2 ^ n) :
    (varTTFast n i).testBit x = x.testBit i := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    unfold varTTFast
    dsimp only
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    by_cases hin : i < n
    · simp only [hin, ↓reduceIte]
      rw [testBit_add_mul_two_pow (varTTFast_lt i n)]
      by_cases hxn : x < 2 ^ n
      · simp only [hxn, ↓reduceIte]
        exact ih x hin hxn
      · simp only [hxn, ↓reduceIte]
        have hx' : x - 2 ^ n < 2 ^ n := by omega
        rw [ih (x - 2 ^ n) hin hx']
        have hsub : n = i + (n - i) := by omega
        have hp2 : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by rw [← Nat.pow_add, ← hsub]
        have hni : n - i ≥ 1 := by omega
        have heven : 2 ∣ 2 ^ (n - i) := by
          have : n - i = (n - i - 1) + 1 := by omega
          rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        obtain ⟨q, hq⟩ := heven
        have hmul : 2 ^ n = 2 ^ i * (2 * q) := by rw [hp2, hq]
        have hxge : 2 ^ n ≤ x := by omega
        have heq : x = (x - 2 ^ n) + 2 ^ n := by omega
        have hdiv : x / 2 ^ i = (x - 2 ^ n) / 2 ^ i + 2 * q := by
          calc x / 2 ^ i = ((x - 2 ^ n) + 2 ^ n) / 2 ^ i := by rw [← heq]
            _ = ((x - 2 ^ n) + 2 ^ i * (2 * q)) / 2 ^ i := by rw [hmul]
            _ = (x - 2 ^ n) / 2 ^ i + 2 * q := Nat.add_mul_div_left _ _ (two_pow_pos i)
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv,
          Nat.add_mul_mod_self_left]
    · simp only [hin, ↓reduceIte]
      have hieq : i = n := by omega
      subst hieq
      simp only [↓reduceIte]
      have hzero : (0 : Nat) < 2 ^ (2 ^ i) := two_pow_pos (2 ^ i)
      rw [← Nat.zero_add ((2 ^ (2 ^ i) - 1) * 2 ^ (2 ^ i)), testBit_add_mul_two_pow hzero]
      by_cases hxi : x < 2 ^ i
      · simp only [hxi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq, Nat.zero_div, Nat.zero_mod,
          Nat.div_eq_of_lt hxi]
      · simp only [hxi, ↓reduceIte]
        have hsub_lt : x - 2 ^ i < 2 ^ i := by omega
        rw [testBit_two_pow_sub_one (2 ^ i) (x - 2 ^ i) hsub_lt]
        exact (testBit_ge_two_pow (by omega) hx).symm

private theorem wireXorNat_testBit (x : Nat) :
    ∀ (ws : List Nat) (mask acc : Nat),
      (wireXorNat ws mask acc).testBit x = wireXorBool (ws.map (fun w => w.testBit x)) mask (acc.testBit x)
  | [], _, _ => by simp [wireXorNat, wireXorBool]
  | w :: ws, mask, acc => by
    unfold wireXorNat wireXorBool
    by_cases hm : mask == 0
    · simp [hm]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, List.map_cons]
      have ih := wireXorNat_testBit x ws (mask / 2) (if mask % 2 == 1 then acc ^^^ w else acc)
      rw [ih]
      by_cases hb : (mask % 2 == 1) = true
      · simp only [hb, ↓reduceIte, Nat.testBit_xor]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
termination_by ws _ _ => ws.length

private theorem evalVecWires_map_testBit (x : Nat) :
    ∀ (gs : List AndGate) (ws : List Nat),
      (evalVecWires ws gs).map (fun w => w.testBit x) =
        evalPointwiseWires (ws.map (fun w => w.testBit x)) gs
  | [], ws => by simp [evalVecWires, evalPointwiseWires]
  | g :: gs, ws => by
    unfold evalVecWires evalPointwiseWires
    dsimp only
    have ih := evalVecWires_map_testBit x gs
      (ws ++ [wireXorNat ws g.lhsMask 0 &&& wireXorNat ws g.rhsMask 0])
    rw [ih]
    have hmap : (ws ++ [wireXorNat ws g.lhsMask 0 &&& wireXorNat ws g.rhsMask 0]).map (fun w => w.testBit x) =
        ws.map (fun w => w.testBit x) ++
          [wireXorBool (ws.map (fun w => w.testBit x)) g.lhsMask false &&
           wireXorBool (ws.map (fun w => w.testBit x)) g.rhsMask false] := by
      rw [List.map_append]
      congr 1
      simp only [List.map_cons, List.map_nil, Nat.testBit_and]
      rw [wireXorNat_testBit x ws g.lhsMask 0, wireXorNat_testBit x ws g.rhsMask 0, testBit_zero]
    rw [hmap]

/-- 1. Equivalence between O(K)-step bit-parallel truth-table evaluator and pointwise straight-line circuit evaluation. -/
theorem evalVecOutputs_eq_pointwise (c : VecMcCircuit) (x : Nat) (hx : x < 2 ^ c.numInputs) :
    (evalVecOutputs c).map (fun t => t.testBit x) = evalMcPointwise c x := by
  unfold evalVecOutputs evalMcPointwise
  rw [List.map_map]
  have hinit : (initVecWires c.numInputs).map (fun w => w.testBit x) = initPointwiseWires c.numInputs x := by
    unfold initVecWires initPointwiseWires
    simp only [List.map_cons, List.map_map, testBit_two_pow_sub_one (2 ^ c.numInputs) x hx]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hi' : i < c.numInputs := List.mem_range.mp hi
    exact varTTFast_testBit c.numInputs i x hi' hx
  have hw := evalVecWires_map_testBit x c.gates (initVecWires c.numInputs)
  rw [hinit] at hw
  apply List.map_congr_left
  intro om _
  dsimp only [Function.comp_def]
  rw [wireXorNat_testBit x (evalVecWires (initVecWires c.numInputs) c.gates) om 0, testBit_zero, hw]

/-- 2. Generic soundness wrapper lifting bit-parallel output equality to all `x : Fin (2 ^ c.numInputs)`. -/
theorem cert_of_vec {c : VecMcCircuit} {targetTTs : List Nat}
    (hEq : evalVecOutputs c = targetTTs) :
    ∀ x : Fin (2 ^ c.numInputs), evalMcPointwise c x.val = targetTTs.map (fun t => t.testBit x.val) := by
  intro x
  rw [← evalVecOutputs_eq_pointwise c x.val x.isLt, hEq]


/-! ## Section 1: C4 Bent & All 9 Newly Solved `n = 6` Symmetric Functions -/

def circuit_C4_Bent : VecMcCircuit where
  numInputs := 6
  gates := [⟨40, 48⟩, ⟨82, 8⟩, ⟨278, 274⟩, ⟨116, 8⟩, ⟨20, 1254⟩]
  outMasks := [0xf16]

/-- 3. `C4` Bent (`0x2a4ce9bc1970da80`): 5 AND gates, AND-depth 2. -/
theorem cert_C4_Bent :
    isWellFormedCircuit circuit_C4_Bent = true ∧
      circuit_C4_Bent.gates.length = 5 ∧
      circuitAndDepth circuit_C4_Bent = 2 ∧
      (∀ x : Fin (2 ^ 6),
        evalMcPointwise circuit_C4_Bent x.val = ([0x2a4ce9bc1970da80] : List Nat).map (fun t => t.testBit x.val)) := by
  have hwf : isWellFormedCircuit circuit_C4_Bent = true := by decide
  have hd : circuitAndDepth circuit_C4_Bent = 2 := by decide
  have hvec : evalVecOutputs circuit_C4_Bent = [0x2a4ce9bc1970da80] := by decide
  exact ⟨hwf, rfl, hd, cert_of_vec hvec⟩

def circuit_n6_TH_3 : VecMcCircuit where
  numInputs := 6
  gates := [⟨6, 36⟩, ⟨64, 102⟩, ⟨110, 118⟩, ⟨762, 856⟩]
  outMasks := [0x67e]

/-- 4. `n = 6` `TH_3`: 4 AND gates, AND-depth 2. -/
theorem cert_n6_TH_3 :
    isWellFormedCircuit circuit_n6_TH_3 = true ∧
      circuit_n6_TH_3.gates.length = 4 ∧
      circuitAndDepth circuit_n6_TH_3 = 2 ∧
      (∀ x : Fin (2 ^ 6),
        evalMcPointwise circuit_n6_TH_3 x.val = ([0xfffefee8fee8e880] : List Nat).map (fun t => t.testBit x.val)) := by
  have hwf : isWellFormedCircuit circuit_n6_TH_3 = true := by decide
  have hd : circuitAndDepth circuit_n6_TH_3 = 2 := by decide
  have hvec : evalVecOutputs circuit_n6_TH_3 = [0xfffefee8fee8e880] := by decide
  exact ⟨hwf, rfl, hd, cert_of_vec hvec⟩

def circuit_n6_TH_4 : VecMcCircuit where
  numInputs := 6
  gates := [⟨6, 10⟩, ⟨46, 48⟩, ⟨62, 64⟩, ⟨418, 642⟩]
  outMasks := [0x482]

/-- 5. `n = 6` `TH_4`: 4 AND gates, AND-depth 2. -/
theorem cert_n6_TH_4 :
    isWellFormedCircuit circuit_n6_TH_4 = true ∧
      circuit_n6_TH_4.gates.length = 4 ∧
      circuitAndDepth circuit_n6_TH_4 = 2 ∧
      (∀ x : Fin (2 ^ 6),
        evalMcPointwise circuit_n6_TH_4 x.val = ([0xfee8e880e8808000] : List Nat).map (fun t => t.testBit x.val)) := by
  have hwf : isWellFormedCircuit circuit_n6_TH_4 = true := by decide
  have hd : circuitAndDepth circuit_n6_TH_4 = 2 := by decide
  have hvec : evalVecOutputs circuit_n6_TH_4 = [0xfee8e880e8808000] := by decide
  exact ⟨hwf, rfl, hd, cert_of_vec hvec⟩

def circuit_n6_MAJ_6_ge4 : VecMcCircuit where
  numInputs := 6
  gates := [⟨6, 10⟩, ⟨46, 48⟩, ⟨62, 64⟩, ⟨418, 642⟩]
  outMasks := [0x482]

/-- 6. `n = 6` `MAJ_6_ge4`: 4 AND gates, AND-depth 2. -/
theorem cert_n6_MAJ_6_ge4 :
    isWellFormedCircuit circuit_n6_MAJ_6_ge4 = true ∧
      circuit_n6_MAJ_6_ge4.gates.length = 4 ∧
      circuitAndDepth circuit_n6_MAJ_6_ge4 = 2 ∧
      (∀ x : Fin (2 ^ 6),
        evalMcPointwise circuit_n6_MAJ_6_ge4 x.val = ([0xfee8e880e8808000] : List Nat).map (fun t => t.testBit x.val)) := by
  have hwf : isWellFormedCircuit circuit_n6_MAJ_6_ge4 = true := by decide
  have hd : circuitAndDepth circuit_n6_MAJ_6_ge4 = 2 := by decide
  have hvec : evalVecOutputs circuit_n6_MAJ_6_ge4 = [0xfee8e880e8808000] := by decide
  exact ⟨hwf, rfl, hd, cert_of_vec hvec⟩

def circuit_n6_sigma_4 : VecMcCircuit where
  numInputs := 6
  gates := [⟨6, 10⟩, ⟨46, 48⟩, ⟨62, 64⟩, ⟨418, 642⟩]
  outMasks := [0x482]

/-- 7. `n = 6` `sigma_4`: 4 AND gates, AND-depth 2. -/
theorem cert_n6_sigma_4 :
    isWellFormedCircuit circuit_n6_sigma_4 = true ∧
      circuit_n6_sigma_4.gates.length = 4 ∧
      circuitAndDepth circuit_n6_sigma_4 = 2 ∧
      (∀ x : Fin (2 ^ 6),
        evalMcPointwise circuit_n6_sigma_4 x.val = ([0xfee8e880e8808000] : List Nat).map (fun t => t.testBit x.val)) := by
  have hwf : isWellFormedCircuit circuit_n6_sigma_4 = true := by decide
  have hd : circuitAndDepth circuit_n6_sigma_4 = 2 := by decide
  have hvec : evalVecOutputs circuit_n6_sigma_4 = [0xfee8e880e8808000] := by decide
  exact ⟨hwf, rfl, hd, cert_of_vec hvec⟩

def circuit_n6_EXACT_5 : VecMcCircuit where
  numInputs := 6
  gates := [⟨66, 96⟩, ⟨106, 216⟩, ⟨190, 192⟩, ⟨930, 354⟩]
  outMasks := [0x562]

/-- 8. `n = 6` `EXACT_5`: 4 AND gates, AND-depth 3. -/
theorem cert_n6_EXACT_5 :
    isWellFormedCircuit circuit_n6_EXACT_5 = true ∧
      circuit_n6_EXACT_5.gates.length = 4 ∧
      circuitAndDepth circuit_n6_EXACT_5 = 3 ∧
      (∀ x : Fin (2 ^ 6),
        evalMcPointwise circuit_n6_EXACT_5 x.val = ([0x6880800080000000] : List Nat).map (fun t => t.testBit x.val)) := by
  have hwf : isWellFormedCircuit circuit_n6_EXACT_5 = true := by decide
  have hd : circuitAndDepth circuit_n6_EXACT_5 = 3 := by decide
  have hvec : evalVecOutputs circuit_n6_EXACT_5 = [0x6880800080000000] := by decide
  exact ⟨hwf, rfl, hd, cert_of_vec hvec⟩

def circuit_n6_sigma_5 : VecMcCircuit where
  numInputs := 6
  gates := [⟨66, 96⟩, ⟨106, 216⟩, ⟨190, 192⟩, ⟨930, 354⟩]
  outMasks := [0x562]

/-- 9. `n = 6` `sigma_5`: 4 AND gates, AND-depth 3. -/
theorem cert_n6_sigma_5 :
    isWellFormedCircuit circuit_n6_sigma_5 = true ∧
      circuit_n6_sigma_5.gates.length = 4 ∧
      circuitAndDepth circuit_n6_sigma_5 = 3 ∧
      (∀ x : Fin (2 ^ 6),
        evalMcPointwise circuit_n6_sigma_5 x.val = ([0x6880800080000000] : List Nat).map (fun t => t.testBit x.val)) := by
  have hwf : isWellFormedCircuit circuit_n6_sigma_5 = true := by decide
  have hd : circuitAndDepth circuit_n6_sigma_5 = 3 := by decide
  have hvec : evalVecOutputs circuit_n6_sigma_5 = [0x6880800080000000] := by decide
  exact ⟨hwf, rfl, hd, cert_of_vec hvec⟩

def circuit_n6_TH_5 : VecMcCircuit where
  numInputs := 6
  gates := [⟨124, 66⟩, ⟨8, 2⟩, ⟨182, 434⟩, ⟨294, 48⟩, ⟨690, 1186⟩]
  outMasks := [0xab2]

/-- 10. `n = 6` `TH_5`: 5 AND gates, AND-depth 3. -/
theorem cert_n6_TH_5 :
    isWellFormedCircuit circuit_n6_TH_5 = true ∧
      circuit_n6_TH_5.gates.length = 5 ∧
      circuitAndDepth circuit_n6_TH_5 = 3 ∧
      (∀ x : Fin (2 ^ 6),
        evalMcPointwise circuit_n6_TH_5 x.val = ([0xe880800080000000] : List Nat).map (fun t => t.testBit x.val)) := by
  have hwf : isWellFormedCircuit circuit_n6_TH_5 = true := by decide
  have hd : circuitAndDepth circuit_n6_TH_5 = 3 := by decide
  have hvec : evalVecOutputs circuit_n6_TH_5 = [0xe880800080000000] := by decide
  exact ⟨hwf, rfl, hd, cert_of_vec hvec⟩

def circuit_n6_EXACT_4 : VecMcCircuit where
  numInputs := 6
  gates := [⟨78, 92⟩, ⟨54, 58⟩, ⟨16, 50⟩, ⟨674, 146⟩, ⟨428, 1614⟩]
  outMasks := [0xe4e]

/-- 11. `n = 6` `EXACT_4`: 5 AND gates, AND-depth 3. -/
theorem cert_n6_EXACT_4 :
    isWellFormedCircuit circuit_n6_EXACT_4 = true ∧
      circuit_n6_EXACT_4.gates.length = 5 ∧
      circuitAndDepth circuit_n6_EXACT_4 = 3 ∧
      (∀ x : Fin (2 ^ 6),
        evalMcPointwise circuit_n6_EXACT_4 x.val = ([0x1668688068808000] : List Nat).map (fun t => t.testBit x.val)) := by
  have hwf : isWellFormedCircuit circuit_n6_EXACT_4 = true := by decide
  have hd : circuitAndDepth circuit_n6_EXACT_4 = 3 := by decide
  have hvec : evalVecOutputs circuit_n6_EXACT_4 = [0x1668688068808000] := by decide
  exact ⟨hwf, rfl, hd, cert_of_vec hvec⟩

def circuit_n6_EXACT_2 : VecMcCircuit where
  numInputs := 6
  gates := [⟨78, 92⟩, ⟨54, 58⟩, ⟨17, 51⟩, ⟨674, 146⟩, ⟨429, 1614⟩]
  outMasks := [0xe4e]

/-- 12. `n = 6` `EXACT_2`: 5 AND gates, AND-depth 3. -/
theorem cert_n6_EXACT_2 :
    isWellFormedCircuit circuit_n6_EXACT_2 = true ∧
      circuit_n6_EXACT_2.gates.length = 5 ∧
      circuitAndDepth circuit_n6_EXACT_2 = 3 ∧
      (∀ x : Fin (2 ^ 6),
        evalMcPointwise circuit_n6_EXACT_2 x.val = ([0x1011601161668] : List Nat).map (fun t => t.testBit x.val)) := by
  have hwf : isWellFormedCircuit circuit_n6_EXACT_2 = true := by decide
  have hd : circuitAndDepth circuit_n6_EXACT_2 = 3 := by decide
  have hvec : evalVecOutputs circuit_n6_EXACT_2 = [0x1011601161668] := by decide
  exact ⟨hwf, rfl, hd, cert_of_vec hvec⟩


/-! ## Section 2: Cryptographic S-Box Vectorized Shared-AND Circuits -/

def circuit_PRESENT_4bit : VecMcCircuit where
  numInputs := 4
  gates := [⟨12, 20⟩, ⟨4, 8⟩, ⟨36, 78⟩, ⟨110, 30⟩]
  outMasks := [0x5a, 0xd4, 0x137, 0xf3]

/-- 13. PRESENT 4-bit S-box: 4 AND gates, AND-depth 2. -/
theorem cert_PRESENT_4bit :
    isWellFormedCircuit circuit_PRESENT_4bit = true ∧
      circuit_PRESENT_4bit.gates.length = 4 ∧
      circuitAndDepth circuit_PRESENT_4bit = 2 ∧
      (∀ x : Fin (2 ^ 4),
        evalMcPointwise circuit_PRESENT_4bit x.val = ([0x659a, 0xa74c, 0x3687, 0xed9] : List Nat).map (fun t => t.testBit x.val)) := by
  have hwf : isWellFormedCircuit circuit_PRESENT_4bit = true := by decide
  have hd : circuitAndDepth circuit_PRESENT_4bit = 2 := by decide
  have hvec : evalVecOutputs circuit_PRESENT_4bit = [0x659a, 0xa74c, 0x3687, 0xed9] := by decide
  exact ⟨hwf, rfl, hd, cert_of_vec hvec⟩

def circuit_Ascon_5bit : VecMcCircuit where
  numInputs := 5
  gates := [⟨34, 16⟩, ⟨16, 24⟩, ⟨24, 4⟩, ⟨4, 6⟩, ⟨6, 34⟩]
  outMasks := [0x56, 0x638, 0x21f, 0x1ae, 0xec]

/-- 14. Ascon 5-bit S-box: 5 AND gates, AND-depth 1. -/
theorem cert_Ascon_5bit :
    isWellFormedCircuit circuit_Ascon_5bit = true ∧
      circuit_Ascon_5bit.gates.length = 5 ∧
      circuitAndDepth circuit_Ascon_5bit = 1 ∧
      (∀ x : Fin (2 ^ 5),
        evalMcPointwise circuit_Ascon_5bit x.val = ([0xcc663366, 0xf00f6996, 0xd22dd22d, 0x6aa99556, 0x99c3993c] : List Nat).map (fun t => t.testBit x.val)) := by
  have hwf : isWellFormedCircuit circuit_Ascon_5bit = true := by decide
  have hd : circuitAndDepth circuit_Ascon_5bit = 1 := by decide
  have hvec : evalVecOutputs circuit_Ascon_5bit = [0xcc663366, 0xf00f6996, 0xd22dd22d, 0x6aa99556, 0x99c3993c] := by decide
  exact ⟨hwf, rfl, hd, cert_of_vec hvec⟩

def circuit_Keccak_chi_5bit : VecMcCircuit where
  numInputs := 5
  gates := [⟨4, 8⟩, ⟨8, 16⟩, ⟨16, 32⟩, ⟨32, 2⟩, ⟨2, 4⟩]
  outMasks := [0x4a, 0x94, 0x128, 0x212, 0x424]

/-- 15. Keccak-chi 5-bit S-box: 5 AND gates, AND-depth 1. -/
theorem cert_Keccak_chi_5bit :
    isWellFormedCircuit circuit_Keccak_chi_5bit = true ∧
      circuit_Keccak_chi_5bit.gates.length = 5 ∧
      circuitAndDepth circuit_Keccak_chi_5bit = 1 ∧
      (∀ x : Fin (2 ^ 5),
        evalMcPointwise circuit_Keccak_chi_5bit x.val = ([0x9a9a9a9a, 0xc3ccc3cc, 0xf00ff0f0, 0xff0055aa, 0xbbbb4444] : List Nat).map (fun t => t.testBit x.val)) := by
  have hwf : isWellFormedCircuit circuit_Keccak_chi_5bit = true := by decide
  have hd : circuitAndDepth circuit_Keccak_chi_5bit = 1 := by decide
  have hvec : evalVecOutputs circuit_Keccak_chi_5bit = [0x9a9a9a9a, 0xc3ccc3cc, 0xf00ff0f0, 0xff0055aa, 0xbbbb4444] := by decide
  exact ⟨hwf, rfl, hd, cert_of_vec hvec⟩

def circuit_Dillon_6bit_APN : VecMcCircuit where
  numInputs := 6
  gates := [⟨2, 4⟩, ⟨2, 8⟩, ⟨4, 8⟩, ⟨128, 8⟩, ⟨688, 1964⟩, ⟨684, 1930⟩, ⟨466, 1944⟩, ⟨1566, 264⟩, ⟨16584, 1948⟩, ⟨1488, 302⟩, ⟨16, 32⟩, ⟨16, 64⟩, ⟨131168, 393296⟩, ⟨131138, 30⟩, ⟨933926, 262174⟩, ⟨922966, 4⟩, ⟨262218, 262152⟩, ⟨671776, 131080⟩, ⟨524288, 131112⟩, ⟨8389750, 64⟩, ⟨4, 100⟩, ⟨168296492, 4160⟩]
  outMasks := [0x800f97a, 0xc8c3902, 0xc8d2e18, 0x1396f6a0, 0x185601a8, 0x18247084]

/-- 16. Dillon 6-bit APN permutation: full 6-output shared-AND circuit, 22 AND gates, AND-depth 4. -/
theorem cert_Dillon_6bit_APN :
    isWellFormedCircuit circuit_Dillon_6bit_APN = true ∧
      circuit_Dillon_6bit_APN.gates.length = 22 ∧
      circuitAndDepth circuit_Dillon_6bit_APN = 4 ∧
      (∀ x : Fin (2 ^ 6),
        evalMcPointwise circuit_Dillon_6bit_APN x.val = ([0x428b5f69bd74a096, 0x2899ca84357bd766, 0xe7609f18334bb4cc, 0x9b30ce039495fd9a, 0x8a7a218bdfe384e2, 0xea4f8cbf41148d4e] : List Nat).map (fun t => t.testBit x.val)) := by
  have hwf : isWellFormedCircuit circuit_Dillon_6bit_APN = true := by decide
  have hd : circuitAndDepth circuit_Dillon_6bit_APN = 4 := by decide
  have hvec : evalVecOutputs circuit_Dillon_6bit_APN = [0x428b5f69bd74a096, 0x2899ca84357bd766, 0xe7609f18334bb4cc, 0x9b30ce039495fd9a, 0x8a7a218bdfe384e2, 0xea4f8cbf41148d4e] := by decide
  exact ⟨hwf, rfl, hd, cert_of_vec hvec⟩

def circuit_AES_8bit_32AND : VecMcCircuit where
  numInputs := 8
  gates := [⟨230, 6⟩, ⟨112, 104⟩, ⟨150, 110⟩, ⟨132, 312⟩, ⟨400, 208⟩, ⟨276, 488⟩, ⟨98, 318⟩, ⟨480, 184⟩, ⟨386, 390⟩, ⟨15680, 200004⟩, ⟨188764, 289532⟩, ⟨1009592, 284604⟩, ⟨27388, 362212⟩, ⟨2263968, 2374976⟩, ⟨643416, 224⟩, ⟨5180740, 24⟩, ⟨4643868, 248⟩, ⟨2747416, 444⟩, ⟨5990328, 320⟩, ⟨7506848, 252⟩, ⟨2112832, 348⟩, ⟨1338108, 344⟩, ⟨3430332, 4⟩, ⟨643416, 6⟩, ⟨5180740, 104⟩, ⟨4643868, 110⟩, ⟨2747416, 312⟩, ⟨5990328, 208⟩, ⟨7506848, 488⟩, ⟨2112832, 318⟩, ⟨1338108, 184⟩, ⟨3430332, 390⟩]
  outMasks := [0x15bd9800001, 0xe87b000001, 0x16e0f000000, 0x15b1a800000, 0x19861800000, 0xc30f000001, 0xf000001, 0x186d9800000]

/-- 17. AES 8-bit S-box: 32 AND gates, AND-depth 5. -/
theorem cert_AES_8bit_32AND :
    isWellFormedCircuit circuit_AES_8bit_32AND = true ∧
      circuit_AES_8bit_32AND.gates.length = 32 ∧
      circuitAndDepth circuit_AES_8bit_32AND = 5 ∧
      (∀ x : Fin (2 ^ 8),
        evalMcPointwise circuit_AES_8bit_32AND x.val = ([0x4f1ead396f247a0410bdb210c006eab568ab4bfa8acb7a13b14ede67096c6eed, 0xc870974094ead8a96a450b2ef33486b4e61a4c5e97816f7a7bae007d4c53fc7d, 0xac39b6c0d6ce2efc577d64e03b0c3ffb23a869a2a428c424a16387fb3b48b4c6, 0x4e9ddb76c892fb1be9da849cf6ac6c1b2568ea2effa8527d109020a2193d586a, 0xf210a3aece472e532624b286bc48ecb4f7f17a494ce30f58c2b0f97752b8b11e, 0x54b248130b4f256f7d8dcc4706319e086bc2aa4e0d787aa4f8045f7b6d98dd7f, 0x21e0b833255917823f6bcb91b30db559e4851b3bf3ab2560980a3cc2c2fdb4ff, 0x52379de7b844e3e14cb3770196ca0329e7bac28f866aac825caa2ec7bf977090] : List Nat).map (fun t => t.testBit x.val)) := by
  have hwf : isWellFormedCircuit circuit_AES_8bit_32AND = true := by decide
  have hd : circuitAndDepth circuit_AES_8bit_32AND = 5 := by decide
  have hvec : evalVecOutputs circuit_AES_8bit_32AND = [0x4f1ead396f247a0410bdb210c006eab568ab4bfa8acb7a13b14ede67096c6eed, 0xc870974094ead8a96a450b2ef33486b4e61a4c5e97816f7a7bae007d4c53fc7d, 0xac39b6c0d6ce2efc577d64e03b0c3ffb23a869a2a428c424a16387fb3b48b4c6, 0x4e9ddb76c892fb1be9da849cf6ac6c1b2568ea2effa8527d109020a2193d586a, 0xf210a3aece472e532624b286bc48ecb4f7f17a494ce30f58c2b0f97752b8b11e, 0x54b248130b4f256f7d8dcc4706319e086bc2aa4e0d787aa4f8045f7b6d98dd7f, 0x21e0b833255917823f6bcb91b30db559e4851b3bf3ab2560980a3cc2c2fdb4ff, 0x52379de7b844e3e14cb3770196ca0329e7bac28f866aac825caa2ec7bf977090] := by decide
  exact ⟨hwf, rfl, hd, cert_of_vec hvec⟩

def circuit_AES_8bit_33AND_d4 : VecMcCircuit where
  numInputs := 8
  gates := [⟨230, 6⟩, ⟨112, 104⟩, ⟨150, 110⟩, ⟨132, 312⟩, ⟨400, 208⟩, ⟨276, 488⟩, ⟨98, 318⟩, ⟨480, 184⟩, ⟨386, 390⟩, ⟨223160, 100068⟩, ⟨208900, 27388⟩, ⟨643416, 125976⟩, ⟨624356, 119128⟩, ⟨208900, 428960⟩, ⟨15680, 289532⟩, ⟨6500356, 224⟩, ⟨2285916, 24⟩, ⟨4313432, 248⟩, ⟨5466040, 444⟩, ⟨13107200, 320⟩, ⟨10184632, 252⟩, ⟨3168188, 348⟩, ⟨15393116, 344⟩, ⟨14333664, 4⟩, ⟨6500356, 6⟩, ⟨2285916, 104⟩, ⟨4313432, 110⟩, ⟨5466040, 312⟩, ⟨13107200, 208⟩, ⟨10184632, 488⟩, ⟨3168188, 318⟩, ⟨15393116, 184⟩, ⟨14333664, 390⟩]
  outMasks := [0x2b7b3000001, 0x1d0f6000001, 0x2dc1e000000, 0x2b635000000, 0x330c3000000, 0x1861e000001, 0x1e000001, 0x30db3000000]

/-- 18. AES 8-bit S-box: 33 AND gates, AND-depth 4. -/
theorem cert_AES_8bit_33AND_d4 :
    isWellFormedCircuit circuit_AES_8bit_33AND_d4 = true ∧
      circuit_AES_8bit_33AND_d4.gates.length = 33 ∧
      circuitAndDepth circuit_AES_8bit_33AND_d4 = 4 ∧
      (∀ x : Fin (2 ^ 8),
        evalMcPointwise circuit_AES_8bit_33AND_d4 x.val = ([0x4f1ead396f247a0410bdb210c006eab568ab4bfa8acb7a13b14ede67096c6eed, 0xc870974094ead8a96a450b2ef33486b4e61a4c5e97816f7a7bae007d4c53fc7d, 0xac39b6c0d6ce2efc577d64e03b0c3ffb23a869a2a428c424a16387fb3b48b4c6, 0x4e9ddb76c892fb1be9da849cf6ac6c1b2568ea2effa8527d109020a2193d586a, 0xf210a3aece472e532624b286bc48ecb4f7f17a494ce30f58c2b0f97752b8b11e, 0x54b248130b4f256f7d8dcc4706319e086bc2aa4e0d787aa4f8045f7b6d98dd7f, 0x21e0b833255917823f6bcb91b30db559e4851b3bf3ab2560980a3cc2c2fdb4ff, 0x52379de7b844e3e14cb3770196ca0329e7bac28f866aac825caa2ec7bf977090] : List Nat).map (fun t => t.testBit x.val)) := by
  have hwf : isWellFormedCircuit circuit_AES_8bit_33AND_d4 = true := by decide
  have hd : circuitAndDepth circuit_AES_8bit_33AND_d4 = 4 := by decide
  have hvec : evalVecOutputs circuit_AES_8bit_33AND_d4 = [0x4f1ead396f247a0410bdb210c006eab568ab4bfa8acb7a13b14ede67096c6eed, 0xc870974094ead8a96a450b2ef33486b4e61a4c5e97816f7a7bae007d4c53fc7d, 0xac39b6c0d6ce2efc577d64e03b0c3ffb23a869a2a428c424a16387fb3b48b4c6, 0x4e9ddb76c892fb1be9da849cf6ac6c1b2568ea2effa8527d109020a2193d586a, 0xf210a3aece472e532624b286bc48ecb4f7f17a494ce30f58c2b0f97752b8b11e, 0x54b248130b4f256f7d8dcc4706319e086bc2aa4e0d787aa4f8045f7b6d98dd7f, 0x21e0b833255917823f6bcb91b30db559e4851b3bf3ab2560980a3cc2c2fdb4ff, 0x52379de7b844e3e14cb3770196ca0329e7bac28f866aac825caa2ec7bf977090] := by decide
  exact ⟨hwf, rfl, hd, cert_of_vec hvec⟩

/-- 19. Standalone pure-`Init` PRESENT 4-bit S-box 4-AND circuit certificate (for isolated Challenge replay). -/
theorem present_4bit_sbox_mc4_init :
    ∃ (gates : List (Nat × Nat)) (outMasks : List Nat),
      gates.length = 4 ∧
      outMasks.length = 4 ∧
      (∀ x : Fin 16,
        let xorMask := fun (ws : List Bool) (m : Nat) =>
          (List.range ws.length).foldl
            (fun acc i => if m.testBit i then xor acc (ws.getD i false) else acc) false
        let ws := gates.foldl
          (fun acc g => acc ++ [xorMask acc g.1 && xorMask acc g.2])
          (true :: (List.range 4).map (fun i => x.val.testBit i))
        outMasks.map (xorMask ws) =
          ([0x659a, 0xa74c, 0x3687, 0xed9] : List Nat).map (fun t => t.testBit x.val)) := by
  refine ⟨[(12, 20), (4, 8), (36, 78), (110, 30)], [0x5a, 0xd4, 0x137, 0xf3], rfl, rfl, ?_⟩
  decide

def circuit_GIFT_4bit : VecMcCircuit where
  numInputs := 4
  gates := [⟨2, 10⟩, ⟨16, 38⟩, ⟨62, 66⟩, ⟨38, 116⟩]
  outMasks := [0x11b, 0x13c, 0x1c8, 0x42]

/-- 20. GIFT 4-bit S-box: 4 AND gates, AND-depth 3. -/
theorem cert_GIFT_4bit :
    isWellFormedCircuit circuit_GIFT_4bit = true ∧
      circuit_GIFT_4bit.gates.length = 4 ∧
      circuitAndDepth circuit_GIFT_4bit = 3 ∧
      (∀ x : Fin (2 ^ 4),
        evalMcPointwise circuit_GIFT_4bit x.val = ([0x1ee1, 0x8d72, 0x9a3c, 0xc6aa] : List Nat).map (fun t => t.testBit x.val)) := by
  have hwf : isWellFormedCircuit circuit_GIFT_4bit = true := by decide
  have hd : circuitAndDepth circuit_GIFT_4bit = 3 := by decide
  have hvec : evalVecOutputs circuit_GIFT_4bit = [0x1ee1, 0x8d72, 0x9a3c, 0xc6aa] := by decide
  exact ⟨hwf, rfl, hd, cert_of_vec hvec⟩

def circuit_RECTANGLE_4bit : VecMcCircuit where
  numInputs := 4
  gates := [⟨2, 6⟩, ⟨4, 16⟩, ⟨52, 76⟩, ⟨70, 122⟩]
  outMasks := [0x38, 0x4f, 0xff, 0x114]

/-- 21. RECTANGLE 4-bit S-box: 4 AND gates, AND-depth 2. -/
theorem cert_RECTANGLE_4bit :
    isWellFormedCircuit circuit_RECTANGLE_4bit = true ∧
      circuit_RECTANGLE_4bit.gates.length = 4 ∧
      circuitAndDepth circuit_RECTANGLE_4bit = 2 ∧
      (∀ x : Fin (2 ^ 4),
        evalMcPointwise circuit_RECTANGLE_4bit x.val = ([0x2dd2, 0xa569, 0x6867, 0x39ac] : List Nat).map (fun t => t.testBit x.val)) := by
  have hwf : isWellFormedCircuit circuit_RECTANGLE_4bit = true := by decide
  have hd : circuitAndDepth circuit_RECTANGLE_4bit = 2 := by decide
  have hvec : evalVecOutputs circuit_RECTANGLE_4bit = [0x2dd2, 0xa569, 0x6867, 0x39ac] := by decide
  exact ⟨hwf, rfl, hd, cert_of_vec hvec⟩

def circuit_Piccolo_4bit : VecMcCircuit where
  numInputs := 4
  gates := [⟨8, 12⟩, ⟨52, 60⟩, ⟨10, 58⟩, ⟨26, 52⟩]
  outMasks := [0x104, 0x189, 0x35, 0x67]

/-- 22. Piccolo 4-bit S-box: 4 AND gates, AND-depth 2. -/
theorem cert_Piccolo_4bit :
    isWellFormedCircuit circuit_Piccolo_4bit = true ∧
      circuit_Piccolo_4bit.gates.length = 4 ∧
      circuitAndDepth circuit_Piccolo_4bit = 2 ∧
      (∀ x : Fin (2 ^ 4),
        evalMcPointwise circuit_Piccolo_4bit x.val = ([0xcd94, 0x1e1d, 0xfc03, 0xaaa5] : List Nat).map (fun t => t.testBit x.val)) := by
  have hwf : isWellFormedCircuit circuit_Piccolo_4bit = true := by decide
  have hd : circuitAndDepth circuit_Piccolo_4bit = 2 := by decide
  have hvec : evalVecOutputs circuit_Piccolo_4bit = [0xcd94, 0x1e1d, 0xfc03, 0xaaa5] := by decide
  exact ⟨hwf, rfl, hd, cert_of_vec hvec⟩

def circuit_SKINNY64_4bit : VecMcCircuit where
  numInputs := 4
  gates := [⟨8, 12⟩, ⟨52, 60⟩, ⟨10, 58⟩, ⟨26, 52⟩]
  outMasks := [0x104, 0x188, 0x35, 0x67]

/-- 23. SKINNY-64 4-bit S-box: 4 AND gates, AND-depth 2. -/
theorem cert_SKINNY64_4bit :
    isWellFormedCircuit circuit_SKINNY64_4bit = true ∧
      circuit_SKINNY64_4bit.gates.length = 4 ∧
      circuitAndDepth circuit_SKINNY64_4bit = 2 ∧
      (∀ x : Fin (2 ^ 4),
        evalMcPointwise circuit_SKINNY64_4bit x.val = ([0xcd94, 0xe1e2, 0xfc03, 0xaaa5] : List Nat).map (fun t => t.testBit x.val)) := by
  have hwf : isWellFormedCircuit circuit_SKINNY64_4bit = true := by decide
  have hd : circuitAndDepth circuit_SKINNY64_4bit = 2 := by decide
  have hvec : evalVecOutputs circuit_SKINNY64_4bit = [0xcd94, 0xe1e2, 0xfc03, 0xaaa5] := by decide
  exact ⟨hwf, rfl, hd, cert_of_vec hvec⟩

def circuit_Serpent_S0_4bit : VecMcCircuit where
  numInputs := 4
  gates := [⟨18, 20⟩, ⟨16, 18⟩, ⟨84, 120⟩, ⟨28, 54⟩]
  outMasks := [0x17f, 0x107, 0x1c0, 0x4e]

/-- 24. Serpent S0 4-bit S-box: 4 AND gates, AND-depth 2. -/
theorem cert_Serpent_S0_4bit :
    isWellFormedCircuit circuit_Serpent_S0_4bit = true ∧
      circuit_Serpent_S0_4bit.gates.length = 4 ∧
      circuitAndDepth circuit_Serpent_S0_4bit = 2 ∧
      (∀ x : Fin (2 ^ 4),
        evalMcPointwise circuit_Serpent_S0_4bit x.val = ([0x52cd, 0x19b5, 0x9764, 0xc396] : List Nat).map (fun t => t.testBit x.val)) := by
  have hwf : isWellFormedCircuit circuit_Serpent_S0_4bit = true := by decide
  have hd : circuitAndDepth circuit_Serpent_S0_4bit = 2 := by decide
  have hvec : evalVecOutputs circuit_Serpent_S0_4bit = [0x52cd, 0x19b5, 0x9764, 0xc396] := by decide
  exact ⟨hwf, rfl, hd, cert_of_vec hvec⟩

end Math.SboxComplexity
