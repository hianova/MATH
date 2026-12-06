/-
  Math.RamseyR3333Cert — Pure-Init Lean 4.36.0 Certificate for R(3,3,3,3) >= 51
  ===============================================================================
  Pure-Init Lean 4.36.0 (zero sorry, zero axioms, zero Mathlib, zero native_decide).
  Certifies an explicit 4-coloring of K_50 (Chung 3 x GF(16) + 2 construction)
  with 0 monochromatic triangles across all C(50, 3) = 19,600 vertex triples.
-/
import Math.Wave4RamseyCert

namespace Math.RamseyR3333Cert

open Math.Wave4RamseyCert

private def adjC0 : List Nat := [
  111086107923714,
  169344118057473,
  163836090934536,
  116553064421892,
  95107822934304,
  186092477261328,
  97993990624896,
  182587683285312,
  9229888914069,
  5059479863658,
  2838974433381,
  1554780259482,
  141106855813209,
  71094594179238,
  35566624276566,
  18305150763177,
  7852314869760,
  12199882948608,
  14848118231040,
  15677249298432,
  123429374592000,
  194068500645888,
  228803662905600,
  246446331658752,
  39614366744640,
  26438484951168,
  141896325791760,
  72631657431072,
  73048923570180,
  142593100349448,
  27281858822145,
  40544730480642,
  844425049957640,
  281475162872324,
  562950180017410,
  844425169365505,
  844426813527680,
  844427891419456,
  562953444677920,
  844428690630160,
  844425534572645,
  844425333507226,
  562952118534805,
  844426038346090,
  844426044801110,
  844427105943721,
  844425346424921,
  844425548796070,
  276780577456128,
  281462091808768
]
private def adjC1 : List Nat := [
  424562653669516,
  353025660294220,
  607535077949987,
  585269896102163,
  44195809231560,
  22201008996804,
  706747809933362,
  72311345779761,
  320516903832616,
  21170232577044,
  154105620734850,
  83649886425921,
  55149563463810,
  53963060921409,
  501936328290856,
  215783792455956,
  501936328290856,
  215783792455956,
  55149563463810,
  53963060921409,
  154105620734850,
  83649886425921,
  320516903832616,
  21170232577044,
  143797856512050,
  635261299201073,
  44195809231560,
  22201008996804,
  607535077949987,
  22319942680851,
  424562653669516,
  353025660294220,
  44585124528675,
  585269896102163,
  424562653669516,
  71550683583564,
  143797856512050,
  72311345779761,
  325670785942216,
  22201008996804,
  154105620734850,
  83649886425921,
  320516903832616,
  21170232577044,
  220461351580200,
  215783792455956,
  55149563463810,
  53963060921409,
  567643283210499,
  281483868635212
]
private def adjC2 : List Nat := [
  590233738805248,
  603495529512960,
  354524323184640,
  424068170252288,
  986317905526784,
  917052904308736,
  321087503400960,
  870860477562880,
  791752902443008,
  1090872993120256,
  967855195553792,
  1038495813468160,
  859274327097344,
  860104144715776,
  570803653574656,
  856624415703040,
  17594686013526,
  35186150555817,
  70370439209049,
  140740072312998,
  1101006899301,
  2201809323162,
  4399497740949,
  8798932566378,
  68762818176,
  137462720832,
  275018766624,
  549833057808,
  4837696776,
  8869288452,
  19333027074,
  35444582913,
  73049072212176,
  142593451107552,
  27282706023024,
  40546638791088,
  39612500181261,
  26435557278222,
  141892901676039,
  72628031199243,
  123428771254296,
  194068099424292,
  228801502015554,
  246445231878273,
  7851200286081,
  12197707255362,
  14847702206244,
  15676631157528,
  48892,
  65459
]
private def adjC3 : List Nat := [
  17406444144,
  34598977968,
  4414773456,
  8776066272,
  278369149959,
  553516275723,
  70602883341,
  140400214542,
  4400211652674,
  8797201281153,
  1100116119576,
  2199426687012,
  70369160464164,
  140738107018008,
  17593300684161,
  35186547887682,
  598516577602945,
  862730080751170,
  985531785676580,
  915519523785496,
  847263903567896,
  845979708350500,
  572179838169154,
  849484401651841,
  942418903990541,
  464062626415118,
  939532685943815,
  1030517273139211,
  445310799190224,
  960977457652960,
  674034987582064,
  732291924001200,
  163836365176836,
  116552806825992,
  111087187263489,
  169343055364098,
  97994017144896,
  182587673411712,
  95107896639504,
  186092420202528,
  2840468653056,
  1557564229632,
  9231335948544,
  5062311019008,
  35569124130816,
  18306929098752,
  141108550569984,
  71097177612288,
  1069416448,
  3992911872
]

private def rowAt (rows : List Nat) (u : Nat) : Nat :=
  match rows[u]? with
  | some x => x
  | none => 0

def edgeCol50 (u v : Nat) : Nat :=
  if (rowAt adjC0 u).testBit v then 0
  else if (rowAt adjC1 u).testBit v then 1
  else if (rowAt adjC2 u).testBit v then 2
  else if (rowAt adjC3 u).testBit v then 3
  else 4

private def checkAllCovered50 : Bool :=
  forallPow2 (fun u =>
    if u < 50 then
      forallPow2 (fun v =>
        if u < v && v < 50 then
          decide ((rowAt adjC0 u ||| rowAt adjC1 u ||| rowAt adjC2 u ||| rowAt adjC3 u).testBit v = true)
        else true) 6 0
    else true) 6 0

private def checkColorNoTri (rows : List Nat) (uLo uHi : Nat) : Bool :=
  forallPow2 (fun u =>
    if uLo ≤ u && u < uHi then
      let ru := rowAt rows u
      forallPow2 (fun v =>
        if u < v && v < 50 && ru.testBit v then
          ((ru &&& rowAt rows v) >>> (v + 1)) == 0
        else true) 6 0
    else true) 6 0

private def checkColorDisjoint (rA rB : List Nat) : Bool :=
  forallPow2 (fun u =>
    if u < 50 then (rowAt rA u &&& rowAt rB u) == 0 else true) 6 0

private theorem k50_covered_ok : checkAllCovered50 = true := by decide
private theorem k50_disjoint_ok :
    checkColorDisjoint adjC0 adjC1 = true ∧
    checkColorDisjoint adjC0 adjC2 = true ∧
    checkColorDisjoint adjC0 adjC3 = true ∧
    checkColorDisjoint adjC1 adjC2 = true ∧
    checkColorDisjoint adjC1 adjC3 = true ∧
    checkColorDisjoint adjC2 adjC3 = true := by decide

private theorem k50_c0_lo : checkColorNoTri adjC0 0 25 = true := by decide
private theorem k50_c0_hi : checkColorNoTri adjC0 25 50 = true := by decide
private theorem k50_c1_lo : checkColorNoTri adjC1 0 25 = true := by decide
private theorem k50_c1_hi : checkColorNoTri adjC1 25 50 = true := by decide
private theorem k50_c2_lo : checkColorNoTri adjC2 0 25 = true := by decide
private theorem k50_c2_hi : checkColorNoTri adjC2 25 50 = true := by decide
private theorem k50_c3_lo : checkColorNoTri adjC3 0 25 = true := by decide
private theorem k50_c3_hi : checkColorNoTri adjC3 25 50 = true := by decide

private theorem checkAllCovered50_sound (u v : Nat) (huv : u < v) (hv : v < 50) :
    (rowAt adjC0 u).testBit v = true ∨
    (rowAt adjC1 u).testBit v = true ∨
    (rowAt adjC2 u).testBit v = true ∨
    (rowAt adjC3 u).testBit v = true := by
  have hu := forallPow2_sound _ 6 0 k50_covered_ok u (Nat.zero_le _) (by omega)
  have hlt50 : u < 50 := by omega
  simp only [hlt50, ↓reduceIte] at hu
  have hvv := forallPow2_sound _ 6 0 hu v (Nat.zero_le _) (by omega)
  have hcond : (u < v && v < 50) = true := by simp [huv, hv]
  rw [hcond] at hvv
  simp only [↓reduceIte, decide_eq_true_eq, Nat.testBit_or, Bool.or_eq_true] at hvv
  rcases hvv with (((h0 | h1) | h2) | h3)
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr h3))

theorem k50_edges_in_range (u v : Nat) (huv : u < v) (hv : v < 50) :
    edgeCol50 u v < 4 := by
  unfold edgeCol50
  rcases checkAllCovered50_sound u v huv hv with h0 | h1 | h2 | h3
  · simp [h0]
  · by_cases c0 : (rowAt adjC0 u).testBit v = true <;> simp [c0, h1]
  · by_cases c0 : (rowAt adjC0 u).testBit v = true
    · simp [c0]
    · by_cases c1 : (rowAt adjC1 u).testBit v = true <;> simp [c0, c1, h2]
  · by_cases c0 : (rowAt adjC0 u).testBit v = true
    · simp [c0]
    · by_cases c1 : (rowAt adjC1 u).testBit v = true
      · simp [c0, c1]
      · by_cases c2 : (rowAt adjC2 u).testBit v = true <;> simp [c0, c1, c2, h3]

private theorem checkColorNoTri_sound (rows : List Nat)
    (hLo : checkColorNoTri rows 0 25 = true)
    (hHi : checkColorNoTri rows 25 50 = true)
    (u v w : Nat) (huv : u < v) (hvw : v < w) (hw : w < 50)
    (h1 : (rowAt rows u).testBit v = true)
    (h2 : (rowAt rows u).testBit w = true)
    (h3 : (rowAt rows v).testBit w = true) : False := by
  have huv_check : ((rowAt rows u &&& rowAt rows v) >>> (v + 1)) = 0 := by
    by_cases hu25 : u < 25
    · have hu := forallPow2_sound _ 6 0 hLo u (Nat.zero_le _) (by omega)
      have hcond : (0 ≤ u && u < 25) = true := by simp [hu25]
      rw [hcond] at hu; simp only [↓reduceIte] at hu
      have hvv := forallPow2_sound _ 6 0 hu v (Nat.zero_le _) (by omega)
      have hv50 : v < 50 := by omega
      have hcond2 : (u < v && v < 50 && (rowAt rows u).testBit v) = true := by simp [huv, hv50, h1]
      rw [hcond2] at hvv; simp only [↓reduceIte, beq_iff_eq] at hvv; exact hvv
    · have hu := forallPow2_sound _ 6 0 hHi u (Nat.zero_le _) (by omega)
      have hu50 : u < 50 := by omega
      have hcond : (25 ≤ u && u < 50) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      rw [hcond] at hu; simp only [↓reduceIte] at hu
      have hvv := forallPow2_sound _ 6 0 hu v (Nat.zero_le _) (by omega)
      have hv50 : v < 50 := by omega
      have hcond2 : (u < v && v < 50 && (rowAt rows u).testBit v) = true := by simp [huv, hv50, h1]
      rw [hcond2] at hvv; simp only [↓reduceIte, beq_iff_eq] at hvv; exact hvv
  have hbit_zero : (((rowAt rows u &&& rowAt rows v) >>> (v + 1))).testBit (w - (v + 1)) = false := by
    rw [huv_check]; simp
  have hbit_one : (((rowAt rows u &&& rowAt rows v) >>> (v + 1))).testBit (w - (v + 1)) = true := by
    rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.add_sub_cancel' (by omega), h2, h3]; rfl
  rw [hbit_zero] at hbit_one
  contradiction

private theorem edgeCol50_eq_0 {u v : Nat} (h : edgeCol50 u v = 0) :
    (rowAt adjC0 u).testBit v = true := by
  unfold edgeCol50 at h
  by_cases c0 : (rowAt adjC0 u).testBit v = true
  · exact c0
  · exfalso
    by_cases c1 : (rowAt adjC1 u).testBit v = true
    · simp [c0, c1] at h
    · by_cases c2 : (rowAt adjC2 u).testBit v = true
      · simp [c0, c1, c2] at h
      · by_cases c3 : (rowAt adjC3 u).testBit v = true <;> simp [c0, c1, c2, c3] at h

private theorem edgeCol50_eq_1 {u v : Nat} (h : edgeCol50 u v = 1) :
    (rowAt adjC1 u).testBit v = true := by
  unfold edgeCol50 at h
  by_cases c0 : (rowAt adjC0 u).testBit v = true
  · simp [c0] at h
  · by_cases c1 : (rowAt adjC1 u).testBit v = true
    · exact c1
    · exfalso
      by_cases c2 : (rowAt adjC2 u).testBit v = true
      · simp [c0, c1, c2] at h
      · by_cases c3 : (rowAt adjC3 u).testBit v = true <;> simp [c0, c1, c2, c3] at h

private theorem edgeCol50_eq_2 {u v : Nat} (h : edgeCol50 u v = 2) :
    (rowAt adjC2 u).testBit v = true := by
  unfold edgeCol50 at h
  by_cases c0 : (rowAt adjC0 u).testBit v = true
  · simp [c0] at h
  · by_cases c1 : (rowAt adjC1 u).testBit v = true
    · simp [c0, c1] at h
    · by_cases c2 : (rowAt adjC2 u).testBit v = true
      · exact c2
      · exfalso
        by_cases c3 : (rowAt adjC3 u).testBit v = true <;> simp [c0, c1, c2, c3] at h

private theorem edgeCol50_eq_3 {u v : Nat} (h : edgeCol50 u v = 3) :
    (rowAt adjC3 u).testBit v = true := by
  unfold edgeCol50 at h
  by_cases c0 : (rowAt adjC0 u).testBit v = true
  · simp [c0] at h
  · by_cases c1 : (rowAt adjC1 u).testBit v = true
    · simp [c0, c1] at h
    · by_cases c2 : (rowAt adjC2 u).testBit v = true
      · simp [c0, c1, c2] at h
      · by_cases c3 : (rowAt adjC3 u).testBit v = true
        · exact c3
        · simp [c0, c1, c2, c3] at h

theorem ramsey_3_3_3_3_gt_50 (u v w : Nat) (huv : u < v) (hvw : v < w) (hw : w < 50) :
    edgeCol50 u v < 4 ∧
    ¬(edgeCol50 u v = edgeCol50 u w ∧ edgeCol50 u v = edgeCol50 v w) := by
  have hlt := k50_edges_in_range u v huv (by omega)
  refine ⟨hlt, ?_⟩
  rintro ⟨h12, h13⟩
  have _hd := k50_disjoint_ok
  match hc : edgeCol50 u v with
  | 0 =>
    exact checkColorNoTri_sound adjC0 k50_c0_lo k50_c0_hi u v w huv hvw hw
      (edgeCol50_eq_0 hc) (edgeCol50_eq_0 (hc.symm.trans h12).symm) (edgeCol50_eq_0 (hc.symm.trans h13).symm)
  | 1 =>
    exact checkColorNoTri_sound adjC1 k50_c1_lo k50_c1_hi u v w huv hvw hw
      (edgeCol50_eq_1 hc) (edgeCol50_eq_1 (hc.symm.trans h12).symm) (edgeCol50_eq_1 (hc.symm.trans h13).symm)
  | 2 =>
    exact checkColorNoTri_sound adjC2 k50_c2_lo k50_c2_hi u v w huv hvw hw
      (edgeCol50_eq_2 hc) (edgeCol50_eq_2 (hc.symm.trans h12).symm) (edgeCol50_eq_2 (hc.symm.trans h13).symm)
  | 3 =>
    exact checkColorNoTri_sound adjC3 k50_c3_lo k50_c3_hi u v w huv hvw hw
      (edgeCol50_eq_3 hc) (edgeCol50_eq_3 (hc.symm.trans h12).symm) (edgeCol50_eq_3 (hc.symm.trans h13).symm)
  | _ + 4 => omega

end Math.RamseyR3333Cert
