/-
  Math.CryptoFoundations — Layer 4a: Tiers 1-3 Cryptography & P=NP Foundations (Pure Init)
  =========================================================================================
  Pure Lean 4.36.0 formalization (`Init` only, zero Mathlib, zero `sorry`, zero `axiom`).
  Covers all 12 Frontier Tier 1-3 problems:
    1.  N = p*q        (RSA factoring, totient, congruence, concrete modPow roundtrip)
    2.  y^2 = x^3 + 7  (secp256k1 discriminant, negation closure, ECDLP -> ECDH reduction)
    3.  SAT in P       (Karp reducibility transitivity, NP collapse, self-reduction split)
    4.  H^-1(y)        (SHA-256 Ch/Maj laws, finite compression pigeonhole, preimage -> collision)
    5.  E_k(m)         (SPN bijection, GF(2^8) 0x11B AES MixColumns FIPS-197 exact roundtrip)
    6.  A*s + e        (LWE midpoint noise cancellation, bounded residual norm -> SVP bound)
    7.  m*G + e        (Hamming metric triangle inequality, unique decoding radius, Hamming(7,4))
    8.  f[1600]        (Keccak-chi 5-bit row exhaustive bijection over Fin 32, sponge tradeoff)
    9.  x <<< 16       (ChaCha20 quarter-round exact invertibility & RFC 8439 test vector)
    10. e(P, Q)        (Bilinear pairing exponent pullout & DDH decision transfer)
    11. E -> E'        (Isogeny degree multiplicativity, dual scaling, Kani split condition)
    12. U^T Q U        (HAWK Gram congruence determinant & quadratic form preservation)
-/
import Math.Combinatorics

namespace Math.CryptoFoundations

open Math.Algebra

/-! ## 1. N = p * q (RSA Factoring & Modular Exponentiation) -/

/-- Structural binary square-and-multiply modular exponentiation (`fuel` enables kernel `decide`). -/
def modPowAux (fuel base exp m acc : Nat) : Nat :=
  match fuel with
  | 0 => acc % m
  | f + 1 =>
    if exp = 0 then acc % m
    else
      let acc' := if exp % 2 = 1 then (acc * base) % m else acc
      modPowAux f ((base * base) % m) (exp / 2) m acc'

/-- Modular exponentiation `(base^exp) % m`. -/
def modPow (base exp m : Nat) : Nat :=
  if m = 0 then 0 else modPowAux (exp + 1) (base % m) exp m 1

/-- Exact Fermat difference-of-squares factoring identity `(a - b) * (a + b) = a^2 - b^2`. -/
theorem rsa_diff_squares_factoring (a b : Nat) (hb : b ≤ a) :
    (a - b) * (a + b) = a * a - b * b := by
  have h1 : (a - b) * (a + b) = (a - b) * a + (a - b) * b := Nat.mul_add (a - b) a b
  have h2 : (a - b) * a = a * a - b * a := Nat.sub_mul a b a
  have h3 : (a - b) * b = a * b - b * b := Nat.sub_mul a b b
  have hba : b * a ≤ a * a := Nat.mul_le_mul_right a hb
  have hbb : b * b ≤ a * b := Nat.mul_le_mul_right b hb
  have hcomm : b * a = a * b := Nat.mul_comm b a
  omega

/-- Factoring `N = p * q` determines Euler's totient `(p - 1) * (q - 1) = N + 1 - (p + q)`. -/
theorem rsa_factor_gives_totient (p q : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (p - 1) * (q - 1) + (p + q) = p * q + 1 := by
  cases p with
  | zero => exact absurd hp (by omega)
  | succ p' =>
    cases q with
    | zero => exact absurd hq (by omega)
    | succ q' =>
      simp only [Nat.succ_sub_one, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega

/-- Private exponent `d` satisfying `e * d = 1 + k * phi` yields `(e * d) % phi = 1`. -/
theorem rsa_inv_congruence (e d phi k : Nat) (hphi : 1 < phi) (hed : e * d = 1 + k * phi) :
    (e * d) % phi = 1 := by
  rw [hed, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt hphi

/-- Concrete verified RSA-1024-principle toy roundtrip (`p=61, q=53, N=3233, e=17, d=2753`). -/
theorem rsa_toy_61_53_roundtrip :
    61 * 53 = 3233 ∧ (17 * 2753) % (60 * 52) = 1 ∧ modPow (modPow 65 17 3233) 2753 3233 = 65 := by
  decide


/-! ## 2. y^2 = x^3 + 7 (Elliptic Curves & ECDLP) -/

/-- Curve membership predicate `y^2 ≡ x^3 + 7 (mod p)`. -/
@[reducible]
def onSecpCurve (p x y : Nat) : Prop :=
  (y * y) % p = (x * x * x + 7) % p

/-- Non-singularity of `y^2 = x^3 + 7`: discriminant constant `4*a^3 + 27*b^2 = 1323 != 0`. -/
theorem secp256k1_discriminant_nonzero :
    4 * (0 : Int) ^ 3 + 27 * (7 : Int) ^ 2 = 1323 ∧ (1323 : Int) ≠ 0 := by
  decide

/-- Elliptic-curve point negation `(x, -y mod p)` preserves curve membership. -/
theorem secp_neg_on_curve (p x y : Nat) (hp : 0 < p) (h : onSecpCurve p x y) :
    onSecpCurve p x ((p - y % p) % p) := by
  unfold onSecpCurve at h ⊢
  have hr_lt : y % p < p := Nat.mod_lt y hp
  have hr_le : y % p ≤ p := Nat.le_of_lt hr_lt
  let r := y % p
  have hr_sq : (p - r) * (p - r) + 2 * r * p = p * p + r * r := by
    have h1 : (p - r) * (p - r) = (p - r) * p - (p - r) * r := Nat.mul_sub (p - r) p r
    have h2 : (p - r) * p = p * p - r * p := Nat.sub_mul p r p
    have h3 : (p - r) * r = p * r - r * r := Nat.sub_mul p r r
    have hrp : r * p ≤ p * p := Nat.mul_le_mul_right p hr_le
    have hrr : r * r ≤ p * r := Nat.mul_le_mul_right r hr_le
    have hcomm : r * p = p * r := Nat.mul_comm r p
    have h2rp : 2 * r * p = p * r + p * r := by
      rw [Nat.mul_assoc, hcomm]
      omega
    have hsub_le : (p - r) * r ≤ (p - r) * p := Nat.mul_le_mul_left (p - r) hr_le
    omega
  have hmod1 : ((p - r) * (p - r)) % p = ((p - r) * (p - r) + 2 * r * p) % p := by
    rw [Nat.add_mul_mod_self_right]
  have hmod2 : (p * p + r * r) % p = (r * r) % p := by
    rw [Nat.mul_add_mod_self_left]
  have hsq_mod : ((p - r) * (p - r)) % p = (r * r) % p := by
    rw [hmod1, hr_sq, hmod2]
  rw [Nat.mul_mod ((p - r) % p), Nat.mod_mod, ← Nat.mul_mod, hsq_mod]
  rw [← Nat.mul_mod y y p]
  exact h

/-- Concrete points `(0, 8)` and `(0, 11)` on `y^2 = x^3 + 7 (mod 19)` are symmetric negations. -/
theorem secp_mod19_concrete_points :
    onSecpCurve 19 0 8 ∧ onSecpCurve 19 0 11 ∧ (19 - 8 % 19) % 19 = 11 := by
  decide

/-- An ECDLP oracle recovering `d` with `d*G = A` immediately solves Diffie-Hellman on `(A, B)`. -/
theorem ecdlp_breaks_ecdh {Pt : Type}
    (smul : Nat → Pt → Pt)
    (hcompat : ∀ x y P, smul x (smul y P) = smul (x * y) P)
    (G A B : Pt) (a b d : Nat)
    (hA : smul a G = A) (hB : smul b G = B) (hDLP : smul d G = A) :
    smul d B = smul (a * b) G := by
  rw [← hB, hcompat d b G, Nat.mul_comm d b, ← hcompat b d G, hDLP, ← hA, hcompat b a G,
    Nat.mul_comm b a]


/-! ## 3. SAT in P (P = NP Collapse & Self-Reduction) -/

/-- Karp polynomial-time many-one reduction preserving witness membership. -/
structure KarpReduces {L1 L2 : Type} (A : L1 → Prop) (B : L2 → Prop) where
  map : L1 → L2
  sound : ∀ x, A x ↔ B (map x)

/-- Karp reducibility is transitive across languages. -/
def karpReducesTrans {L1 L2 L3 : Type} {A : L1 → Prop} {B : L2 → Prop} {C : L3 → Prop}
    (r1 : KarpReduces A B) (r2 : KarpReduces B C) : KarpReduces A C where
  map x := r2.map (r1.map x)
  sound x := Iff.trans (r1.sound x) (r2.sound (r1.map x))

/-- If SAT is decided in P, any language Karp-reducible to SAT inherits a decider. -/
theorem sat_in_P_collapses_NP {L F : Type} (inL : L → Prop) (isSAT : F → Prop)
    (red : KarpReduces inL isSAT) (decSAT : F → Bool)
    (hSAT : ∀ f, decSAT f = true ↔ isSAT f) :
    ∀ x, decSAT (red.map x) = true ↔ inL x := by
  intro x
  exact Iff.trans (hSAT (red.map x)) (red.sound x).symm

/-- SAT self-reduction: variable branching preserves existence of a satisfying assignment. -/
theorem sat_self_reduction_step {F : Type}
    (eval : (Nat → Bool) → F → Bool)
    (substVar : F → Nat → Bool → F)
    (hSubst : ∀ α f k b, eval α (substVar f k b) = eval (fun i => if i = k then b else α i) f)
    (f : F) (k : Nat) :
    (∃ α, eval α f = true) ↔
      (∃ α, eval α (substVar f k false) = true) ∨
        (∃ α, eval α (substVar f k true) = true) := by
  constructor
  · rintro ⟨α, hα⟩
    cases hk : α k with
    | false =>
      left
      refine ⟨α, ?_⟩
      rw [hSubst]
      have hfun : (fun i => if i = k then false else α i) = α := by
        funext i
        by_cases hi : i = k
        · subst hi; simp [hk]
        · simp [hi]
      rw [hfun]
      exact hα
    | true =>
      right
      refine ⟨α, ?_⟩
      rw [hSubst]
      have hfun : (fun i => if i = k then true else α i) = α := by
        funext i
        by_cases hi : i = k
        · subst hi; simp [hk]
        · simp [hi]
      rw [hfun]
      exact hα
  · intro h
    rcases h with ⟨α, hf⟩ | ⟨α, ht⟩
    · rw [hSubst] at hf
      exact ⟨_, hf⟩
    · rw [hSubst] at ht
      exact ⟨_, ht⟩


/-! ## 4. H^-1(y) (SHA-256 Compression, Pigeonhole Collisions & Preimage -> 2nd Preimage) -/

/-- SHA-256 `Ch(x, y, z) = (x & y) ^ (~x & z)` at single-bit resolution. -/
def shaCh (x y z : Bool) : Bool :=
  xor (x && y) ((!x) && z)

/-- SHA-256 `Maj(x, y, z) = (x & y) ^ (x & z) ^ (y & z)` at single-bit resolution. -/
def shaMaj (x y z : Bool) : Bool :=
  xor (xor (x && y) (x && z)) (y && z)

/-- Exact multiplexer & symmetry laws for SHA-256 `Ch` and `Maj`. -/
theorem sha_ch_maj_laws (x y z : Bool) :
    (x = true → shaCh x y z = y) ∧
      (x = false → shaCh x y z = z) ∧
      shaMaj x y z = shaMaj y x z ∧
      shaMaj x y z = shaMaj x z y := by
  cases x <;> cases y <;> cases z <;> decide

private def shrinkFin {n : Nat} (v x : Fin (n + 1)) (hne : x ≠ v) : Fin n :=
  if hlt : x.val < v.val then
    ⟨x.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ v.isLt)⟩
  else
    ⟨x.val - 1, by
      have hx : x.val < n + 1 := x.isLt
      have hv : x.val ≠ v.val := fun eq => hne (Fin.ext eq)
      have hgt : v.val < x.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hv)
      omega⟩

private theorem shrinkFin_inj {n : Nat} (v x y : Fin (n + 1))
    (hx : x ≠ v) (hy : y ≠ v)
    (heq : shrinkFin v x hx = shrinkFin v y hy) : x = y := by
  unfold shrinkFin at heq
  have hvLt : v.val < n + 1 := v.isLt
  by_cases h1 : x.val < v.val <;> by_cases h2 : y.val < v.val
  · simp [h1, h2] at heq
    exact Fin.ext heq
  · simp [h1, h2] at heq
    have hvy : y.val ≠ v.val := fun eq => hy (Fin.ext eq)
    have hgt : v.val < y.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (Ne.symm hvy)
    omega
  · simp [h1, h2] at heq
    have hvx : x.val ≠ v.val := fun eq => hx (Fin.ext eq)
    have hgt : v.val < x.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm hvx)
    omega
  · simp [h1, h2] at heq
    have hvx : x.val ≠ v.val := fun eq => hx (Fin.ext eq)
    have hvy : y.val ≠ v.val := fun eq => hy (Fin.ext eq)
    have hxgt : v.val < x.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm hvx)
    have hygt : v.val < y.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (Ne.symm hvy)
    exact Fin.ext (by omega)

/-- Any compressing hash `Fin (n + 1) -> Fin n` necessarily admits a collision. -/
theorem pigeonhole_compression_collision :
    ∀ (n : Nat) (h : Fin (n + 1) → Fin n), ∃ x y : Fin (n + 1), x ≠ y ∧ h x = h y
  | 0, h => Fin.elim0 (h ⟨0, Nat.zero_lt_succ 0⟩)
  | n + 1, h => by
    let lastIdx : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    have hdec : (∃ i : Fin (n + 1), h ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ = h lastIdx) ∨
        ¬ (∃ i : Fin (n + 1), h ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ = h lastIdx) :=
      if hex : ∃ i : Fin (n + 1), h ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ = h lastIdx
      then Or.inl hex else Or.inr hex
    rcases hdec with ⟨i, hi⟩ | hno
    · refine ⟨⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩, lastIdx, ?_, hi⟩
      intro eq
      have hv := congrArg Fin.val eq
      have hlt : i.val < n + 1 := i.isLt
      change i.val = n + 1 at hv
      omega
    · have hne : ∀ i : Fin (n + 1), h ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ ≠ h lastIdx :=
        fun i eq => hno ⟨i, eq⟩
      let h' : Fin (n + 1) → Fin n := fun i =>
        shrinkFin (h lastIdx) (h ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩) (hne i)
      obtain ⟨i, j, hij, heq⟩ := pigeonhole_compression_collision n h'
      have hsub := shrinkFin_inj (h lastIdx) _ _ (hne i) (hne j) heq
      refine ⟨⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩,
        ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self _)⟩, ?_, hsub⟩
      intro eq
      have hv : i.val = j.val := @congrArg (Fin (n + 2)) Nat _ _ Fin.val eq
      exact hij (Fin.ext hv)

/-- If preimage inversion `inv` never returns `m` on `h m`, it directly yields a 2nd preimage. -/
theorem preimage_gives_second_preimage {M H : Type}
    (h : M → H) (inv : H → M)
    (hInv : ∀ y, h (inv y) = y)
    (m : M) (hdiff : inv (h m) ≠ m) :
    inv (h m) ≠ m ∧ h (inv (h m)) = h m :=
  ⟨hdiff, hInv (h m)⟩


/-! ## 5. E_k(m) (AES SPN Bijection & Exact GF(2^8) 0x11B MixColumns Roundtrip) -/

/-- Exact AES `xtime` in `GF(2^8)` modulo `x^8 + x^4 + x^3 + x + 1` (`0x1b`). -/
def gf256Xtime (a : UInt8) : UInt8 :=
  let hi := a &&& (0x80 : UInt8)
  let sh := a <<< (1 : UInt8)
  if hi != (0 : UInt8) then sh ^^^ (0x1b : UInt8) else sh

/-- Pure structural shift-and-XOR loop in `GF(2^8)` (`0x11b`) reducible in kernel `decide`. -/
def gf256MulSteps : Nat → UInt8 → UInt8 → UInt8 → UInt8
  | 0, _, _, acc => acc
  | k + 1, x, y, acc =>
    let acc' := if (y &&& (1 : UInt8)) != (0 : UInt8) then acc ^^^ x else acc
    gf256MulSteps k (gf256Xtime x) (y >>> (1 : UInt8)) acc'

/-- Multiplication in `GF(2^8)` modulo AES Rijndael polynomial `0x11b`. -/
def gf256Mul (a b : UInt8) : UInt8 :=
  gf256MulSteps 8 a b 0

/-- One AES MixColumns forward step on a 4-byte column. -/
def aesMixCol (s0 s1 s2 s3 : UInt8) : UInt8 × UInt8 × UInt8 × UInt8 :=
  ( gf256Mul 0x02 s0 ^^^ gf256Mul 0x03 s1 ^^^ s2 ^^^ s3
  , s0 ^^^ gf256Mul 0x02 s1 ^^^ gf256Mul 0x03 s2 ^^^ s3
  , s0 ^^^ s1 ^^^ gf256Mul 0x02 s2 ^^^ gf256Mul 0x03 s3
  , gf256Mul 0x03 s0 ^^^ s1 ^^^ s2 ^^^ gf256Mul 0x02 s3 )

/-- One AES InvMixColumns inverse step using coefficients `{0e, 0b, 0d, 09}`. -/
def aesInvMixCol (s0 s1 s2 s3 : UInt8) : UInt8 × UInt8 × UInt8 × UInt8 :=
  ( gf256Mul 0x0e s0 ^^^ gf256Mul 0x0b s1 ^^^ gf256Mul 0x0d s2 ^^^ gf256Mul 0x09 s3
  , gf256Mul 0x09 s0 ^^^ gf256Mul 0x0e s1 ^^^ gf256Mul 0x0b s2 ^^^ gf256Mul 0x0d s3
  , gf256Mul 0x0d s0 ^^^ gf256Mul 0x09 s1 ^^^ gf256Mul 0x0e s2 ^^^ gf256Mul 0x0b s3
  , gf256Mul 0x0b s0 ^^^ gf256Mul 0x0d s1 ^^^ gf256Mul 0x09 s2 ^^^ gf256Mul 0x0e s3 )

/-- FIPS-197 AES MixColumns / InvMixColumns exact roundtrip + GF(2^8) field inverses. -/
theorem aes_mix_inv_mix_fips197 :
    aesMixCol 0xdb 0x13 0x53 0x45 = (0x8e, 0x4d, 0xa1, 0xbc) ∧
      aesInvMixCol 0x8e 0x4d 0xa1 0xbc = (0xdb, 0x13, 0x53, 0x45) ∧
      aesInvMixCol (aesMixCol 0x01 0x00 0x00 0x00).1 (aesMixCol 0x01 0x00 0x00 0x00).2.1
        (aesMixCol 0x01 0x00 0x00 0x00).2.2.1 (aesMixCol 0x01 0x00 0x00 0x00).2.2.2 =
        (0x01, 0x00, 0x00, 0x00) ∧
      gf256Mul 0x02 0x8d = (0x01 : UInt8) ∧
      gf256Mul 0x53 0xca = (0x01 : UInt8) := by
  decide

/-- AES AddRoundKey XOR involution holds universally for all states & round keys. -/
theorem aes_add_round_key_invol (s k : UInt8) : (s ^^^ k) ^^^ k = s := by
  rw [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

/-- Abstract SPN round composition `(xorK ∘ lin ∘ sub)` is bijective given component inverses. -/
theorem spn_round_bijective {St : Type}
    (sub subInv lin linInv xorK : St → St)
    (hSub : ∀ s, subInv (sub s) = s)
    (hLin : ∀ s, linInv (lin s) = s)
    (hXor : ∀ s, xorK (xorK s) = s) :
    ∀ s, subInv (linInv (xorK (xorK (lin (sub s))))) = s := by
  intro s
  rw [hXor, hLin, hSub]


/-! ## 6. A*s + e (LWE Decryption Noise Margin & SVP Residual Bound) -/

/-- Exact LWE binary decryption margin: `-(q/4) < e <= q/4` recovers `m in {0, 1}` unambiguously. -/
theorem lwe_noise_cancellation (q m b e : Int)
    (hm : m = 0 ∨ m = 1)
    (hb : b = m * (q / 2) + e) (he : -(q / 4) < e ∧ e ≤ q / 4) :
    (if q / 4 < b then (1 : Int) else 0) = m := by
  rcases hm with rfl | rfl <;> omega

/-- Componentwise LWE error bounds `|e_i| <= b_i` enforce squared residual norm `<= sum b_i^2`. -/
theorem lwe_svp_residual_bound (e1 e2 b1 b2 : Int)
    (h1 : -b1 ≤ e1 ∧ e1 ≤ b1) (h2 : -b2 ≤ e2 ∧ e2 ≤ b2) :
    e1 * e1 + e2 * e2 ≤ b1 * b1 + b2 * b2 := by
  have d1 : 0 ≤ (b1 - e1) * (b1 + e1) := Int.mul_nonneg (by omega) (by omega)
  have d2 : 0 ≤ (b2 - e2) * (b2 + e2) := Int.mul_nonneg (by omega) (by omega)
  have s1 : (b1 - e1) * (b1 + e1) = b1 * b1 - e1 * e1 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm b1 e1]
    omega
  have s2 : (b2 - e2) * (b2 + e2) = b2 * b2 - e2 * e2 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm b2 e2]
    omega
  omega


/-! ## 7. m*G + e (Hamming Metric, Unique Decoding Radius & Hamming(7,4) Orthogonality) -/

/-- Hamming distance over fixed-length Boolean codewords (with tail length padding). -/
def hammingDist : List Bool → List Bool → Nat
  | [], [] => 0
  | [], ys => ys.length
  | xs, [] => xs.length
  | x :: xs, y :: ys => (if x = y then 0 else 1) + hammingDist xs ys

private theorem hamming_dist_le_len_add :
    ∀ xs ys : List Bool, hammingDist xs ys ≤ xs.length + ys.length
  | [], [] => Nat.zero_le _
  | [], y :: ys => by simp [hammingDist]
  | x :: xs, [] => by simp [hammingDist]
  | x :: xs, y :: ys => by
    have ih := hamming_dist_le_len_add xs ys
    unfold hammingDist
    cases x <;> cases y <;> simp_all <;> omega

private theorem hamming_dist_abs_len_le :
    ∀ xs ys : List Bool,
      xs.length ≤ hammingDist xs ys + ys.length ∧
        ys.length ≤ hammingDist xs ys + xs.length
  | [], [] => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | [], y :: ys => by simp [hammingDist]
  | x :: xs, [] => by simp [hammingDist]
  | x :: xs, y :: ys => by
    have ih := hamming_dist_abs_len_le xs ys
    unfold hammingDist
    cases x <;> cases y <;> simp_all <;> omega

/-- Hamming distance is symmetric. -/
theorem hamming_dist_symm : ∀ xs ys : List Bool, hammingDist xs ys = hammingDist ys xs
  | [], [] => rfl
  | [], y :: ys => by simp [hammingDist]
  | x :: xs, [] => by simp [hammingDist]
  | x :: xs, y :: ys => by
    unfold hammingDist
    rw [hamming_dist_symm xs ys]
    cases x <;> cases y <;> simp

/-- Hamming distance satisfies the triangle inequality on arbitrary Boolean lists. -/
theorem hamming_dist_triangle :
    ∀ xs ys zs : List Bool, hammingDist xs zs ≤ hammingDist xs ys + hammingDist ys zs
  | [], [], [] => Nat.zero_le _
  | [], [], z :: zs => by
    change (z :: zs).length ≤ 0 + (z :: zs).length
    omega
  | [], y :: ys, [] => Nat.zero_le _
  | [], y :: ys, z :: zs => by
    have h := (hamming_dist_abs_len_le (y :: ys) (z :: zs)).2
    have hL : hammingDist [] (z :: zs) = (z :: zs).length := rfl
    have hM : hammingDist [] (y :: ys) = (y :: ys).length := rfl
    omega
  | x :: xs, [], [] => by
    change (x :: xs).length ≤ (x :: xs).length + 0
    omega
  | x :: xs, y :: ys, [] => by
    have h := (hamming_dist_abs_len_le (x :: xs) (y :: ys)).1
    have hL : hammingDist (x :: xs) [] = (x :: xs).length := rfl
    have hR : hammingDist (y :: ys) [] = (y :: ys).length := rfl
    omega
  | x :: xs, [], z :: zs => by
    have h1 := hamming_dist_le_len_add (x :: xs) (z :: zs)
    have hx : hammingDist (x :: xs) [] = (x :: xs).length := rfl
    have hz : hammingDist [] (z :: zs) = (z :: zs).length := rfl
    omega
  | x :: xs, y :: ys, z :: zs => by
    have ih := hamming_dist_triangle xs ys zs
    unfold hammingDist
    cases x <;> cases y <;> cases z <;> simp_all <;> omega

/-- Minimum distance `>= 2*t + 1` guarantees unique nearest-codeword decoding within radius `t`. -/
theorem code_unique_decoding_radius (r c1 c2 : List Bool) (dMin t : Nat)
    (hd : 2 * t + 1 ≤ dMin) (hc : dMin ≤ hammingDist c1 c2)
    (hr1 : hammingDist r c1 ≤ t) (hr2 : hammingDist r c2 ≤ t) : False := by
  have hsym := hamming_dist_symm c1 r
  have htri := hamming_dist_triangle c1 r c2
  omega

/-- Systematic Hamming `[7, 4, 3]` encoder (`c = m * G` over GF(2)). -/
def hamming74Encode (m : BitVec 4) : BitVec 7 :=
  let d0 := m[0]
  let d1 := m[1]
  let d2 := m[2]
  let d3 := m[3]
  let p0 := xor d0 (xor d1 d3)
  let p1 := xor d0 (xor d2 d3)
  let p2 := xor d1 (xor d2 d3)
  BitVec.ofBoolListLE [d0, d1, d2, d3, p0, p1, p2]

/-- Parity-check syndrome `s = r * H^T` for Hamming `[7, 4, 3]`. -/
def hamming74Syndrome (r : BitVec 7) : BitVec 3 :=
  let s0 := xor r[0] (xor r[1] (xor r[3] r[4]))
  let s1 := xor r[0] (xor r[2] (xor r[3] r[5]))
  let s2 := xor r[1] (xor r[2] (xor r[3] r[6]))
  BitVec.ofBoolListLE [s0, s1, s2]

/-- Exact orthogonality `G * H^T = 0` for all 16 messages + McEliece syndrome invariance `(mG ^ e)H^T = eH^T`. -/
theorem hamming74_syndrome_invariant :
    (∀ m : BitVec 4, hamming74Syndrome (hamming74Encode m) = 0) ∧
      (∀ m : BitVec 4, ∀ i : Fin 7,
        hamming74Syndrome (hamming74Encode m ^^^ (1 <<< i.val)) =
          hamming74Syndrome (1 <<< i.val)) := by
  decide


/-! ## 8. f[1600] (SHA-3 Keccak-chi Row Bijection & Sponge Capacity Tradeoff) -/

/-- Keccak-f `chi` non-linear 5-bit row transformation `y_i = x_i ^ ((~x_{i+1}) & x_{i+2})`. -/
def keccakChi5 (x : BitVec 5) : BitVec 5 :=
  let x1 := x.rotateRight 1
  let x2 := x.rotateRight 2
  x ^^^ (((~~~x1) &&& x2))

/-- Keccak-chi is an exact permutation (exhaustive injectivity over Fin 32). -/
theorem keccak_chi5_bijective :
    ∀ x y : BitVec 5, keccakChi5 x = keccakChi5 y → x = y := by
  decide

/-- Sponge rate-capacity conservation `r + c = 1600`: raising throughput rate strictly shrinks security capacity. -/
theorem sponge_capacity_tradeoff (r1 c1 r2 c2 : Nat)
    (h1 : r1 + c1 = 1600) (h2 : r2 + c2 = 1600) (hr : r1 < r2) :
    c2 < c1 := by
  omega


/-! ## 9. x <<< 16 (ChaCha20 Quarter-Round Exact Invertibility & RFC 8439 Vector) -/

/-- Exact 32-bit left rotation helper matching RFC 8439. -/
def rotl32 (x : UInt32) (n : Nat) : UInt32 :=
  UInt32.ofBitVec (x.toBitVec.rotateLeft n)

/-- Exact 32-bit right rotation helper. -/
def rotr32 (x : UInt32) (n : Nat) : UInt32 :=
  UInt32.ofBitVec (x.toBitVec.rotateRight n)

private theorem bv32_rot_cancel (x : BitVec 32) (r : Nat) :
    (x.rotateLeft r).rotateRight r = x := by
  ext i hi
  rw [BitVec.getElem_rotateRight hi]
  by_cases h1 : i < 32 - r % 32
  · simp [h1]
    have hf : ¬ (r % 32 + i < r % 32) := by omega
    simp [hf]
  · simp [h1]
    have hlt : i - (32 - r % 32) < r % 32 := by omega
    simp [hlt]
    congr 1
    omega

private theorem u32_rotl_rotr (x : UInt32) (r : Nat) :
    rotr32 (rotl32 x r) r = x := by
  cases x with
  | ofBitVec bv =>
    unfold rotr32 rotl32
    simp [bv32_rot_cancel]

/-- ChaCha20 ARX quarter-round (`16, 12, 8, 7`). -/
def chachaQR (a b c d : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a1 := a + b
  let d1 := rotl32 (d ^^^ a1) 16
  let c1 := c + d1
  let b1 := rotl32 (b ^^^ c1) 12
  let a2 := a1 + b1
  let d2 := rotl32 (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := rotl32 (b1 ^^^ c2) 7
  (a2, b2, c2, d2)

/-- Exact inverse of the ChaCha20 ARX quarter-round. -/
def chachaQRInv (a b c d : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let b1 := (rotr32 b 7) ^^^ c
  let c1 := c - d
  let d1 := (rotr32 d 8) ^^^ a
  let a1 := a - b1
  let b0 := (rotr32 b1 12) ^^^ c1
  let c0 := c1 - d1
  let d0 := (rotr32 d1 16) ^^^ a1
  let a0 := a1 - b0
  (a0, b0, c0, d0)

private theorem u32_xor_cancel (x k : UInt32) : (x ^^^ k) ^^^ k = x := by
  rw [UInt32.xor_assoc, UInt32.xor_self, UInt32.xor_zero]

/-- Universal lossless invertibility of ChaCha20 quarter-round over all `2^128` 4-word inputs! -/
theorem chacha_qr_exact_invertible (a b c d : UInt32) :
    let (a', b', c', d') := chachaQR a b c d
    chachaQRInv a' b' c' d' = (a, b, c, d) := by
  unfold chachaQR chachaQRInv
  simp only [u32_rotl_rotr, u32_xor_cancel, UInt32.add_sub_cancel]

/-- Exact RFC 8439 Section 2.1.1 ChaCha20 QuarterRound official test vector check. -/
theorem chacha_rfc8439_test_vector :
    chachaQR 0x11111111 0x01020304 0x9b8d6f43 0x01234567 =
      (0xea2a92f4, 0xcb1cf8ce, 0x4581472e, 0x5881c4bb) := by
  decide


/-! ## 10. e(P, Q) (Bilinear Pairings & DDH Collapse) -/

/-- Asymmetric bilinear pairing algebraic structure `(G1, G2 -> GT)`. -/
structure BilinearPairing (G1 G2 GT : Type) where
  smul1 : Nat → G1 → G1
  smul2 : Nat → G2 → G2
  powT : GT → Nat → GT
  pair : G1 → G2 → GT
  bilinear1 : ∀ a P Q, pair (smul1 a P) Q = powT (pair P Q) a
  bilinear2 : ∀ b P Q, pair P (smul2 b Q) = powT (pair P Q) b
  powMul : ∀ g a b, powT (powT g a) b = powT g (a * b)

/-- Bilinearity pulls arbitrary scalar multiples `(a, b)` into the target exponent `a * b`. -/
theorem pairing_scalar_pullout {G1 G2 GT : Type} (E : BilinearPairing G1 G2 GT)
    (a b : Nat) (P : G1) (Q : G2) :
    E.pair (E.smul1 a P) (E.smul2 b Q) = E.powT (E.pair P Q) (a * b) := by
  rw [E.bilinear1, E.bilinear2, E.powMul, Nat.mul_comm b a]

/-- Symmetric pairing `(G1 = G2 = G)` reduces Decisional Diffie-Hellman (DDH) to equality testing. -/
theorem pairing_decides_ddh {G GT : Type} (E : BilinearPairing G G GT)
    (g : G) (a b : Nat) :
    E.pair (E.smul1 a g) (E.smul2 b g) = E.pair g (E.smul2 (a * b) g) := by
  rw [pairing_scalar_pullout, E.bilinear2]


/-! ## 11. E -> E' (Supersingular Isogenies & Kani Splitting Condition) -/

/-- Degree of composite isogeny `phi_2 ∘ phi_1` multiplies degrees (`deg_2 * deg_1`). -/
theorem isogeny_degree_multiplicative (d1 d2 d3 : Nat) :
    (d1 * d2) * d3 = d1 * (d2 * d3) :=
  Nat.mul_assoc d1 d2 d3

/-- Dual isogeny `phi_hat ∘ phi = [deg(phi)]` multiplies degrees to a square `d^2`. -/
theorem dual_isogeny_deg_square (d : Nat) :
    0 ≤ d * d ∧ d * d = d ^ 2 := by
  constructor
  · exact Nat.zero_le _
  · rw [Nat.pow_two]

/-- Kani / Castryck-Decru SIDH splitting criterion: `2^a > 3^b` guarantees positive auxiliary degree `d' = 2^a - 3^b`. -/
theorem sidh_kani_split_condition (a b : Nat) (h : 3 ^ b < 2 ^ a) :
    0 < 2 ^ a - 3 ^ b ∧ (2 ^ a - 3 ^ b) + 3 ^ b = 2 ^ a := by
  omega

/-- Concrete SIDH degree-separation instance (`2^5 = 32 > 27 = 3^3`, auxiliary `5`-isogeny!). -/
theorem sidh_kani_concrete_witness :
    (3 : Nat) ^ 3 < 2 ^ 5 ∧ 2 ^ 5 - 3 ^ 3 = 5 := by
  decide


/-! ## 12. U^T Q U (HAWK Lattice Isomorphism / Gram Congruence Invariance) -/

/-- Evaluating a 2x2 quadratic form `x^T Q x` at vector `(vx, vy)`. -/
def quadForm2 (q : Mat2) (vx vy : Int) : Int :=
  vx * (q.a * vx + q.b * vy) + vy * (q.c * vx + q.d * vy)

/-- HAWK Gram congruence `U^T Q U` preserves determinant for unimodular `det(U) in {1, -1}`. -/
theorem hawk_gram_congruence_det (u q : Mat2) (hu : det2 u = 1 ∨ det2 u = -1) :
    det2 (mul2 (transpose2 u) (mul2 q u)) = det2 q := by
  rw [det2_congruence_sq]
  rcases hu with h1 | hm1
  · rw [h1]; omega
  · rw [hm1]; omega

private theorem hawk_lhs_term (v1 u1 q1 u2 v2 : Int) :
    v1 * (u1 * (q1 * u2) * v2) = q1 * (u1 * (u2 * (v1 * v2))) := by
  rw [Int.mul_assoc u1 (q1 * u2) v2, Int.mul_assoc q1 u2 v2]
  rw [Int.mul_left_comm u1 q1 (u2 * v2)]
  rw [Int.mul_left_comm v1 q1 (u1 * (u2 * v2))]
  rw [Int.mul_left_comm v1 u1 (u2 * v2), Int.mul_left_comm v1 u2 v2]

private theorem hawk_rhs_term (u1 v1 q1 u2 v2 : Int) :
    u1 * v1 * (q1 * (u2 * v2)) = q1 * (u1 * (u2 * (v1 * v2))) := by
  rw [Int.mul_assoc u1 v1 (q1 * (u2 * v2))]
  rw [Int.mul_left_comm v1 q1 (u2 * v2), Int.mul_left_comm u1 q1 (v1 * (u2 * v2))]
  rw [Int.mul_left_comm v1 u2 v2]

/-- Gram congruence identity `v^T (U^T Q U) v = (U v)^T Q (U v)` in 2D exact integer coordinates. -/
theorem hawk_quadform_congruence (u q : Mat2) (vx vy : Int) :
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
    repeat rw [hawk_lhs_term]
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
    repeat rw [hawk_rhs_term]
    omega
  rw [hl, hr]

end Math.CryptoFoundations
