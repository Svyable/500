/-
SPDX-License-Identifier: Apache-2.0

Independent Lean formulation by Sven Hardy Benson, AI-assisted.
Finite covering data from Victor Logvinovich,
Dr-Logvinovich/solved-number-theory-problems@fa0c3bd05ecaa8fa5ac547928c03e1e67c5d89d1,
04_duodecimal_all_powers_digit_sum_4/proof_certificate_duodecimal_all_powers_s4.json
(MIT; copyright 2026 Victor Logvinovich).
No donor verification code is reused. The finite obstruction concerns a
normalized sum with constant term 1, not the full all-exponent digit-sum claim.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

@[expose] public section

namespace DigitSumTorus

/-- A bounded binary modular exponentiation. The fuel need only exceed the bit
length of the exponent. All intermediate products are reduced modulo p. -/
def fastPow (p x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | fuel + 1, n =>
    let z := fastPow p x fuel (n / 2)
    if n % 2 = 0 then (z * z) % p else (z * z * x) % p

/-- The executable result is a canonical residue for positive moduli. -/
theorem fastPow_lt {p x fuel n : ℕ} (hp : 0 < p) :
    fastPow p x fuel n < p := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hp
  | succ fuel =>
    unfold fastPow
    split <;> exact Nat.mod_lt _ hp

/-- Binary modular exponentiation agrees with the mathematical power whenever
the fuel is sufficient. No primality is assumed for this arithmetic identity. -/
theorem fastPow_cast (p x fuel n : ℕ) (hn : n < 2 ^ fuel) :
    (fastPow p x fuel n : ZMod p) = (x : ZMod p) ^ n := by
  induction fuel generalizing n with
  | zero =>
    have h : n = 0 := by simp only [pow_zero] at hn; omega
    subst n
    simp [fastPow, ZMod.natCast_mod]
  | succ fuel ih =>
    have hd : n / 2 < 2 ^ fuel := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
      simpa only [pow_succ] using hn
    have hhalf := ih (n / 2) hd
    by_cases h : n % 2 = 0
    · simp only [fastPow, ite_eq_left h, ZMod.natCast_mod, Nat.cast_mul, hhalf, ← pow_add]
      congr 1
      omega
    · simp only [fastPow, ite_eq_right h, ZMod.natCast_mod, Nat.cast_mul, hhalf, ← pow_add]
      rw [← pow_succ]
      congr 1
      omega

/-- If the base has period M, reducing exponents modulo M preserves powers. -/
theorem periodic_pow {R : Type*} [Monoid R] (x : R) (M a : ℕ)
    (h : x ^ M = 1) : x ^ a = x ^ (a % M) := by
  calc
    x ^ a = x ^ (a % M + M * (a / M)) :=
      congrArg (fun t : ℕ => x ^ t) (Nat.mod_add_div a M).symm
    _ = x ^ (a % M) := by rw [pow_add, pow_mul, h, one_pow, mul_one]

/-- Witness prime and the Euler exponent to use at that prime. -/
abbrev Spec := ℕ × ℕ

/-- The metadata necessary for the finite Euler obstruction. The primality,
exponent identity, period, and computational fuel are all hypotheses checked
in each concrete instance. -/
def Valid (B M k : ℕ) (w : Spec) : Prop :=
  w.1.Prime ∧ k * w.2 = w.1 - 1 ∧ 0 < w.2 ∧ w.2 < 2 ^ 16 ∧
    B ^ M % w.1 = 1

/-- Residue of the normalized four-term sum. -/
def residue (B p a b c : ℕ) : ℕ :=
  (1 + B ^ a + B ^ b + B ^ c) % p

/-- Zero is a kth power residue too. No Euler test is imposed at zero. -/
def passes (B : ℕ) (w : Spec) (a b c : ℕ) : Bool :=
  let r := residue B w.1 a b c
  decide (r = 0 ∨ fastPow w.1 r 16 w.2 = 1)

/-- A triple survives iff it passes every listed prime. -/
def survives (B : ℕ) (ws : List Spec) (a b c : ℕ) : Bool :=
  ws.all fun w => passes B w a b c

/-- A verified period preserves the residue of every unbounded exponent triple.
This gives a reusable projection rule for progressively lifting a torus. -/
theorem residue_periodic {B p T a b c : ℕ} (hp : 1 < p) (hper : B ^ T % p = 1) :
    residue B p a b c = residue B p (a % T) (b % T) (c % T) := by
  have hperiod : (B : ZMod p) ^ T = 1 := by
    have hm : ((B ^ T : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      apply (ZMod.natCast_eq_natCast_iff' (B ^ T) 1 p).2
      rw [hper, Nat.mod_eq_of_lt hp]
    simpa only [Nat.cast_pow, Nat.cast_one] using hm
  unfold residue
  apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  rw [periodic_pow (B : ZMod p) T a hperiod,
    periodic_pow (B : ZMod p) T b hperiod, periodic_pow (B : ZMod p) T c hperiod]

/-- Projection preserves each individual Euler test, including zero. -/
theorem passes_periodic {B T a b c : ℕ} {w : Spec} (hp : 1 < w.1)
    (hper : B ^ T % w.1 = 1) :
    passes B w a b c = passes B w (a % T) (b % T) (c % T) := by
  unfold passes
  rw [residue_periodic hp hper]

/-- A lifted survivor's projection to any earlier common period survives every
earlier test. Sampling extra cells at a finer period cannot restore a discarded
projection. No independence of modular tests is assumed. -/
theorem survives_project {B T a b c : ℕ} {ws : List Spec}
    (hv : ∀ w ∈ ws, 1 < w.1 ∧ B ^ T % w.1 = 1)
    (h : survives B ws a b c = true) :
    survives B ws (a % T) (b % T) (c % T) = true := by
  unfold survives at h ⊢
  apply List.all_eq_true.mpr
  intro w hw
  have hold := List.all_eq_true.mp h w hw
  rw [← passes_periodic (a := a) (b := b) (c := c) (hv w hw).1 (hv w hw).2]
  exact hold

/-- One modulus cannot reject the reduced exponents of a genuine kth power. -/
theorem passes_of_power {B M k a b c n : ℕ} {w : Spec} (hk : 0 < k)
    (hv : Valid B M k w) (heq : n ^ k = 1 + B ^ a + B ^ b + B ^ c) :
    passes B w (a % M) (b % M) (c % M) = true := by
  rcases w with ⟨p, e⟩
  rcases hv with ⟨hp, hke, _, hfuel, hper⟩
  let : Fact p.Prime := ⟨hp⟩
  have hperiod : (B : ZMod p) ^ M = 1 := by
    have hm : ((B ^ M : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      apply (ZMod.natCast_eq_natCast_iff' (B ^ M) 1 p).2
      rw [hper, Nat.mod_eq_of_lt hp.one_lt]
    simpa only [Nat.cast_pow, Nat.cast_one] using hm
  let r := residue B p (a % M) (b % M) (c % M)
  have hcast : (r : ZMod p) = (n : ZMod p) ^ k := by
    have hn := congrArg (fun t : ℕ => (t : ZMod p)) heq
    simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hn
    dsimp only [r, residue]
    rw [ZMod.natCast_mod]
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    rw [← periodic_pow (B : ZMod p) M a hperiod,
      ← periodic_pow (B : ZMod p) M b hperiod,
      ← periodic_pow (B : ZMod p) M c hperiod]
    exact hn.symm
  change decide (r = 0 ∨ fastPow p r 16 e = 1) = true
  apply decide_eq_true
  by_cases hzero : r = 0
  · exact Or.inl hzero
  · have hrlt : r < p := Nat.mod_lt _ hp.pos
    have hrnz : (r : ZMod p) ≠ 0 := by
      intro hz
      have hm := (ZMod.natCast_eq_natCast_iff' r 0 p).mp (by simpa using hz)
      exact hzero (by simpa [Nat.mod_eq_of_lt hrlt] using hm)
    have hnnz : (n : ZMod p) ≠ 0 := by
      intro hz
      apply hrnz
      rw [hcast, hz, zero_pow hk.ne']
    have hE : (r : ZMod p) ^ e = 1 := by
      rw [hcast, ← pow_mul, hke]
      exact ZMod.pow_card_sub_one_eq_one hnnz
    have hfast : (fastPow p r 16 e : ZMod p) = 1 :=
      (fastPow_cast p r 16 e hfuel).trans hE
    have hm := (ZMod.natCast_eq_natCast_iff' (fastPow p r 16 e) 1 p).mp
      (by simpa using hfast)
    exact Or.inr (by
      have hlt : fastPow p r 16 e < p := fastPow_lt hp.pos
      simpa [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp.one_lt] using hm)

/-- Exhausting the entire exponent torus gives a nonexistence result over
unbounded natural exponents, not merely over the searched range. -/
theorem excludes_normalized {B M k : ℕ} {ws : List Spec}
    (hM : 0 < M) (hk : 0 < k) (hv : ∀ w ∈ ws, Valid B M k w)
    (hc : ∀ a b c : Fin M, survives B ws a.val b.val c.val = false)
    (n a b c : ℕ) : n ^ k ≠ 1 + B ^ a + B ^ b + B ^ c := by
  intro heq
  have htrue : survives B ws (a % M) (b % M) (c % M) = true := by
    unfold survives
    apply List.all_eq_true.mpr
    intro w hw
    exact passes_of_power hk (hv w hw) heq
  have hfalse := hc ⟨a % M, Nat.mod_lt _ hM⟩
    ⟨b % M, Nat.mod_lt _ hM⟩ ⟨c % M, Nat.mod_lt _ hM⟩
  rw [htrue] at hfalse
  contradiction

/-! ## Victor Logvinovich's base-12 finite covering data -/

def cubes : List Spec := [(19, 6), (37, 12), (157, 52), (1801, 600), (80749, 26916)]

def fourths : List Spec := [(5, 1), (13, 3), (29, 7), (89, 22), (233, 58)]

theorem cubes_valid : ∀ w ∈ cubes, Valid 12 18 3 w := by
  intro w hw
  simp only [cubes, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
    decide +kernel

theorem fourths_valid : ∀ w ∈ fourths, Valid 12 8 4 w := by
  intro w hw
  simp only [fourths, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cubes_empty : ∀ a b c : Fin 18, survives 12 cubes a.val b.val c.val = false := by
  intro a
  fin_cases a <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem fourths_empty : ∀ a b c : Fin 8, survives 12 fourths a.val b.val c.val = false := by
  intro a
  fin_cases a <;> decide +kernel

theorem cube_normalized (n a b c : ℕ) :
    n ^ 3 ≠ 1 + 12 ^ a + 12 ^ b + 12 ^ c :=
  excludes_normalized (by decide) (by decide) cubes_valid cubes_empty n a b c

theorem fourth_normalized (n a b c : ℕ) :
    n ^ 4 ≠ 1 + 12 ^ a + 12 ^ b + 12 ^ c :=
  excludes_normalized (by decide) (by decide) fourths_valid fourths_empty n a b c

/-- The q=47 registry row uses just one prime. -/
def single47 : List Spec := [(659, 14)]

def single353 : List Spec := [(4943, 14)]

def single3061 : List Spec := [(477517, 156)]

theorem single47_valid : ∀ w ∈ single47, Valid 12 7 47 w := by
  intro w hw
  simp only [single47, List.mem_cons, List.not_mem_nil, or_false] at hw
  subst w
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  decide +kernel

theorem single353_valid : ∀ w ∈ single353, Valid 12 7 353 w := by
  intro w hw
  simp only [single353, List.mem_cons, List.not_mem_nil, or_false] at hw
  subst w
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  decide +kernel

theorem single3061_valid : ∀ w ∈ single3061, Valid 12 13 3061 w := by
  intro w hw
  simp only [single3061, List.mem_cons, List.not_mem_nil, or_false] at hw
  subst w
  refine ⟨by norm_num, by decide, by decide, by decide, ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem single47_empty : ∀ a b c : Fin 7, survives 12 single47 a.val b.val c.val = false := by
  intro a
  fin_cases a <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem single353_empty : ∀ a b c : Fin 7, survives 12 single353 a.val b.val c.val = false := by
  intro a
  fin_cases a <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem single3061_empty : ∀ a b c : Fin 13, survives 12 single3061 a.val b.val c.val = false := by
  intro a
  fin_cases a <;> decide +kernel

theorem power47_normalized (n a b c : ℕ) :
    n ^ 47 ≠ 1 + 12 ^ a + 12 ^ b + 12 ^ c :=
  excludes_normalized (by decide) (by decide) single47_valid single47_empty n a b c

theorem power353_normalized (n a b c : ℕ) :
    n ^ 353 ≠ 1 + 12 ^ a + 12 ^ b + 12 ^ c :=
  excludes_normalized (by decide) (by decide) single353_valid single353_empty n a b c

theorem power3061_normalized (n a b c : ℕ) :
    n ^ 3061 ≠ 1 + 12 ^ a + 12 ^ b + 12 ^ c :=
  excludes_normalized (by decide) (by decide) single3061_valid single3061_empty n a b c

/-! ## Controls: zero, period, and dropped-modulus witnesses -/

/-- The zero residue must survive. -/
theorem zero_retained : residue 12 5 0 0 1 = 0 ∧ passes 12 (5, 1) 0 0 1 = true := by
  decide +kernel

/-- Without a period hypothesis the exponent reduction is not valid. -/
theorem wrong_period : residue 12 5 1 0 0 ≠ residue 12 5 (1 % 1) 0 0 := by decide +kernel

/-- The normalized square at four units exists; no all-exponent claim is made. -/
theorem square_control : (2 : ℕ) ^ 2 = 1 + 12 ^ 0 + 12 ^ 0 + 12 ^ 0 := by decide +kernel

/-- Each of the five cube witness primes is necessary for this particular cover. -/
theorem cube_drop_controls :
    survives 12 (cubes.filter (fun w => w.1 != 19)) 0 6 12 = true ∧
    survives 12 (cubes.filter (fun w => w.1 != 37)) 0 4 14 = true ∧
    survives 12 (cubes.filter (fun w => w.1 != 157)) 0 8 9 = true ∧
    survives 12 (cubes.filter (fun w => w.1 != 1801)) 0 3 15 = true ∧
    survives 12 (cubes.filter (fun w => w.1 != 80749)) 0 2 10 = true := by decide +kernel

/-- Each of the five fourth-power witness primes is necessary for its cover. -/
theorem fourth_drop_controls :
    survives 12 (fourths.filter (fun w => w.1 != 5)) 0 3 7 = true ∧
    survives 12 (fourths.filter (fun w => w.1 != 13)) 0 2 6 = true ∧
    survives 12 (fourths.filter (fun w => w.1 != 29)) 0 1 5 = true ∧
    survives 12 (fourths.filter (fun w => w.1 != 89)) 3 5 6 = true ∧
    survives 12 (fourths.filter (fun w => w.1 != 233)) 1 2 3 = true := by decide +kernel

/-- Square expansion at the first site after a complete power-sized block. -/
theorem restart_square (B m : ℕ) :
    (B ^ m + 1) ^ 2 = B ^ (2 * m) + 2 * B ^ m + 1 := by
  rw [Nat.mul_comm 2 m, pow_mul]
  ring

/-- The base-12 witness 1729=12^3+1 has a four-unit square expansion. -/
theorem restart1729 : (1729 : ℕ) = 12 ^ 3 + 1 ∧
    (1729 : ℕ) ^ 2 = 12 ^ 6 + 2 * 12 ^ 3 + 1 := by decide +kernel

end DigitSumTorus
