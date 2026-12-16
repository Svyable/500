import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Exact fractional least periods of three six-point integer tiles
The three tiles are the mixed-prime example in Svyable/500 #149.
The theorem makes no a priori periodicity assumption on the rational common complement.
-/

namespace FractionalPeriod

open scoped BigOperators

def covers (f : ℤ → ℚ) : Prop :=
  ∀ x : ℤ,
    f x + f (x-7) + f (x-14) + f (x-21) + f (x-28) + f (x-35) = 1 ∧
    f (x-6) + f (x-7) + f (x-20) + f (x-21) + f (x-34) + f (x-35) = 1 ∧
    f (x-6) + f (x-7) + f (x-14) + f (x-27) + f (x-28) + f (x-35) = 1

def period (f : ℤ → ℚ) (d : ℤ) : Prop := ∀ x, f (x+d) = f x

def least (f : ℤ → ℚ) (d : ℤ) : Prop :=
  0 < d ∧ period f d ∧ ∀ k, 0 < k → period f k → d ≤ k

theorem psub {f : ℤ → ℚ} {a b : ℤ} (ha : period f a) (hb : period f b) :
    period f (a-b) := by
  intro x
  have h := ha (x-b)
  rw [show x-b+a = x+(a-b) by omega] at h
  exact h.trans (by simpa only [sub_add_cancel] using (hb (x-b)).symm)

theorem pnsmul {f : ℤ → ℚ} {d : ℤ} (h : period f d) (q : ℕ) :
    period f ((q : ℤ)*d) := by
  intro x
  induction q with
  | zero => simp
  | succ q ih =>
    push_cast
    rw [add_mul, one_mul, ← add_assoc, h, ih]

theorem p42 {f : ℤ → ℚ} (h : covers f) : period f 42 := by
  intro x
  have h1 := (h (x+42)).1
  have h2 := (h (x+35)).1
  rw [show x+42-7=x+35 by omega, show x+42-14=x+28 by omega,
      show x+42-21=x+21 by omega, show x+42-28=x+14 by omega,
      show x+42-35=x+7 by omega] at h1
  rw [show x+35-7=x+28 by omega, show x+35-14=x+21 by omega,
      show x+35-21=x+14 by omega, show x+35-28=x+7 by omega,
      show x+35-35=x by omega] at h2
  linarith only [h1,h2]

theorem least_divides {f : ℤ → ℚ} {d k : ℤ} (hd : least f d) (hk : period f k)
    (hk0 : 0 ≤ k) : d ∣ k := by
  have hq := pnsmul hd.2.1 (k / d).toNat
  have hcast : ((k / d).toNat : ℤ) = k / d := Int.toNat_of_nonneg (Int.ediv_nonneg hk0 hd.1.le)
  rw [hcast, mul_comm] at hq
  have hp := psub hk hq
  have he := Int.emod_add_mul_ediv k d
  have heq : k - d * (k / d) = k % d := by omega
  rw [heq] at hp
  have hn := Int.emod_nonneg k hd.1.ne'
  have ht := Int.emod_lt_of_pos k hd.1
  exact Int.dvd_of_emod_eq_zero (by
    by_contra! hz
    have := hd.2.2 (k % d) (by omega) hp
    omega)

private theorem p6_of_p14 {f : ℤ → ℚ} (h : covers f) (h14 : period f 14) :
    period f 6 := by
  intro x
  have h1 := (h (x+6)).1
  have h2 := (h (x+6)).2.1
  have e1 : f (x+6-14) = f (x+6) := by
    simpa only [sub_add_cancel] using (h14 (x+6-14)).symm
  have e2 : f (x+6-28) = f (x+6) := by
    have e := (pnsmul h14 2 (x+6-28)).symm
    exact e.trans (congrArg f (by norm_num))
  have e3 : f (x+6-6) = f x := by rw [add_sub_cancel_right]
  have e4 : f (x+6-20) = f x := by
    rw [show x+6-20=x-14 by omega]
    simpa only [sub_add_cancel] using (h14 (x-14)).symm
  have e5 : f (x+6-34) = f x := by
    rw [show x+6-34=x-28 by omega]
    have e := (pnsmul h14 2 (x-28)).symm
    exact e.trans (congrArg f (by norm_num))
  linarith only [h1,h2,e1,e2,e3,e4,e5]

private theorem p6_of_p21 {f : ℤ → ℚ} (h : covers f) (h21 : period f 21) :
    period f 6 := by
  intro x
  have h1 := (h (x+6)).1
  have h2 := (h (x+6)).2.2
  have e1 : f (x+6-21) = f (x+6) := by
    simpa only [sub_add_cancel] using (h21 (x+6-21)).symm
  have e2 : f (x+6-6) = f x := by rw [add_sub_cancel_right]
  have e3 : f (x+6-27) = f x := by
    rw [show x+6-27=x-21 by omega]
    simpa only [sub_add_cancel] using (h21 (x-21)).symm
  linarith only [h1,h2,e1,e2,e3]

def allowed (d : ℤ) : Prop := d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 ∨ d = 42

theorem upper {f : ℤ → ℚ} {d : ℤ} (h : covers f) (hd : least f d) : allowed d := by
  have hdv := least_divides hd (p42 h) (by decide)
  have h0 := hd.1
  have h1 := hd.2.2 42 (by decide) (p42 h)
  have hh : ∀ n : Fin 43, (n.val : ℤ) ∣ 42 → 0 < (n.val : ℤ) →
      allowed (n.val : ℤ) ∨ (n.val : ℤ) = 7 ∨ (n.val : ℤ) = 14 ∨ (n.val : ℤ) = 21 := by
    unfold allowed
    decide +kernel
  let i : Fin 43 := ⟨d.toNat, by omega⟩
  have hi : (i.val : ℤ) = d := Int.toNat_of_nonneg h0.le
  have hcases := hh i
  rw [hi] at hcases
  rcases hcases hdv h0 with ha | rfl | rfl | rfl
  · exact ha
  · have h14 : period f 14 := pnsmul hd.2.1 2
    have hp : period f 2 := psub (psub h14 (p6_of_p14 h h14)) (p6_of_p14 h h14)
    have := hd.2.2 2 (by decide) hp
    omega
  · have h6 := p6_of_p14 h hd.2.1
    have hp : period f 2 := psub (psub hd.2.1 h6) h6
    have := hd.2.2 2 (by decide) hp
    omega
  · have h6 := p6_of_p21 h hd.2.1
    have hp : period f 3 := psub hd.2.1 (pnsmul h6 3)
    have := hd.2.2 3 (by decide) hp
    omega

def witness (d x : ℤ) : ℚ :=
  let y := x % d
  let n := if d = 42 then
    12 + (if y % 2 = 0 then 1 else -1) * (if y % 3 = 0 then 2 else -1) *
      (if y % 7 = 0 then 1 else 0)
    else if y = 0 then 11 + d else 11
  (n : ℚ) / 72

private theorem witness_modEq {d x y : ℤ} (h : x ≡ y [ZMOD d]) :
    witness d x = witness d y := by
  unfold witness
  rw [show x % d = y % d from h]

private theorem witness_period (d : ℤ) : period (witness d) d := by
  intro x
  apply witness_modEq
  exact Int.add_emod_right x d

private def residueChecks (d : ℤ) : Prop :=
  ∀ i : Fin 42,
    let x : ℤ := i.val
    let f := witness d
    (0 ≤ f x ∧ f x ≤ 1) ∧
    (f x + f (x-7) + f (x-14) + f (x-21) + f (x-28) + f (x-35) = 1) ∧
    (f (x-6) + f (x-7) + f (x-20) + f (x-21) + f (x-34) + f (x-35) = 1) ∧
    (f (x-6) + f (x-7) + f (x-14) + f (x-27) + f (x-28) + f (x-35) = 1) ∧
    (0 < x → x < d → f x ≠ f 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checks {d : ℤ} (hd : allowed d) : residueChecks d := by
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> unfold residueChecks <;> decide +kernel

theorem lower {d : ℤ} (hd : allowed d) :
    ∃ f : ℤ → ℚ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ covers f ∧ least f d := by
  have hd0 : 0 < d := by rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide
  have hd42 : d ≤ 42 := by rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide
  have hdvd : d ∣ (42 : ℤ) := by rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide
  have hx (x : ℤ) : 0 ≤ x % 42 ∧ x % 42 < 42 := ⟨Int.emod_nonneg x (by decide),
    Int.emod_lt_of_pos x (by decide)⟩
  have hex (x : ℤ) : ∃ i : Fin 42, (i.val : ℤ) = x % 42 := by
    have hh := hx x
    exact ⟨⟨(x % 42).toNat, by omega⟩, by simp [Int.toNat_of_nonneg hh.1]⟩
  have hmod (x y : ℤ) : witness d (x % 42 - y) = witness d (x - y) :=
    witness_modEq (((Int.mod_modEq x 42).of_dvd hdvd).sub (Int.ModEq.refl y))
  refine ⟨witness d, ?_, ?_, hd0, witness_period d, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := hex x
    have h := (checks hd i).1
    change 0 ≤ witness d (i.val : ℤ) ∧ witness d (i.val : ℤ) ≤ 1 at h
    rw [hi, ← sub_zero (x % 42), hmod, sub_zero] at h
    exact h
  · intro x
    obtain ⟨i, hi⟩ := hex x
    have hc := (checks hd i).2
    rw [hi] at hc
    have hzero : witness d (x % 42) = witness d x := by
      simpa only [sub_zero] using hmod x 0
    simp only [hzero, hmod] at hc
    exact ⟨hc.1,hc.2.1,hc.2.2.1⟩
  · intro k hk hpk
    by_contra! hk'
    obtain ⟨i, hi⟩ := hex k
    have hik : (i.val : ℤ) = k := hi.trans (Int.emod_eq_of_lt hk.le (hk'.trans_le hd42))
    have hc := (checks hd i).2.2.2.2
    rw [hik] at hc
    exact hc hk hk' (by simpa only [zero_add] using hpk 0)

theorem classification (d : ℤ) :
    (∃ f : ℤ → ℚ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ covers f ∧ least f d) ↔ allowed d :=
  ⟨fun ⟨_, _, hc, hd⟩ => upper hc hd, lower⟩

def anchor : Finset ℤ := {0, 7, 14, 21, 28, 35}

def shiftTwo : Finset ℤ := {6, 7, 20, 21, 34, 35}

def shiftThree : Finset ℤ := {6, 7, 14, 27, 28, 35}

def commonCover (f : ℤ → ℚ) : Prop :=
  ∀ x : ℤ, (∑ a ∈ anchor, f (x - a)) = 1 ∧
    (∑ a ∈ shiftTwo, f (x - a)) = 1 ∧ (∑ a ∈ shiftThree, f (x - a)) = 1

theorem covers_iff_commonCover (f : ℤ → ℚ) : covers f ↔ commonCover f := by
  unfold covers commonCover anchor shiftTwo shiftThree
  norm_num [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, add_assoc]

/-- The only positive least periods of fractional common complements of the three tiles are
$1,2,3,6,42$. Each is attained by a function taking rational values in $[0,1]$. -/
theorem exactCommonCoverPeriods (d : ℤ) :
    (∃ f : ℤ → ℚ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ commonCover f ∧ least f d) ↔
      d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 ∨ d = 42 := by
  constructor
  · rintro ⟨f, -, hc, hd⟩
    exact upper ((covers_iff_commonCover f).2 hc) hd
  · intro hd
    obtain ⟨f, hb, hc, hp⟩ := lower hd
    exact ⟨f, hb, (covers_iff_commonCover f).1 hc, hp⟩

end FractionalPeriod

#print axioms FractionalPeriod.classification
#print axioms FractionalPeriod.exactCommonCoverPeriods
