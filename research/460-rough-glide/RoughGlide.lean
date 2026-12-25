/- Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: Apache-2.0 -/
module
public import Mathlib

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Svyable.RoughGlide

open scoped BigOperators

/-- The positive rough-offset predicate, in the natural-number window. -/
def RoughAt (n d : ℕ) : Prop :=
  d < n ∧ ∀ p : ℕ, p.Prime → p ≤ d → ¬ p ∣ n - d

/-- Reflection across the shell's half-integer center preserves odd prime masks. -/
def OddWheelPhase (n A : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p < 2 * A → p ∣ 2 * n - (3 * A - 1)

def gap (A d : ℕ) : ℕ :=
  (3 * A - 1 - 2 * d) + (2 * d - (3 * A - 1))

/-- Exact translation defect: the centered displacement and twice the
physical translate have the same divisibility on a fixed prime rail. -/
theorem gap_dvd_iff (n A d p : ℕ) (hn : 2 * A ≤ n)
    (hd : d < 2 * A) (hp : p ∣ 2 * n - (3 * A - 1)) :
    p ∣ gap A d ↔ p ∣ 2 * (n - d) := by
  by_cases h : 2 * d ≤ 3 * A - 1
  · have he : 2 * (n - d) = (2 * n - (3 * A - 1)) + gap A d := by
      unfold gap
      omega
    rw [he]
    constructor
    · exact fun hr => dvd_add hp hr
    · intro hr
      have hh := Nat.dvd_sub hr hp
      simpa using hh
  · have he : 2 * n - (3 * A - 1) = 2 * (n - d) + gap A d := by
      unfold gap
      omega
    constructor
    · intro hr
      rw [he] at hp
      have hh := Nat.dvd_sub hp hr
      simpa using hh
    · intro hr
      rw [he] at hp
      have hh := Nat.dvd_sub hp hr
      simpa using hh

/-- Fixed odd-wheel classes have only the central adjacent candidates;
the parity twist selects precisely one. -/
theorem rough_fixed_iff (n A d : ℕ) (hA : 2 ≤ A) (hev : A % 2 = 0)
    (hn : 2 * A ≤ n) (hd : A ≤ d) (hd' : d < 2 * A)
    (hphase : OddWheelPhase n A) :
    RoughAt n d ↔ gap A d = 1 ∧ ¬ 2 ∣ n - d := by
  have hgapodd : gap A d % 2 = 1 := by
    unfold gap
    omega
  have hgaple : gap A d < A := by
    unfold gap
    omega
  constructor
  · intro hr
    refine ⟨?_, hr.2 2 Nat.prime_two (by omega)⟩
    by_contra hne
    obtain ⟨p, hp, hpdiv⟩ := Nat.ne_one_iff_exists_prime_dvd.mp hne
    have hpg : p ≤ gap A d := Nat.le_of_dvd (by omega) hpdiv
    have hp2 : p ≠ 2 := by
      intro he
      subst p
      have hh := Nat.dvd_iff_mod_eq_zero.mp hpdiv
      omega
    have hprod := (gap_dvd_iff n A d p hn hd' (hphase p hp hp2 (by omega))).mp hpdiv
    rcases hp.dvd_mul.mp hprod with h | h
    · have hle := Nat.le_of_dvd (by decide : 0 < 2) h
      have hpl := hp.two_le
      omega
    · exact hr.2 p hp (by omega) h
  · rintro ⟨hg, htwo⟩
    refine ⟨by omega, ?_⟩
    intro p hp hpd hdiv
    have hp2 : p ≠ 2 := by
      intro he
      subst p
      exact htwo hdiv
    have hprod : p ∣ 2 * (n - d) := dvd_mul_of_dvd_right hdiv 2
    have hdg := (gap_dvd_iff n A d p hn hd' (hphase p hp hp2 (by omega))).mpr hprod
    rw [hg] at hdg
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hdg
    have hpl := hp.two_le
    omega

/-- The entire shell, not just the quotient representative, contains exactly
one rough mark when the odd-wheel phase is reflection-fixed. -/
theorem fixed_shell_unique (n A : ℕ) (hA : 2 ≤ A) (hev : A % 2 = 0)
    (hn : 2 * A ≤ n) (hphase : OddWheelPhase n A) :
    ∃! d : ℕ, A ≤ d ∧ d < 2 * A ∧ RoughAt n d := by
  let c := (3 * A - 1) / 2
  let w := if (n-c) % 2 = 0 then c + 1 else c
  have hc : 2 * c = 3 * A - 2 := by
    dsimp [c]
    omega
  have hw : A ≤ w ∧ w < 2 * A := by
    dsimp [w]
    split <;> omega
  have hwg : gap A w = 1 := by
    unfold gap
    dsimp [w]
    split <;> omega
  have hwp : ¬ 2 ∣ n - w := by
    rw [Nat.dvd_iff_mod_eq_zero]
    dsimp [w]
    split <;> omega
  refine ⟨w, ⟨hw.1, hw.2, (rough_fixed_iff n A w hA hev hn hw.1 hw.2 hphase).mpr
    ⟨hwg, hwp⟩⟩, ?_⟩
  intro d hd
  obtain ⟨hdg, hdp⟩ := (rough_fixed_iff n A d hA hev hn hd.1 hd.2.1 hphase).mp hd.2.2
  rw [Nat.dvd_iff_mod_eq_zero] at hdp hwp
  unfold gap at hdg
  dsimp [w] at hwp ⊢
  split <;> omega

/-- Existence of arbitrarily late fixed phases, using the odd primorial. -/
theorem fixed_phase_arbitrarily_late (A H : ℕ) (hA : 2 ≤ A) (hev : A % 2 = 0) :
    ∃ n : ℕ, H < n ∧ 2 * A ≤ n ∧ OddWheelPhase n A := by
  classical
  let T := (Finset.range (2*A)).filter fun p : ℕ => p.Prime ∧ p ≠ 2
  let P := ∏ p ∈ T, p
  have oddProd : ∀ s : Finset ℕ, (∀ p ∈ s, Odd p) → Odd (∏ p ∈ s, p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      intro hs
      rw [Finset.prod_insert hx]
      exact (hs x (by simp)).mul (ih (fun p hp => hs p (by simp [hp])))
  have hP : Odd P := oddProd T (by
    intro p hp
    have hh := (Finset.mem_filter.mp hp).2
    exact hh.1.odd_of_ne_two hh.2)
  have hPm := Nat.odd_iff.mp hP
  let k := H + 2 * A + 1
  let n := (3*A-1+P)/2 + k*P
  have hmul : k ≤ k*P := by
    simpa only [mul_one] using Nat.mul_le_mul_left k (show 1 ≤ P by omega)
  have hmul' : H+2*A+1 ≤ k*P := by simpa only [k] using hmul
  have hbig : H < n ∧ 2*A ≤ n := by
    dsimp [n]
    omega
  have he : 2*((3*A-1+P)/2) = 3*A-1+P := by omega
  have h2n : 2*n = 3*A-1 + (2*k+1)*P := by
    dsimp [n]
    rw [Nat.mul_add, he]
    ring
  have hdiff : 2*n-(3*A-1) = (2*k+1)*P := by omega
  refine ⟨n, hbig.1, hbig.2, ?_⟩
  intro p hp hp2 hpd
  have hpP : p ∣ P := Finset.dvd_prod_of_mem (fun x : ℕ => x)
    (show p ∈ T by simp [T, hpd, hp, hp2])
  rw [hdiff]
  exact dvd_mul_of_dvd_right hpP _

/-- A fresh reflected endpoint cannot preserve the mod-five mask on two
consecutive dyadic shells; use integers to avoid truncated subtraction. -/
def MirrorFive (n m A : ℤ) : Prop :=
  ∀ d : ℤ, A ≤ d → d < 2*A →
    ((n-d)%5=0 ↔ (m-(3*A-1-d))%5=0)

theorem mirror_five_phase (n m A : ℤ) (hA : 5 ≤ A) (h : MirrorFive n m A) :
    (n+m-(3*A-1))%5=0 := by
  let d := A + (n-A)%5
  have hd : A ≤ d := by dsimp [d]; omega
  have hd' : d < 2*A := by dsimp [d]; omega
  have he : (n-d)%5=0 := by dsimp [d]; omega
  have hh := (h d hd hd').mp he
  omega

theorem no_common_glide (n m A : ℤ) (hA : 5 ≤ A) (h5 : A%5 ≠ 0) :
    ¬ (MirrorFive n m A ∧ MirrorFive n m (2*A)) := by
  rintro ⟨h₁, h₂⟩
  have hp₁ := mirror_five_phase n m A hA h₁
  have hp₂ := mirror_five_phase n m (2*A) (by omega) h₂
  omega

#print axioms gap_dvd_iff
#print axioms rough_fixed_iff
#print axioms fixed_shell_unique
#print axioms fixed_phase_arbitrarily_late
#print axioms mirror_five_phase
#print axioms no_common_glide
end Svyable.RoughGlide
