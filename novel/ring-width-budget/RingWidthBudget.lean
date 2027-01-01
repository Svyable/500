import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic

/-!
# Finite ring-test budgets under a mandatory divisor-cover condition

Inspired by Keith Adler, *Two Rings Suffice*, power-growth theorem, exact donor
`keithadler/lean-gct@93a2cb556b97214a7051d962828c09f39a3c52af`,
`LeanGCT.Patterns.every_divisor` in `LeanGCT/Cycles.lean` (Apache-2.0).
The finite width-budget results here are independent arithmetic consequences.
No source code from the donor is copied or imported. Divisor coverage is a
necessary condition for complete cellular-automaton tests, not sufficient.
-/

namespace RingWidthBudget

/-- Every required positive divisor up to D is represented in a tested width. -/
def Covers (D : ℕ) (A : Finset ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ D → ∃ n ∈ A, d ∣ n

/-- Widths are positive and do not exceed the prescribed maximum. -/
def Bounded (W : ℕ) (A : Finset ℕ) : Prop :=
  ∀ n ∈ A, 0 < n ∧ n ≤ W

/-- The maximal divisibility elements in the required interval. -/
def top (D : ℕ) : Finset ℕ := Finset.Ioc (D / 2) D

/-- Every positive divisor d ≤ D divides an element in the upper half. -/
theorem exists_top_multiple {D d : ℕ} (hd : 0 < d) (hdD : d ≤ D) :
    ∃ n ∈ top D, d ∣ n := by
  by_cases h : D / 2 < d
  · exact ⟨d, Finset.mem_Ioc.mpr ⟨h, hdD⟩, dvd_rfl⟩
  · let n := d * (D / d)
    have he : D % d + n = D := Nat.mod_add_div D d
    have hr : D % d < d := Nat.mod_lt _ hd
    have hn : D / 2 < n ∧ n ≤ D := by omega
    exact ⟨n, Finset.mem_Ioc.mpr hn, ⟨D / d, rfl⟩⟩

/-- Testing every maximal divisor is equivalent to covering all required divisors. -/
theorem covers_iff_top {D : ℕ} {A : Finset ℕ} :
    Covers D A ↔ ∀ d ∈ top D, ∃ n ∈ A, d ∣ n := by
  constructor
  · intro h d hd
    have hmem := Finset.mem_Ioc.mp hd
    exact h d (by omega) hmem.2
  · intro h d hd hdD
    obtain ⟨m, hm, hdm⟩ := exists_top_multiple hd hdD
    obtain ⟨n, hn, hmn⟩ := h m hm
    exact ⟨n, hn, dvd_trans hdm hmn⟩

/-- Any required divisor above half the allowed maximum must itself be tested. -/
theorem forced_large {D W : ℕ} {A : Finset ℕ}
    (hcover : Covers D A) (hbound : Bounded W A) :
    Finset.Ioc (W / 2) D ⊆ A := by
  intro d hd
  have hdd := Finset.mem_Ioc.mp hd
  obtain ⟨n, hn, hdn⟩ := hcover d (by omega) hdd.2
  obtain ⟨hpos, hle⟩ := hbound n hn
  obtain ⟨m, hm⟩ := hdn
  have hmpos : 0 < m := by
    by_contra h
    have hz : m = 0 := by omega
    simp [hz] at hm
    omega
  have hme : m ≤ 1 := by
    by_contra h
    have h2 : 2 ≤ m := by omega
    have htwo : d * 2 ≤ d * m := Nat.mul_le_mul_left d h2
    omega
  have hm1 : m = 1 := by omega
  rw [hm, hm1, mul_one] at hn
  exact hn

/-- The forced upper interval yields a general lower bound even when W exceeds D. -/
theorem card_lower {D W : ℕ} {A : Finset ℕ}
    (hcover : Covers D A) (hbound : Bounded W A) :
    D - W / 2 ≤ A.card := by
  simpa using Finset.card_le_card (forced_large hcover hbound)

/-- At cap D the upper half is itself a feasible divisor cover. -/
theorem top_covers (D : ℕ) : Covers D (top D) :=
  covers_iff_top.mpr fun d hd => ⟨d, hd, dvd_rfl⟩

theorem top_bounded (D : ℕ) : Bounded D (top D) := by
  intro n hn
  have hh := Finset.mem_Ioc.mp hn
  exact ⟨by omega, hh.2⟩

/-- Under the minimum cap, the forced interval completely characterizes arithmetic cover. -/
theorem covers_minimum_cap_iff {D : ℕ} {A : Finset ℕ} (hbound : Bounded D A) :
    Covers D A ↔ top D ⊆ A := by
  constructor
  · intro h
    exact forced_large h hbound
  · intro h d hd hdD
    obtain ⟨n, hn, hdn⟩ := exists_top_multiple hd hdD
    exact ⟨n, h hn, hdn⟩

/-- The unique inclusion-minimal cover at cap D has exactly D−⌊D/2⌋ widths. -/
theorem minimum_cap_card (D : ℕ) :
    (top D).card = D - D / 2 ∧ Bounded D (top D) ∧ Covers D (top D) ∧
      ∀ A : Finset ℕ, Bounded D A → Covers D A → (top D).card ≤ A.card := by
  refine ⟨by simp [top], top_bounded D, top_covers D, ?_⟩
  intro A hbound hcover
  exact Finset.card_le_card ((covers_minimum_cap_iff hbound).mp hcover)

/-- Every monotone experiment-cost objective is minimized by the same forced interval. -/
theorem minimum_cap_monotone_cost {D : ℕ} {A : Finset ℕ} {c : Finset ℕ → ℕ}
    (hc : Monotone c) (hbound : Bounded D A) (hcover : Covers D A) :
    c (top D) ≤ c A :=
  hc ((covers_minimum_cap_iff hbound).mp hcover)

/-- Pairwise LCM-incompatible required tests need distinct selected widths. -/
theorem incompatible_card_lower {D W : ℕ} {P A : Finset ℕ}
    (hreq : ∀ d ∈ P, 0 < d ∧ d ≤ D)
    (hpair : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → W < Nat.lcm a b)
    (hcover : Covers D A) (hbound : Bounded W A) :
    P.card ≤ A.card := by
  classical
  have H (d : ↥P) : ∃ n : ↥A, (d : ℕ) ∣ (n : ℕ) := by
    obtain ⟨hd, hle⟩ := hreq d d.property
    obtain ⟨n, hn, hdn⟩ := hcover d hd hle
    exact ⟨⟨n, hn⟩, hdn⟩
  let f : ↥P → ↥A := fun d => Classical.choose (H d)
  have hf (d : ↥P) : (d : ℕ) ∣ (f d : ℕ) := Classical.choose_spec (H d)
  have hi : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hne' : (a : ℕ) ≠ (b : ℕ) := fun e => hne (Subtype.ext e)
    have hd : (b : ℕ) ∣ (f a : ℕ) := by rw [hab]; exact hf b
    have hl : Nat.lcm (a : ℕ) (b : ℕ) ∣ (f a : ℕ) := Nat.lcm_dvd (hf a) hd
    obtain ⟨hp, hw⟩ := hbound (f a) (f a).property
    exact (not_lt_of_ge ((Nat.le_of_dvd hp hl).trans hw))
      (hpair a a.property b b.property hne')
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hi

/-- Instantiate the exact divisor consequence of Adler's growth law at a minimal cap.
Here r+1 corresponds to floor((k−2)/2); the hypothesis is the donor's actual
divisor coverage conclusion, not a new proof of cellular automaton classification. -/
theorem adler_minimum_cap_count (r : ℕ) (A : Finset ℕ)
    (hcover : ∀ d : ℕ, 0 < d → d < 2 ^ (r + 1) → ∃ n ∈ A, d ∣ n)
    (hbound : Bounded (2 ^ (r + 1) - 1) A) :
    2 ^ r ≤ A.card := by
  have hp : 0 < (2 : ℕ) ^ (r + 1) := Nat.pow_pos (n := r + 1) (by decide)
  have hcover' : Covers (2 ^ (r + 1) - 1) A := by
    intro d hd hle
    exact hcover d hd (by omega)
  have h := card_lower hcover' hbound
  have hp' : 0 < (2 : ℕ) ^ r := Nat.pow_pos (n := r) (by decide)
  rw [pow_succ] at h
  omega

/-- Pairwise LCM checks alone do not certify a multi-way grouping. -/
theorem triple_pairwise_feasible :
    Nat.lcm 2 3 ≤ 15 ∧ Nat.lcm 2 5 ≤ 15 ∧ Nat.lcm 3 5 ≤ 15 := by decide

theorem triple_joint_impossible :
    ¬ ∃ n : ℕ, 0 < n ∧ n ≤ 15 ∧ 2 ∣ n ∧ 3 ∣ n ∧ 5 ∣ n := by
  rintro ⟨n, hp, hw, h2, h3, h5⟩
  have hh := Nat.lcm_dvd (Nat.lcm_dvd h2 h3) h5
  have e : Nat.lcm (Nat.lcm 2 3) 5 = 30 := by decide
  rw [e] at hh
  have := Nat.le_of_dvd hp hh
  omega

/-- A concrete minimal-budget cover at the first exponential D=15 example. -/
theorem fifteen_card : (top 15).card = 8 := by decide

end RingWidthBudget
