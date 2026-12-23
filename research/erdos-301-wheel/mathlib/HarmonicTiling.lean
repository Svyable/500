/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators
open Finset
namespace Erdos301

/-- Same statement as FormalConjectures/ErdosProblems/301.lean. -/
def NoUnitFractionSum (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ B ⊆ A.erase a, B.Nonempty →
    (1 : ℚ) / a ≠ ∑ b ∈ B, (1 : ℚ) / b

def IsMaxNoUnitFractionSumCard (N m : ℕ) : Prop :=
  IsGreatest {k | ∃ A ⊆ Finset.Icc 1 N, NoUnitFractionSum A ∧ A.card = k} m

theorem noUF_subset {A S : Finset ℕ} (h : NoUnitFractionSum A) (hs : S ⊆ A) :
    NoUnitFractionSum S := by
  intro a ha B hB hn
  apply h a (hs ha) B _ hn
  intro b hb
  have hh := mem_erase.mp (hB hb)
  exact mem_erase.mpr ⟨hh.1,hs hh.2⟩

/-- Unscaled membership in a homogeneous unit-fraction-free set. -/
def pullback (C A : Finset ℕ) (a : ℕ) := C.filter (fun c => a*c ∈ A)

theorem noUF_pullback {C A : Finset ℕ} {a : ℕ} (ha : 0 < a)
    (hA : NoUnitFractionSum A) : NoUnitFractionSum (pullback C A a) := by
  classical
  intro c hc S hs hne hsum
  have hca : a*c ∈ A := (mem_filter.mp hc).2
  let U := S.image (fun d => a*d)
  have hsub : U ⊆ A.erase (a*c) := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    have hd' := mem_erase.mp (hs hd)
    exact mem_erase.mpr ⟨by
      intro he
      exact hd'.1 (Nat.eq_of_mul_eq_mul_left ha he), (mem_filter.mp hd'.2).2⟩
  have hnon : U.Nonempty := hne.image _
  apply hA (a*c) hca U hsub hnon
  have hinj : Set.InjOn (fun d : ℕ => a*d) S := fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left ha he
  rw [show (∑ b ∈ U, (1:ℚ)/b) = ∑ d ∈ S, (1:ℚ)/(a*d : ℕ) from sum_image hinj]
  push_cast
  have hscale (d : ℕ) : (1:ℚ)/((a:ℚ)*d) = (1/(a:ℚ))*(1/(d:ℚ)) := by
    simp [one_div, mul_comm]
  simp_rw [hscale]
  rw [← mul_sum,hsum]

def initialBox (C : Finset ℕ) (x : ℕ) := C.filter (· ≤ x)

def thresholds (T : Finset ℕ) (x : ℕ) := T.filter (· ≤ x)

theorem threshold_all {C T A : Finset ℕ}
    (h : ∀ t ∈ T, (thresholds T t).card ≤ ((initialBox C t) \ A).card) (x : ℕ) :
    (thresholds T x).card ≤ ((initialBox C x) \ A).card := by
  classical
  by_cases hn : (thresholds T x).Nonempty
  · let t := (thresholds T x).max' hn
    have ht := mem_filter.mp (max'_mem _ hn)
    have he : thresholds T t = thresholds T x := by
      ext z
      simp only [thresholds,mem_filter]
      exact ⟨fun ⟨hz,hzt⟩ => ⟨hz,hzt.trans ht.2⟩,
        fun ⟨hz,hzx⟩ => ⟨hz, le_max' _ z (mem_filter.mpr ⟨hz,hzx⟩)⟩⟩
    rw [← he]
    exact (h t ht.1).trans (card_le_card (sdiff_subset_sdiff_left A
      (by
        intro z hz
        exact mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.trans ht.2⟩)))
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

/-- Finite list of separated smooth blocks: both base multipliers and
internal denominators divide a fixed power of the wheel modulus. -/
def omittedFiber (C A : Finset ℕ) (N : ℕ) (a : ℕ) : Finset ℕ :=
  ((initialBox C (N/a)).image (fun c => a*c)) \ A

theorem omittedFiber_card {C A : Finset ℕ} {N a : ℕ} (ha : 0 < a) :
    (omittedFiber C A N a).card =
      ((initialBox C (N/a)) \ pullback C A a).card := by
  classical
  have h : omittedFiber C A N a =
      (((initialBox C (N/a)) \ pullback C A a).image (fun c => a*c)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨c,hc,rfl⟩ := mem_image.mp (mem_sdiff.mp hx).1
      exact mem_image.mpr ⟨c,mem_sdiff.mpr ⟨hc,fun hh => (mem_sdiff.mp hx).2 (mem_filter.mp hh).2⟩,rfl⟩
    · intro hx
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_sdiff.mp hc).1,
        fun hh => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hc).1).1,hh⟩)⟩
  rw [h,card_image_of_injective _]
  intro x y he
  exact Nat.eq_of_mul_eq_mul_left ha he

theorem omittedFiber_subset {C A : Finset ℕ} (hC : ∀ c ∈ C, 0 < c)
    {N a : ℕ} (ha : 0 < a) : omittedFiber C A N a ⊆ Icc 1 N \ A := by
  intro x hx
  obtain ⟨c,hc,rfl⟩ := mem_image.mp (mem_sdiff.mp hx).1
  have hcc := mem_filter.mp hc
  refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ha (hC c hcc.1),?_⟩,(mem_sdiff.mp hx).2⟩
  simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le ha).mp hcc.2

def core (M N : ℕ) : Finset ℕ := (Icc 1 N).filter (fun a => a.Coprime M)

def basePairs (B : Finset ℕ) (M N : ℕ) : Finset (ℕ×ℕ) := B.product (core M N)

/-- Distinct core integers cannot lead to the same point when multiplied
by divisors of a common wheel power. -/
theorem separated_core {M e a b u v : ℕ} (ha : a.Coprime M) (hb : b.Coprime M)
    (hu : u ∣ M^e) (hv : v ∣ M^e) (heq : a*u = b*v) : a = b := by
  have hau : a.Coprime v := (ha.pow_right e).coprime_dvd_right hv
  have hbu : b.Coprime u := (hb.pow_right e).coprime_dvd_right hu
  have hab : a ∣ b := hau.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a u)
  have hba : b ∣ a := hbu.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right b v)
  exact Nat.dvd_antisymm hab hba

theorem omitted_disjoint {B C A : Finset ℕ} {M N e : ℕ}
    (_hB : ∀ b ∈ B, 0 < b)
    (hdiv : ∀ b ∈ B, ∀ c ∈ C, b*c ∣ M^e)
    (hinj : ((B.product C : Finset (ℕ×ℕ)) : Set (ℕ×ℕ)).InjOn (fun z => z.1*z.2)) :
    ((basePairs B M N : Finset (ℕ×ℕ)) : Set (ℕ×ℕ)).PairwiseDisjoint
      (fun z => omittedFiber C A N (z.2*z.1)) := by
  classical
  intro z hz w hw hne
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨c,hc,hcx⟩ := mem_image.mp (mem_sdiff.mp hx).1
  obtain ⟨d,hd,hdx⟩ := mem_image.mp (mem_sdiff.mp hy).1
  have hz' := mem_product.mp hz
  have hw' := mem_product.mp hw
  have hcz := (mem_filter.mp hc).1
  have hdw := (mem_filter.mp hd).1
  have heq : z.2*(z.1*c) = w.2*(w.1*d) := by
    calc
      _ = (z.2*z.1)*c := by ring
      _ = x := hcx
      _ = (w.2*w.1)*d := hdx.symm
      _ = _ := by ring
  have hcore : z.2 = w.2 := separated_core
    (mem_filter.mp hz'.2).2 (mem_filter.mp hw'.2).2
    (hdiv z.1 hz'.1 c hcz) (hdiv w.1 hw'.1 d hdw) heq
  have hzpos : 0 < z.2 := (mem_Icc.mp (mem_filter.mp hz'.2).1).1
  have hm : z.1*c = w.1*d := Nat.eq_of_mul_eq_mul_left hzpos (by rwa [← hcore] at heq)
  have hpair : (z.1,c) = (w.1,d) := @hinj (z.1,c)
    (mem_product.mpr ⟨hz'.1,hcz⟩) (w.1,d) (mem_product.mpr ⟨hw'.1,hdw⟩) hm
  have hfst := @congrArg (ℕ×ℕ) ℕ (z.1,c) (w.1,d) Prod.fst hpair
  exact hne (Prod.ext hfst hcore)

/-- A disjoint tiled certificate gives a finite omission budget at every N. -/
theorem finite_omission_budget {B C T A : Finset ℕ} {M N e : ℕ}
    (hA : A ⊆ Icc 1 N) (hfree : NoUnitFractionSum A)
    (hB : ∀ b ∈ B, 0 < b) (hC : ∀ c ∈ C, 0 < c)
    (hdiv : ∀ b ∈ B, ∀ c ∈ C, b*c ∣ M^e)
    (hinj : ((B.product C : Finset (ℕ×ℕ)) : Set (ℕ×ℕ)).InjOn (fun z => z.1*z.2))
    (hcert : ∀ S ⊆ C, NoUnitFractionSum S → ∀ t ∈ T,
      (thresholds T t).card ≤ ((initialBox C t) \ S).card) :
    A.card + (∑ z ∈ basePairs B M N, (thresholds T (N/(z.2*z.1))).card) ≤ N := by
  classical
  let F := fun z : ℕ×ℕ => omittedFiber C A N (z.2*z.1)
  have hsub : (basePairs B M N).biUnion F ⊆ Icc 1 N \ A := by
    intro x hx
    obtain ⟨z,hz,hxz⟩ := mem_biUnion.mp hx
    have hz' := mem_product.mp hz
    exact omittedFiber_subset hC
      (Nat.mul_pos (mem_Icc.mp (mem_filter.mp hz'.2).1).1 (hB _ hz'.1)) hxz
  have hdis := omitted_disjoint (N := N) (A := A) hB hdiv hinj
  have hsum : (∑ z ∈ basePairs B M N, (thresholds T (N/(z.2*z.1))).card) ≤
      ∑ z ∈ basePairs B M N, (F z).card := by
    apply sum_le_sum
    intro z hz
    have hz' := mem_product.mp hz
    have hpos := Nat.mul_pos (mem_Icc.mp (mem_filter.mp hz'.2).1).1 (hB _ hz'.1)
    rw [show (F z).card = ((initialBox C (N/(z.2*z.1))) \ pullback C A (z.2*z.1)).card
      from omittedFiber_card hpos]
    exact threshold_all (hcert _ (filter_subset _ _) (noUF_pullback hpos hfree)) _
  rw [← card_biUnion hdis] at hsum
  have h := hsum.trans (card_le_card hsub)
  rw [card_sdiff_of_subset hA,Nat.card_Icc] at h
  have hcard := card_le_card hA
  rw [Nat.card_Icc] at hcard
  omega

#print axioms finite_omission_budget
end Erdos301
