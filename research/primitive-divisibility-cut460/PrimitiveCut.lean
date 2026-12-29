/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Finite divisibility cut accounting with explicit slack and leakage

This independently stated finite bookkeeping lemma is motivated by Mark Kim
(2026), *The sharp cutoff for the Erdős sum of a primitive set*, §2 and §6,
https://hexagonmath.org/2612.10552. It verifies a supplied weighted flow, not
the existence of Kim's numerical certificates, nor the infinite cutoff.

Orient edges from larger integers to their proper positive divisors.
A primitive antichain is an admissible stopping boundary: its elements
cannot send flow to other points in the upward closure. The exact identity
retains the slack at each visited vertex and the outgoing flow that leaves
the upward closure. Signed local supplies are permitted.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace PrimitiveFlow

/-- No two distinct elements divide one another. -/
def Primitive (A : Finset ℕ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬ i ∣ j

/-- Restrict the positive multiples of a family to the finite vertex set. -/
def upper (E A : Finset ℕ) : Finset ℕ :=
  E.filter (fun n ↦ ∃ i ∈ A, i ∣ n)

theorem mem_upper {E A : Finset ℕ} {n : ℕ} :
    n ∈ upper E A ↔ n ∈ E ∧ ∃ i ∈ A, i ∣ n :=
  Finset.mem_filter

theorem upper_subset (E A : Finset ℕ) : upper E A ⊆ E :=
  fun _ hn ↦ (mem_upper.mp hn).1

theorem subset_upper {E A : Finset ℕ} (hA : A ⊆ E) : A ⊆ upper E A :=
  fun i hi ↦ mem_upper.mpr ⟨hA hi, i, hi, dvd_refl i⟩

/-- Incoming and outgoing transfers summed on the finite vertex set. -/
def incoming (E : Finset ℕ) (f : ℕ → ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ E, f j i

def outgoing (E : Finset ℕ) (f : ℕ → ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ E, f i j

/-- Every edge with nonzero weight follows strict reverse divisibility. -/
def Downward (E : Finset ℕ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ i ∈ E, ∀ j ∈ E, f i j ≠ 0 → j ∣ i ∧ j < i

/-- Every incoming edge into the upward closure starts strictly above
the antichain and remains inside that closure. -/
theorem edge_source {E A : Finset ℕ} (hp : ∀ i ∈ E, 0 < i)
    (hA : Primitive A) {f : ℕ → ℕ → ℝ} (hf : Downward E f)
    {i j : ℕ} (hi : i ∈ E) (hj : j ∈ upper E A) (hne : f i j ≠ 0) :
    i ∈ upper E A \ A := by
  obtain ⟨hjE, a, ha, haj⟩ := mem_upper.mp hj
  obtain ⟨hji, hlt⟩ := hf i hi j hjE hne
  have hai := dvd_trans haj hji
  have hane : a ≠ i := by
    intro he
    subst a
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (hp j hjE) haj)
  exact Finset.mem_sdiff.mpr
    ⟨mem_upper.mpr ⟨hi, a, ha, hai⟩, fun hiA ↦ hA a ha i hiA hane hai⟩

/-- Exact incoming-flow summation on the upward closure. -/
theorem incoming_cut {E A : Finset ℕ} (hp : ∀ i ∈ E, 0 < i)
    (hA : Primitive A) {f : ℕ → ℕ → ℝ} (hf : Downward E f) :
    (∑ j ∈ upper E A, incoming E f j) =
      ∑ i ∈ upper E A \ A, ∑ j ∈ upper E A, f i j := by
  calc
    _ = ∑ j ∈ upper E A, ∑ i ∈ upper E A \ A, f i j := by
      apply Finset.sum_congr rfl
      intro j hj
      unfold incoming
      symm
      apply Finset.sum_subset (Finset.Subset.trans Finset.sdiff_subset (upper_subset E A))
      intro i hi hn
      by_contra hne
      exact hn (edge_source hp hA hf hi hj hne)
    _ = _ := Finset.sum_comm

/-- Flow leaving the upward closure from vertices not on the antichain. -/
def leakage (E A : Finset ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ upper E A \ A, ∑ j ∈ E \ upper E A, f i j

theorem leakage_nonneg (E A : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hn : ∀ i ∈ E, ∀ j ∈ E, 0 ≤ f i j) : 0 ≤ leakage E A f :=
  Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦
    hn i (upper_subset E A (Finset.mem_sdiff.mp hi).1) j (Finset.mem_sdiff.mp hj).1

/-- Supply on the upward closure equals the antichain's demand plus exact
slack on the two disjoint parts of the closure, plus outward leakage.
No sign condition on supplies, demands or transfers is needed for this identity. -/
theorem exact_cut {E A : Finset ℕ} (hp : ∀ i ∈ E, 0 < i)
    (hAE : A ⊆ E) (hA : Primitive A) {f : ℕ → ℕ → ℝ} (hf : Downward E f)
    (s d : ℕ → ℝ) :
    (∑ i ∈ upper E A, s i) =
      (∑ i ∈ A, d i) +
      (∑ i ∈ A, (s i + incoming E f i - d i)) +
      (∑ i ∈ upper E A \ A, (s i + incoming E f i - outgoing E f i)) +
      leakage E A f := by
  have hAU := subset_upper hAE
  have hsplitS := Finset.sum_sdiff (f := s) hAU
  have hsplitI := Finset.sum_sdiff (f := incoming E f) hAU
  have hI := incoming_cut hp hA hf
  have hOut : (∑ i ∈ upper E A \ A, outgoing E f i) =
      (∑ i ∈ upper E A \ A, ∑ j ∈ upper E A, f i j) + leakage E A f := by
    unfold leakage
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [outgoing, ← Finset.sum_sdiff (f := f i) (upper_subset E A), add_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith only [hsplitS, hsplitI, hI, hOut]

/-- A supplied local certificate pays for the demand on the antichain and
a surplus at every multiple in the finite cut, including explicit leakage.
Only the demand condition on antichain vertices and the flow condition
off the antichain are needed. This is not a max-flow-existence theorem. -/
theorem surplus_cut {E A : Finset ℕ} (hp : ∀ i ∈ E, 0 < i)
    (hAE : A ⊆ E) (hA : Primitive A) {f : ℕ → ℕ → ℝ} (hf : Downward E f)
    (s d r : ℕ → ℝ)
    (hd : ∀ i ∈ A, d i + r i ≤ s i + incoming E f i)
    (ho : ∀ i ∈ upper E A \ A, outgoing E f i + r i ≤ s i + incoming E f i) :
    (∑ i ∈ A, d i) + (∑ i ∈ upper E A, r i) + leakage E A f ≤
      ∑ i ∈ upper E A, s i := by
  have h₁ : (∑ i ∈ A, r i) ≤ ∑ i ∈ A, (s i + incoming E f i - d i) :=
    Finset.sum_le_sum fun i hi ↦ by linarith only [hd i hi]
  have h₂ : (∑ i ∈ upper E A \ A, r i) ≤
      ∑ i ∈ upper E A \ A, (s i + incoming E f i - outgoing E f i) :=
    Finset.sum_le_sum fun i hi ↦ by linarith only [ho i hi]
  have he := exact_cut hp hAE hA hf s d
  have hs := Finset.sum_sdiff (f := r) (subset_upper hAE)
  linarith only [h₁, h₂, he, hs]

/-- Nonnegative transfers and a uniform local maximum condition imply the
finite weighted antichain bound with all-multiples surplus. -/
theorem max_surplus_bound {E A : Finset ℕ} (hp : ∀ i ∈ E, 0 < i)
    (hAE : A ⊆ E) (hA : Primitive A) {f : ℕ → ℕ → ℝ} (hf : Downward E f)
    (hn : ∀ i ∈ E, ∀ j ∈ E, 0 ≤ f i j) (s d r : ℕ → ℝ)
    (hlocal : ∀ i ∈ E, max (d i) (outgoing E f i) + r i ≤ s i + incoming E f i) :
    (∑ i ∈ A, d i) + (∑ i ∈ upper E A, r i) ≤ ∑ i ∈ upper E A, s i := by
  have he := surplus_cut hp hAE hA hf s d r
    (fun i hi ↦ (add_le_add (le_max_left _ _) le_rfl).trans (hlocal i (hAE hi)))
    (fun i hi ↦ (add_le_add (le_max_right _ _) le_rfl).trans
      (hlocal i (upper_subset E A (Finset.mem_sdiff.mp hi).1)))
  linarith only [he, leakage_nonneg E A f hn]

end PrimitiveFlow
