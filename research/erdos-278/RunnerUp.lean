/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-! The finite order step in the Erdős #278 runner-up argument.
The arithmetic adapter (classifying CRT overlap masks and evaluating their
singleton loss) is separate. The concrete fixture below uses actual residues. -/

namespace Erdos278.RunnerUp

/-- Both scores occur, and all scores other than the maximum are at most the second. -/
def IsRunnerUp {A : Type*} (value : A → ℕ) (best second : ℕ) : Prop :=
  second < best ∧ (∃ a, value a = best) ∧ (∃ a, value a = second) ∧
    ∀ a, value a ≤ best ∧ (value a ≠ best → value a ≤ second)

/-- A nonempty mask contains an edge, so the best singleton dominates it.
Only the empty mask and singleton masks need to be realized. -/
theorem runner_up_of_masks {A E : Type*} [DecidableEq E]
    (edges : Finset E) (hne : edges.Nonempty) (mask : A → Finset E)
    (hmask : ∀ a, mask a ⊆ edges) (score : Finset E → ℕ)
    (hanti : ∀ ⦃s t⦄, s ⊆ t → t ⊆ edges → score t ≤ score s)
    (hempty : ∃ a, mask a = ∅) (hsingle : ∀ e ∈ edges, ∃ a, mask a = {e})
    (hstrict : ∀ e ∈ edges, score {e} < score ∅) :
    ∃ e ∈ edges, IsRunnerUp (fun a => score (mask a)) (score ∅) (score {e}) := by
  classical
  obtain ⟨e, he, hmax⟩ := Finset.exists_max_image edges (fun e => score {e}) hne
  obtain ⟨a₀, ha₀⟩ := hempty
  obtain ⟨a₁, ha₁⟩ := hsingle e he
  refine ⟨e, he, hstrict e he, ⟨a₀, congrArg score ha₀⟩, ⟨a₁, congrArg score ha₁⟩, ?_⟩
  intro a
  refine ⟨hanti (Finset.empty_subset _) (hmask a), ?_⟩
  intro h
  have hn : (mask a).Nonempty := by
    by_contra hn
    exact h (congrArg score (Finset.not_nonempty_iff_eq_empty.mp hn))
  obtain ⟨f, hf⟩ := hn
  exact (hanti (Finset.singleton_subset_iff.mpr hf) (hmask a)).trans
    (hmax f (hmask a hf))

/-- When each singleton's loss is known, the minimum loss is the exact gap. -/
theorem gap_of_singleton_losses {A E : Type*} [DecidableEq E]
    (edges : Finset E) (hne : edges.Nonempty) (mask : A → Finset E)
    (hmask : ∀ a, mask a ⊆ edges) (score : Finset E → ℕ)
    (hanti : ∀ ⦃s t⦄, s ⊆ t → t ⊆ edges → score t ≤ score s)
    (hempty : ∃ a, mask a = ∅) (hsingle : ∀ e ∈ edges, ∃ a, mask a = {e})
    (loss : E → ℕ) (hpos : ∀ e ∈ edges, 0 < loss e)
    (hloss : ∀ e ∈ edges, score {e} + loss e = score ∅) :
    ∃ e ∈ edges, (∀ f ∈ edges, loss e ≤ loss f) ∧
      IsRunnerUp (fun a => score (mask a)) (score ∅) (score ∅ - loss e) := by
  classical
  obtain ⟨e, he, hmin⟩ := Finset.exists_min_image edges loss hne
  obtain ⟨a₀, ha₀⟩ := hempty
  obtain ⟨a₁, ha₁⟩ := hsingle e he
  have heq := hloss e he
  have hep := hpos e he
  refine ⟨e, he, hmin, by omega, ⟨a₀, congrArg score ha₀⟩, ⟨a₁, by
      change score (mask a₁) = _
      rw [ha₁]
      omega⟩, ?_⟩
  intro a
  refine ⟨hanti (Finset.empty_subset _) (hmask a), ?_⟩
  intro h
  have hn : (mask a).Nonempty := by
    by_contra hn
    exact h (congrArg score (Finset.not_nonempty_iff_eq_empty.mp hn))
  obtain ⟨f, hf⟩ := hn
  have hf' := hmask a hf
  have hle := hanti (Finset.singleton_subset_iff.mpr hf) (hmask a)
  have hfe := hloss f hf'
  have hfm := hmin f hf'
  change score (mask a) ≤ score ∅ - loss e
  omega

/-- One actual 36-point period, not a synthetic overlap mask. -/
def cover469 (a b c : ℕ) : ℕ :=
  ((List.range 36).filter fun x => decide (x % 4 = a ∨ x % 6 = b ∨ x % 9 = c)).length

def counts469 : List ℕ :=
  (List.range 4).flatMap fun a =>
    (List.range 6).flatMap fun b =>
      (List.range 9).map fun c => cover469 a b c

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem spectrum469 :
    (counts469.filter (· == 14)).length = 36 ∧
    (counts469.filter (· == 15)).length = 72 ∧
    (counts469.filter (· == 16)).length = 36 ∧
    (counts469.filter (· == 18)).length = 72 ∧
    counts469.length = 216 ∧
    counts469.all (fun n => n == 14 || n == 15 || n == 16 || n == 18) = true := by
  decide +kernel

#print axioms runner_up_of_masks
#print axioms gap_of_singleton_losses
#print axioms spectrum469

end Erdos278.RunnerUp
