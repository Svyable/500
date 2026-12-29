/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license.
-/
module
public import PrimitiveCut
public import GreedyScan
public import PrimeCapacity

/-!
# The precise bridge to the native finite greedy model of Erdős 460

The primitive objects are the nonunit translated integers, not the shifted
offsets. Existing pure-prime deadlines select actual owners in this family.
A weighted upper-closure certificate can charge native proper reciprocal
weight only if its local demand uses the actual translated objective.
Neither a certificate uniform in n nor a lower divergence estimate is proved.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace PrimitiveFlow

theorem coprime_nonunit_antichain {A : Finset ℕ}
    (h : (A : Set ℕ).Pairwise Nat.Coprime) :
    Primitive (A.filter (fun i ↦ 1 < i)) := by
  intro i hi j hj hne hij
  obtain ⟨hiA, hi1⟩ := Finset.mem_filter.mp hi
  have hjA := (Finset.mem_filter.mp hj).1
  have hc := h hiA hjA hne
  have hd : i ∣ Nat.gcd i j := Nat.dvd_gcd (dvd_refl _) hij
  change Nat.gcd i j = 1 at hc
  rw [hc] at hd
  exact (ne_of_gt hi1) (Nat.dvd_one.mp hd)

/-- A pure-prime deadline produces an actual owner in the primitive
nonunit selection. The owner is not an offset or an arbitrary divisor. -/
theorem owner_antichain_deadline {b : Bool} {n p t : ℕ} {A : Finset ℕ}
    (hG : Erdos460.Greedy b n A) (hp : p.Prime)
    (ht : Erdos460.PrimeCapacity.PureWitness n p t)
    (hinit : b = true → ¬ p ∣ n) :
    Primitive (A.filter (fun i ↦ 1 < i)) ∧
      ∃ m ∈ A.filter (fun i ↦ 1 < i), p ∣ m ∧ t ≤ m := by
  refine ⟨coprime_nonunit_antichain hG.1.2, ?_⟩
  obtain ⟨m, hm, hdiv, htime⟩ := Erdos460.PrimeCapacity.owner_before_witness hG ht hinit
  have hpos : 0 < m := (Finset.mem_Ico.mp (hG.1.1 hm)).1
  have hle := Nat.le_of_dvd hpos hdiv
  refine ⟨m, Finset.mem_filter.mpr ⟨hm, ?_⟩, hdiv, htime⟩
  exact lt_of_lt_of_le hp.one_lt hle

/-- Removing the native rough subset also removes the exceptional unit. -/
theorem proper_primitive {n : ℕ} {A : Finset ℕ} (hA : Erdos460.Admissible n A) :
    Primitive (A \ Erdos460.roughSet n) := by
  classical
  intro i hi j hj hne hij
  have hiA := (Finset.mem_sdiff.mp hi).1
  have hjA := (Finset.mem_sdiff.mp hj).1
  have hc := hA.2 hiA hjA hne
  have hd : i ∣ Nat.gcd i j := Nat.dvd_gcd (dvd_refl _) hij
  change Nat.gcd i j = 1 at hc
  rw [hc] at hd
  have he := Nat.dvd_one.mp hd
  subst i
  have hr : 1 ∈ Erdos460.roughSet n := by
    unfold Erdos460.roughSet
    exact Finset.mem_filter.mpr ⟨hA.1 hiA, Or.inl rfl⟩
  exact (Finset.mem_sdiff.mp hi).2 hr

/-- A local certificate for the actual shifted reciprocal weight pays the
native proper contribution and the surplus over its upward closure.
This is a conditional bound: the local supply and transfer data must be given. -/
theorem greedy_proper_weight_surplus {b : Bool} {n : ℕ} {A E : Finset ℕ}
    (hG : Erdos460.Greedy b n A) (hp : ∀ i ∈ E, 0 < i)
    (hAE : A \ Erdos460.roughSet n ⊆ E) {f : ℕ → ℕ → ℝ}
    (hf : Downward E f) (hn : ∀ i ∈ E, ∀ j ∈ E, 0 ≤ f i j)
    (s r : ℕ → ℝ)
    (hlocal : ∀ i ∈ E,
      max (1 / ((n - i : ℕ) : ℝ)) (outgoing E f i) + r i ≤ s i + incoming E f i) :
    Erdos460.properWeight n A + (∑ i ∈ upper E (A \ Erdos460.roughSet n), r i) ≤
      ∑ i ∈ upper E (A \ Erdos460.roughSet n), s i := by
  exact max_surplus_bound hp hAE (proper_primitive hG.1) hf hn s
    (fun i ↦ 1 / ((n - i : ℕ) : ℝ)) r hlocal

/-- An actual anchored greedy scan gives two selected nonunit offsets
which are comparable under divisibility. -/
theorem shifted_offsets_fail :
    ¬ Primitive ((Erdos460.scan true 9 (9-1)).image (fun m ↦ 9-m)) := by
  intro h
  have h7 : 7 ∈ Erdos460.scan true 9 (9-1) := by decide
  have h5 : 5 ∈ Erdos460.scan true 9 (9-1) := by decide
  have h2 : 2 ∈ (Erdos460.scan true 9 (9-1)).image (fun m ↦ 9-m) :=
    Finset.mem_image.mpr ⟨7, h7, by decide⟩
  have h4 : 4 ∈ (Erdos460.scan true 9 (9-1)).image (fun m ↦ 9-m) :=
    Finset.mem_image.mpr ⟨5, h5, by decide⟩
  exact h 2 h2 4 h4 (by decide) (by decide)

/-- Even the unpruned translated selection cannot be primitive because of 1. -/
theorem raw_translates_fail : ¬ Primitive (Erdos460.scan true 9 (9-1)) := by
  intro h
  exact h 1 (by decide) 7 (by decide) (by decide) (by decide)

end PrimitiveFlow
