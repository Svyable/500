/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license.
-/
module
public import GreedyCutBridge

@[expose] public noncomputable section

open scoped BigOperators

namespace PrimitiveFlow.Examples

/-- A signed-supply certificate with a nonzero outgoing cut edge. -/
def vertices : Finset ℕ := {2,3,4,6}
def stop : Finset ℕ := {2}
def transfer (i j : ℕ) : ℝ :=
  if i = 6 ∧ j = 2 then 2 else if (i = 6 ∧ j = 3) ∨ (i = 4 ∧ j = 2) then 1 else 0
def supply (i : ℕ) : ℝ := if i = 2 then -1 else if i = 4 then 2 else if i = 6 then 4 else 0
def demand (i : ℕ) : ℝ := if i = 2 then 1 else 0

theorem cut_vertices : upper vertices stop = {2,4,6} := by decide

theorem demo_downward : Downward vertices transfer := by
  intro i hi j hj h
  simp only [vertices, Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl <;> norm_num [transfer] at h <;> decide

theorem demo_nonnegative : ∀ i ∈ vertices, ∀ j ∈ vertices, 0 ≤ transfer i j := by
  intro i _ j _
  unfold transfer
  split_ifs <;> norm_num

theorem demo_local : ∀ i ∈ vertices,
    max (demand i) (outgoing vertices transfer i) + 1 ≤ supply i + incoming vertices transfer i := by
  intro i hi
  simp only [vertices, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl <;>
    norm_num [vertices, supply, demand, outgoing, incoming, transfer,
      Finset.sum_insert, Finset.sum_singleton]

/-- Exact equality: demand 1, surplus 3, leakage 1, signed supply 5. -/
theorem demo_exact :
    (∑ i ∈ stop, demand i) + (∑ _i ∈ upper vertices stop, (1 : ℝ)) +
      leakage vertices stop transfer = ∑ i ∈ upper vertices stop, supply i := by
  rw [cut_vertices]
  have hdiff : vertices \ ({2,4,6} : Finset ℕ) = {3} := by decide
  have hdiff' : ({2,4,6} : Finset ℕ) \ stop = {4,6} := by decide
  rw [leakage, cut_vertices, hdiff, hdiff']
  norm_num [stop, supply, demand, transfer, Finset.sum_insert, Finset.sum_singleton]

theorem demo_bound :
    (∑ i ∈ stop, demand i) + (∑ _i ∈ upper vertices stop, (1 : ℝ)) ≤
      ∑ i ∈ upper vertices stop, supply i := by
  apply max_surplus_bound (E := vertices) (A := stop) (f := transfer)
  · intro i hi
    simp only [vertices, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  · decide
  · simp [Primitive, stop]
  · exact demo_downward
  · exact demo_nonnegative
  · exact demo_local

/-- Load-bearing primitive assumption: the chain 4 → 2 pays each local
maximum, yet selecting both endpoints attempts to spend the same unit twice. -/
def badVertices : Finset ℕ := {2,4}
def badTransfer (i j : ℕ) : ℝ := if i = 4 ∧ j = 2 then 1 else 0
def badSupply (i : ℕ) : ℝ := if i = 4 then 1 else 0

theorem bad_downward : Downward badVertices badTransfer := by
  intro i hi j hj h
  simp only [badVertices, Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    norm_num [badTransfer] at h <;> decide

theorem bad_local : ∀ i ∈ badVertices,
    max (1 : ℝ) (outgoing badVertices badTransfer i) ≤
      badSupply i + incoming badVertices badTransfer i := by
  intro i hi
  simp only [badVertices, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;>
    norm_num [badVertices, outgoing, incoming, badTransfer, badSupply,
      Finset.sum_insert, Finset.sum_singleton]

theorem bad_antichain_bound :
    ¬ Primitive badVertices ∧
      (∑ i ∈ upper badVertices badVertices, badSupply i) <
      ∑ _i ∈ badVertices, (1 : ℝ) := by
  constructor
  · intro h
    exact h 2 (by decide) 4 (by decide) (by decide) (by decide)
  · rw [show upper badVertices badVertices = badVertices by decide]
    norm_num [badVertices, badSupply, Finset.sum_insert, Finset.sum_singleton]

end PrimitiveFlow.Examples
