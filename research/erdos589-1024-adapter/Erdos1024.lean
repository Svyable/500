/-
The answer and statement below are from google-deepmind/formal-conjectures
at 51d7a0b5e7a2eb5d4bfdccd1d7600adb05382079, Erdős problem 1024.
Copyright 2026 The Formal Conjectures Authors. Apache-2.0.
-/
module

public import Erdos1024Lower
public import Erdos1024Upper

@[expose] public section

namespace Erdos1024

open Filter Asymptotics

noncomputable def erdos_1024.answer : ℕ → ℝ := fun n : ℕ ↦ Real.sqrt (n * Real.log n)

/-- Phelps–Rödl, 1986. The minimum independence number of a linear
three-uniform hypergraph on n vertices has order √(n log n). -/
theorem erdos_1024 :
    (fun n ↦ (Hypergraph.linearIndependenceNumber n : ℝ)) =Θ[atTop]
    erdos_1024.answer := by
  apply Erdos589Adapter.erdos_1024_iff.mpr
  exact ⟨32, eventually_atTop.mpr ⟨3, fun _ hn => Erdos589Adapter.small_independence hn⟩⟩

#print axioms erdos_1024

end Erdos1024
