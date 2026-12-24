/-
Axiom and interface audit of SpringSense's finite Erdős 751 proof.

Donor (not vendored here; CI clones it at a fixed commit):
  https://github.com/SpringSense-Innovation-Institute/ai-for-math-lean
  commit ae3ead960a494cf81b28541c477e50997cb03999
  erdos-problems/erdos751 (Lean v4.23.0, Mathlib v4.23.0)
  author of the commit: scp020; formalized with ChatGPT (per FC docstring).
  Mathematics: Bondy and Vince, "Cycles in a graph whose lengths differ by one or two" (1998).

This file only checks the donor: it prints the transitive axioms of every declaration
that Erdős 751 would consume, restates the consumed theorem in formal-conjectures
vocabulary (`cycleLengths`, copied verbatim from FormalConjecturesForMathlib), and checks
the one cycle clause the infinite composition needs: cycles of a subgraph are cycles of
the whole graph. It does not prove de Bruijn–Erdős and does not compose anything.
-/
import Erdos751

open Classical

namespace SpringSenseAudit

/-- Verbatim copy of `SimpleGraph.cycleLengths` from formal-conjectures
(`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Circumference.lean`). -/
def cycleLengths {α : Type*} (G : SimpleGraph α) : Set ℕ :=
  {m | ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

/-- A SpringSense `BV.Cycle` has a length in FC's `cycleLengths`. -/
theorem bvCycle_length_mem {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : Erdos751.BV.Cycle (G := G)) :
    Erdos751.BV.Cycle.length (G := G) C ∈ cycleLengths G :=
  ⟨C.base, C.walk, C.isCycle, rfl⟩

/-- Conversely every FC cycle length is the length of a SpringSense `BV.Cycle`
(Mathlib's `IsCycle` already forces length at least three), so the two vocabularies
name exactly the same set of lengths. -/
theorem exists_bvCycle_of_mem {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hm : m ∈ cycleLengths G) :
    ∃ C : Erdos751.BV.Cycle (G := G), Erdos751.BV.Cycle.length (G := G) C = m := by
  obtain ⟨a, w, hw, rfl⟩ := hm
  exact ⟨⟨a, w, hw, hw.three_le_length⟩, rfl⟩

/-- `erdos_751.variants.finite` of formal-conjectures, statement copied verbatim,
proved from SpringSense's `Erdos751.Main.erdos_751_strong`. -/
theorem erdos_751_variants_finite {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : (4 : ℕ∞) ≤ G.chromaticNumber) :
    ∃ m ∈ cycleLengths G, ∃ m' ∈ cycleLengths G, m < m' ∧ m' ≤ m + 2 := by
  classical
  obtain ⟨C1, C2, h⟩ := Erdos751.Main.erdos_751_strong G hG
  have h1 := bvCycle_length_mem C1
  have h2 := bvCycle_length_mem C2
  generalize Erdos751.BV.Cycle.length (G := G) C1 = a at h h1
  generalize Erdos751.BV.Cycle.length (G := G) C2 = b at h h2
  simp only [Nat.dist] at h
  rcases Nat.lt_or_gt_of_ne (show a ≠ b by omega) with hab | hab
  · exact ⟨a, h1, b, h2, hab, by omega⟩
  · exact ⟨b, h2, a, h1, hab, by omega⟩

/-- The cycle clause the de Bruijn–Erdős join needs, in the only direction it needs:
an injective graph homomorphism carries cycles to cycles of the same length. -/
theorem cycleLengths_subset_of_injective {V W : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} (f : H →g G) (hf : Function.Injective f) :
    cycleLengths H ⊆ cycleLengths G := by
  rintro m ⟨a, w, hw, rfl⟩
  exact ⟨f a, w.map f, hw.map hf, by simp⟩

/-- Specialisation to subgraphs: every cycle length of a subgraph is one of `G`. -/
theorem cycleLengths_subgraph_subset {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) :
    cycleLengths H.coe ⊆ cycleLengths G :=
  cycleLengths_subset_of_injective H.hom (fun _ _ h => Subtype.ext h)

end SpringSenseAudit

#print axioms Erdos751.Main.erdos_751_strong
#print axioms Erdos751.Main.lift_cycle_from_induce_preserve_length
#print axioms Erdos751.BV.exists_two_cycles_length_dist_1_or_2
#print axioms Erdos751.Critical.exists_witness_of_chromaticNumber_ge_4
#print axioms SpringSenseAudit.bvCycle_length_mem
#print axioms SpringSenseAudit.exists_bvCycle_of_mem
#print axioms SpringSenseAudit.erdos_751_variants_finite
#print axioms SpringSenseAudit.cycleLengths_subset_of_injective
#print axioms SpringSenseAudit.cycleLengths_subgraph_subset
