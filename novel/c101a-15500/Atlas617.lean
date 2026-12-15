module
public import Bound

public section
namespace Balanced15500

/-- The Erdős–Gyárfás conclusion in the formulation of Formal Conjectures
#617, for every r at least 15,500. The values assigned to loops are irrelevant. -/
theorem erdos_617_ge_15500 (r : ℕ) (hr : r ≥ 15500)
    {V : Type} [Fintype V] [DecidableEq V] (hV : Fintype.card V = r^2 + 1)
    (coloring : Sym2 V → Fin r) :
    ∃ (S : Finset V) (k : Fin r), S.card = r + 1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k := by
  obtain ⟨S, k, hS, off⟩ := missing hr hV (fun e => coloring e.val)
  exact ⟨S, k, hS, fun u hu v hv hne => off u hu v hv hne⟩

#print axioms CaseA.Model.deficit_fifth
#print axioms CaseA.seed_exists
#print axioms Balanced15500.missing
#print axioms Balanced15500.colors
#print axioms Balanced15500.cutoff
#print axioms Balanced15500.erdos_617_ge_15500
end Balanced15500
