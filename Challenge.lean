module
public import Mathlib
@[expose] public section

/-! FC #80 exact quarter-density specializations. The definitions below are
copied from Formal Conjectures at 2413e93dbd558c851e41a1e31b7f39c20568e909,
Apache-2.0, and the utility trianglesContaining from its Clique extension. -/
namespace SimpleGraph
open scoped Classical in
/-- FC utility: the 3-cliques containing the unordered edge. -/
noncomputable def trianglesContaining {α : Type*} [Fintype α] (G : SimpleGraph α)
    (uv : Sym2 α) : Finset (Finset α) :=
  (G.cliqueFinset 3).filter (fun t ↦ uv.toFinset ⊆ t)
end SimpleGraph

open Finset SimpleGraph
namespace Erdos80

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

noncomputable def bookNumber : ℕ :=
  G.edgeFinset.sup fun e => #(G.trianglesContaining e)

def EveryEdgeInTriangle : Prop :=
  ∀ e ∈ G.edgeFinset, (G.trianglesContaining e).Nonempty

def Admissible (c : ℝ) {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  c * (n : ℝ) ^ 2 ≤ #G.edgeFinset ∧ EveryEdgeInTriangle G

open Classical in
noncomputable def f (c : ℝ) (n : ℕ) : ℕ :=
  sInf {m | ∃ G : SimpleGraph (Fin n), Admissible c G ∧ bookNumber G = m}

end Erdos80

namespace Erdos80
/-- Exact quarter-density values in the triangle-covered model of FC #80.
The infinite residue family is for k≥1 only; 5, 11 and 17 are separate exact orders. -/
theorem quarter_exact :
    (∀ k : ℕ, 0 < k → f (1/4) (12*k+4) = 2*k+1) ∧
    f (1/4) 5 = 2 ∧ f (1/4) 11 = 3 ∧ f (1/4) 17 = 4 := by
  sorry
end Erdos80
