import Solution

open Filter SimpleGraph

namespace SvyableAudit571

/-- Exact FrontierMath / Bloom statement, one finite graph for each rational exponent. -/
theorem exact_statement :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) :=
  Erdos571.erdos_571

/-- The reusable parameter-level interface of the donor construction. -/
theorem rooted_model_exists (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    Nonempty (RootedUpperModels.Model a b) :=
  UniversalHubModels.all_models b a ha hab

end SvyableAudit571

#print axioms Erdos571.erdos_571
#print axioms SvyableAudit571.exact_statement
#print axioms SvyableAudit571.rooted_model_exists
