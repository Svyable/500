import Solution

open Filter SimpleGraph

theorem audit571 :
    ∀ α : ℚ, 1 ≤ α → α < 2 →
      ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) :=
  Erdos571.erdos_571

#print axioms audit571
#print axioms Erdos571.erdos_571
#print axioms UniversalHubModels.transform
#print axioms UniversalHubModels.all_models
#print axioms RootedUpperModels.realization
