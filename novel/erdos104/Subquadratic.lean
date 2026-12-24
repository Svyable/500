import Bounds
import Proofs.Erdos104

/-!
Transfer ThVerg's unrestricted result to the general position maximum.
The elementary finite bound in Bounds ensures the natural supremum on the
unrestricted side really bounds each configuration.
-/
open Filter
namespace Erdos104

theorem gp_subquadratic :
    (fun n : ℕ ↦ (gpMax n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  have h : (fun n : ℕ ↦ (maxUnitCircleCount n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := OMA.solution
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [h.bound hε] with n hn
  refine le_trans ?_ hn
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast gp_le n

end Erdos104
#print axioms Erdos104.gp_subquadratic
