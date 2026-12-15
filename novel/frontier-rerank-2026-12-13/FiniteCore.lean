import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

namespace FrontierRerank

/-- Exact scalar feasibility only; not a composed exponential-rate theorem. -/
theorem retuning_margins :
    let L : ℚ := 524
    let t : ℚ := 631 / 500000000
    let delta : ℚ := 1 / 800000000
    let beta : ℚ := 124696 / 238521
    let u := 2*L*t
    let v := 4*L*t
    let w := 2*t + v/2 + v^2/8
    delta < t/2 ∧ u < 1/2 ∧ w < 1/2 ∧
    3*delta < ((1/4 - 242/1000 - u/8)*L - 41/10)*t ∧
    2*delta < 2*beta*t/L - t^2 - t^4/2 ∧
    2*delta < beta*t - v^2/16 - w^2/8 := by
  norm_num

theorem beta_identity :
    (124696 / 238521 : ℚ) = 2 * (11/43 + (11/43)^3/3) := by
  norm_num

/-- The two long alternating paths violate admissibility modulo five. -/
theorem six_gap_two :
    ∀ a r : Fin 5, r.val ∈
      ([0,2,6,8,12,14] : List Nat).map (fun b => (a.val+b)%5) := by
  intro a r
  fin_cases a <;> fin_cases r <;> decide

theorem seven_gap_four :
    ∀ a r : Fin 5, r.val ∈
      ([0,4,6,10,12,16,18] : List Nat).map (fun b => (a.val+b)%5) := by
  intro a r
  fin_cases a <;> fin_cases r <;> decide

/-- If the graph is an alternating path starting with gap two, it has
at most five vertices; starting with gap four it has at most six. -/
theorem path_weight_two (v e2 e4 : ℕ)
    (h : 1 ≤ v ∧ v ≤ 5) (he : e2+e4+1=v)
    (ha : e2=e4 ∨ e2=e4+1) : 3*e2+2*e4 ≤ 2*v := by
  omega

theorem path_weight_four (v e2 e4 : ℕ)
    (h : 1 ≤ v ∧ v ≤ 6) (he : e2+e4+1=v)
    (ha : e4=e2 ∨ e4=e2+1) : 3*e2+2*e4 ≤ 2*v := by
  omega

theorem simultaneous_bound (k e2 e4 : ℕ) (h : 3*e2+2*e4 ≤ 2*k) :
    min e2 e4 ≤ 2*k/5 := by
  have h2 := Nat.min_le_left e2 e4
  have h4 := Nat.min_le_right e2 e4
  omega

end FrontierRerank

#print axioms FrontierRerank.retuning_margins
#print axioms FrontierRerank.beta_identity
#print axioms FrontierRerank.six_gap_two
#print axioms FrontierRerank.seven_gap_four
#print axioms FrontierRerank.path_weight_two
#print axioms FrontierRerank.path_weight_four
#print axioms FrontierRerank.simultaneous_bound
