import Proof104

open Filter
open scoped Asymptotics

-- The definitions come from the actual pinned Formal Conjectures import.
theorem audit104 :
    (fun n : ℕ => (Erdos104.maxUnitCircleCount n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) :=
  Erdos104.solution

theorem audit104OMA :
    (fun n : ℕ => (Erdos104.maxUnitCircleCount n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) :=
  OMA.solution

#print axioms audit104
#print axioms audit104OMA
#print axioms Erdos104.solution
#print axioms OMA.solution
#print axioms Erdos104.candidate104
