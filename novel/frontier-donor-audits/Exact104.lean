import Proof104

open Filter
open scoped EuclideanGeometry

namespace SvyableAudit104

/-- The exact pinned Formal Conjectures definition is used, not a replacement count. -/
theorem exact_statement :
    (fun n : ℕ => (Erdos104.maxUnitCircleCount n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) :=
  Erdos104.solution

end SvyableAudit104

#print axioms Erdos104.solution
#print axioms OMA.solution
#print axioms SvyableAudit104.exact_statement
