module

public import Freeze

@[expose] public section
namespace Branching
open ThreeMarks Finset Equiv Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

/-- Freeze one more row. The vector at slot j can be specified independently
of its label r j, which permits polarization even over a small field. -/
def layer (s : Finset I) (B : I → Matrix I I K) (p : Board I) (l : I)
    (r : Perm I) (v : I → I → K) : Cells I K := fun i j =>
  if i = l then Matrix.of fun t x => if t = r j then v j x else 0
  else if i ∈ s then lock (B i) (p i j) else 1

end Branching
