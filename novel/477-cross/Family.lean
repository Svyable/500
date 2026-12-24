import Target
import PivotBase
namespace Cross
open Clock
-- In outward order from R1 after the two initial spokes.
def row : Nat → List E
| 0 | 1 => []
| 2 => [(0,1),(0,2),(2,1),(2,4),(1,4),(1,3)]
| 3 => [(0,1),(0,2),(2,1),(2,3),(1,3),(1,5),(3,5),(3,4)]
| k+4 => row (k+2) ++ [(k+4,k+3),(k+4,k+6),(k+3,k+6),(k+3,k+5)]

def Stair : Prop := ∀ (odd : Bool) k, 2 ≤ k → Trace k (k+2) (row k) ∧
  ∀ c q es, History c q es →
    let n := q+k+(k+2)
    let base := Pivot.orient n (!odd) (expand q k es (row k))
    let x := if odd then q+k+1 else n-(q+k+1)
    let b := if odd then 2*k+3 else 2*k+2
    let out := Pivot.pivot n b base
    ∃ d, History d n base ∧ Pivot.rank n (b+1) x = n+1 ∧
      History (d+(b+1)) (n+(b+1)) out ∧
      (out.map wt).Perm (List.range' 1 (n+(b+1)))
end Cross
