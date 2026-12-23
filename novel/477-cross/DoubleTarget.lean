import PivotBase
namespace Cross
open Clock Pivot
def Graft (q : Nat) (es : List E) (x d h : Nat) (out : List E) : Prop :=
  h / 2 = d ∧ ∃ t : Bool,
    rank q (h+1) (if t then q-x else x) = q+1 ∧
    out = pivot q h (orient q t es)

-- Reserve the next spine vertex first, then grow the earlier arm from zero.
def Double : Prop := ∀ c q es r h b, History c q es → h/2 = (r+1)/2 → b/2 = h →
  let n := q+1+r
  let pre := walk (q+1) r ((0,q+1)::es)
  let y := rank (q+1) r (q+1)
  ∃ m v j out,
    Graft n pre y ((r+1)/2) h v ∧ History m (n+(h+1)) v ∧
    Graft (n+(h+1)) v (n+1) h b out ∧
    History j (n+(h+1)+(b+1)) out ∧
    (out.map wt).Perm (List.range' 1 (n+(h+1)+(b+1)))
end Cross
