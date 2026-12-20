module

public import Spider.Reserve

@[expose] public section

namespace Patterson
open Mixed Rofa
set_option maxHeartbeats 3000000

private def middle : Seq := fun i => [4,3,1,2,3,5,6,4,5,1,0,0,2][i]?.getD 0

theorem fourRescue {p k : Nat} (fit : p≤capacity (2*p+k)) :
    ∃ f, Graceful (8::Legs 4 p k 4) f ∧ f 10=0 :=
  pairPath (g:=middle) (by decide) fit (by decide)
    (cert (by decide +kernel)) (by decide) (by decide)

private def firstFour : Seq := fun i => [1,1,0,0,3,2,2][i]?.getD 0
private def secondFour : Seq := fun i => [1,0,0,2,3,1,2][i]?.getD 0

theorem tinyLong {n p k d : Nat} (hn : 0<n) (small : n≤2)
    (fit : p≤capacity (2*p+k)) (pd : 0<d) (hd : d≤2*n) :
    ∃ f, Graceful (2*n::Legs n p k n) f ∧ f d=0 := by
  have cases : n=1 ∨ n=2 := by omega
  rcases cases with rfl|rfl
  · apply pairPath (by decide) fit (by omega) (simple _)
    · unfold wale pos; split <;> omega
    · decide
  by_cases l : d≤2
  · have cases : d=1 ∨ d=2 := by omega
    rcases cases with rfl|rfl
    · exact pairPath (g:=firstFour) (by decide) fit (by decide)
        (cert (by decide +kernel)) (by decide) (by decide)
    · exact pairPath (g:=secondFour) (by decide) fit (by decide)
        (cert (by decide +kernel)) (by decide) (by decide)
  apply pairPath (by decide) fit (by omega) (simple _)
  · unfold wale pos; split <;> omega
  · decide
