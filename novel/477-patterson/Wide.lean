import Tripod
import Buffer

namespace Patterson
open Rofa Mixed
set_option maxHeartbeats 4000000

private theorem rotateArms {a b c d : Nat} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h : ∃ f, Graceful [c,a,b] f ∧ f (shift c (a+b) d)=0) :
    ∃ f, Graceful [a,b,c] f ∧ f d=0 := by
  apply moveTo (xs:=[a,b]) (ys:=[]) (a:=c) (by simp [ha,hb]) (by simp) hc
  simpa using h

/-- The middle arm need only exceed half the longest, regardless of
the additive gap between its double and the longest arm. -/
theorem wideTripod (a b c : Nat) (hc : 2≤c) (cb : c≤b) (ba : b<a)
    (wide : 4*c+30≤a) (room : a<2*b) : ZeroRotatable [a,b,c] := by
  intro d hd
  simp only [List.sum_cons,List.sum_nil] at hd
  apply rotateArms (by omega) (by omega) (by omega)
  by_cases t : 0<d ∧ d≤a
  · obtain ⟨g,h,z,u⟩ := pathBuffer (L:=c+a) (j:=c+d) hc (by omega) (by omega) (by omega)
    rw [show shift c (a+b) d=c+d by unfold shift; (repeat' split) <;> omega]
    apply tripodFit (by omega) (by omega) (by omega) h _ (by unfold cap; omega)
    simpa only [pos,show ¬c+d≤c by omega,↓reduceIte] using z
  apply rotateArms (by omega) (by omega) (by omega)
  have bound : shift b (c+a) (shift c (a+b) d)≤b+c := by
    unfold shift; (repeat' split) <;> omega
  have hp : pos b (shift b (c+a) (shift c (a+b) d))≤b+c := by
    unfold pos; split <;> omega
  obtain ⟨g,h,z⟩ := position (b+c) _ hp (by omega)
  exact tripodFit (by omega) (by omega) bound h z (by unfold cap; omega)

#print axioms wideTripod
end Patterson
