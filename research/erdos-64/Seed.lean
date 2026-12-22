import Frontier
import Fan
namespace Grow
open Eight
variable {n : Nat} {G : Graph n}

def empty : State := ⟨3,3,0⟩
def hex := link (link (link (link (link (link empty 0 1) 1 2) 2 3) 3 4) 4 5) 5 0

theorem seed (sm : n ≤ 50) (h : Cycle G 6) : ∃ p c, Realizes G hex p c := by
  obtain ⟨p,r,e,d⟩ := h
  have base : Realizes G empty p (p 0).1 := by
    have lt (i) (a : Old empty i) : i < 6 := by
      simp [Old,size,empty] at a;omega
    constructor
    · intro i j a b u
      have hi := lt i a
      have hj := lt j b
      by_cases v : i < j
      · exact False.elim (d i j v hj u)
      by_cases w : j < i
      · exact False.elim (d j i w hi u.symm)
      omega
    · intro i a
      have hi := lt i a
      clear a
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [G.side (e i (by omega)),ih (by omega)]
        unfold colour
        split <;> split <;> first | omega | simp
    · intro i j _ t
      simp [edge,empty] at t
  have a := base.linked sm (i:=0) (j:=1) (by decide) (by decide) (e 0 (by decide))
  have b := a.linked sm (i:=1) (j:=2) (by decide) (by decide) (e 1 (by decide))
  have c := b.linked sm (i:=2) (j:=3) (by decide) (by decide) (e 2 (by decide))
  have f := c.linked sm (i:=3) (j:=4) (by decide) (by decide) (e 3 (by decide))
  have g := f.linked sm (i:=4) (j:=5) (by decide) (by decide) (e 4 (by decide))
  exact ⟨p,_,g.linked sm (i:=5) (j:=0) (by decide) (by decide) (by rw [r];exact e 5 (by decide))⟩

def Exhausted (cap : Nat) := ∃ f t, check cap f hex t = true

theorem bound {cap : Nat} (lim : cap ≤ 50) (done : Exhausted cap)
    (G : Graph n) (hn : 0 < n) (no : Clean G) : 2*(cap+1) ≤ 2*n := by
  apply Classical.byContradiction
  intro bad
  have le : n ≤ cap := by omega
  have six : Cycle G 6 := Classical.byContradiction fun h =>
    absurd (order102 G hn (girth no.four h no.eight) no.sixteen) (by omega)
  obtain ⟨p,c,r⟩ := seed (by omega) six
  obtain ⟨f,t,ok⟩ := done
  exact sound no le lim r f t ok

theorem order102_of_exhaustion (done : Exhausted 50)
    (G : Graph n) (hn : 0 < n) (h4 : ¬ Cycle G 4) (h8 : ¬ Cycle G 8)
    (h16 : ¬ Cycle G 16) : 102 ≤ 2*n :=
  bound (by decide : 50 ≤ 50) done G hn ⟨h4,h8,h16⟩

end Grow
#print axioms Grow.order102_of_exhaustion
