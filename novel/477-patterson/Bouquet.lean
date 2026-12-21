import Branch
import Mirror
namespace Patterson.Mirror
open Rofa
set_option maxHeartbeats 2000000

-- Each pair uses the same rooted shape twice. In each copy the center
-- has residue 0, the root 2*h, Y has h, and Z has 1 or h-1.
def twins (h : Nat) : Tile (2*h+1) := fun d =>
  let w := d.val+1
  if hw : w≤2*h then
    if w=1 then (⟨h-1,by omega⟩,⟨h,by omega⟩)
    else if w=h then (⟨h,by omega⟩,⟨2*h,by omega⟩)
    else (⟨0,by omega⟩,⟨w,by omega⟩)
  else
    let v := w-2*h
    if v=h-1 then (⟨h,by omega⟩,⟨1,by omega⟩)
    else if v=h then (⟨2*h,by omega⟩,⟨h,by omega⟩)
    else (⟨v,by omega⟩,⟨0,by omega⟩)

theorem twinBalance (h : Nat) (hh : 3≤h) : Balanced (twins h) := by
  have signed (d : Fin (2*(2*h+1-1))) :
      let a := (twins h d).1.val
      let b := (twins h d).2.val
      (d.val+1≤2*h ∧ b=a+(d.val+1)) ∨
      (2*h<d.val+1 ∧ a+2*h=b+(d.val+1)) := by
    simp only [twins]
    (repeat' split) <;> simp only <;> omega
  constructor
  · intro d e
    have := signed d
    rw [e] at this
    omega
  · intro d e eq
    have a := signed d
    have b := signed e
    apply Fin.ext
    omega

theorem rescue (r k : Nat) :
    ¬ Rooted (12*r+10) ∧ Graceful (k:=k) (fun _ => twins (6*r+5)) := by
  constructor
  · rw [localCriterion _ (by omega)]
    omega
  · exact (criterion _ (by omega)).2 (fun _ => twinBalance _ (by omega))

#print axioms localCriterion
#print axioms rescue

end Patterson.Mirror
