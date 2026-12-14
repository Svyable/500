import E19
import Upper25
namespace EK19.Big

def Admissible25 (f : List Nat) : Prop :=
  f.Nodup ∧ (∀ x ∈ f, x < 2^25) ∧ Free 8 f

theorem lower25 : Kleitman.Achievable 25 8 33553324 := by
  have h := Kleitman.core 23 8 (by decide)
  have c := (Kleitman.counts 23).2.2.2.1
  have ar (x : Nat) (hx : 6*x+6+3*23+3*23*23 = 6*2^23) : 4*x = 33553324 := by omega
  rw [ar _ c] at h
  exact h

theorem e25 :
    (∀ f : List Nat, Admissible25 f → f.length ≤ 33553324) ∧
    (∃ f : List Nat, Admissible25 f ∧ f.length = 33553324) := by
  constructor
  · exact fun f h => upper25 f h.1 h.2.1 h.2.2
  · obtain ⟨f,a,b,c,d⟩ := liftFamily lower25
    exact ⟨f,⟨a,b,c⟩,d⟩

#print axioms lower25
#print axioms e25
end EK19.Big
