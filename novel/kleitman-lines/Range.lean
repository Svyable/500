import E19
namespace EK19.Line
open Kleitman

def size (s : Nat) := 2^(3*s+1) - (18*s*s + 4 - 6*s)
def Valid (s : Nat) (f : List Nat) :=
  f.Nodup ∧ (∀ x ∈ f, x < 2^(3*s+1)) ∧ Free s f

theorem attain (s : Nat) (hs : 1 ≤ s) :
    ∃ f : List Nat, Valid s f ∧ f.length = size s := by
  let m := 3*s-1
  have he : m+1 = 3*s := by omega
  have len : 3*s+1 = m+2 := by omega
  have h := core m s (by omega)
  have c := (counts m).2.2.2.1
  obtain ⟨f,a,b,d,e⟩ := liftFamily h
  refine ⟨f,⟨a,by rw [len];exact b,d⟩,?_⟩
  have eq : 4*C m 3 + (18*s*s+4) = 2^(m+2) + 6*s := by
    rw [Nat.pow_add]
    have t : (m+1)*(m+1) = (3*s)*(3*s) := by rw [he]
    grind
  unfold size
  rw [len,e]
  have pos : 6*s ≤ 18*s*s+4 := by have := Nat.mul_le_mul_left (18*s) hs; omega
  symm
  apply Nat.sub_eq_of_eq_add
  omega

theorem beaten (s : Nat) (lo : 3 ≤ s) (hi : s ≤ 5) :
    ∃ f : List Nat, Valid s f ∧ size s < f.length := by
  obtain ⟨v,ach,eq⟩ := all_lines s (s-1) (by omega) (by omega)
  rw [show 4*s-(s-1)=3*s+1 by omega] at ach
  obtain ⟨f,a,b,c,d⟩ := liftFamily ach
  refine ⟨f,⟨a,b,c⟩,?_⟩
  rw [d]
  have cases : s=3 ∨ s=4 ∨ s=5 := by omega
  rcases cases with rfl|rfl|rfl <;> simp [size] at eq ⊢ <;> omega

#print axioms attain
#print axioms beaten
end EK19.Line
