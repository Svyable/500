import Ryser
open Ryser

example (n : Nat) (L : Square n) (h : n % 2 = 1) (hl : Latin L)
    (p : Fin n → Fin n) (hp : ((List.finRange n).map p).Perm (List.finRange n))
    (hb : ∀ s, ∃ c : Fin n → Bool, ∀ i j, L i (p j) = s → i ≠ j → c j = !c i) :
    ∃ cs, Transversal L cs := ⟨_, odd_reordered L h hl p hp hb⟩

example : Latin seven ∧ ∃ ts : List (List (Fin 7)), ts.Nodup ∧ ts.length = 28 ∧
    ∀ cs, cs ∈ ts ↔ cs.Perm (List.finRange 7) ∧
      (List.zipWith seven (List.finRange 7) cs).Perm (List.finRange 7) := exact_seven

#print axioms Ryser.odd_diagonal
#print axioms Ryser.odd_reordered
#print axioms Ryser.exhaustive
#print axioms Ryser.exact_seven
#print axioms Ryser.parity_false
#print axioms Ryser.seven_witness
