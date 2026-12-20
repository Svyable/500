import Small
import Neutral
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

open Ryser.Exchange

example (n : Nat) (L : Square n) (lat : Latin L) (p q : Order n)
    (v : Valid p) (one : (holes L p).length = 1) (w : Walk L p q) :
    ¬ Transversal L (cols q) ∧
    ∃ r, Walk L p r ∧ (holes L r).length = 1 ∧ holes L r ≠ holes L q :=
  mobile_trap lat v one w

example : Latin five ∧ holes five id = [1] ∧
    (∀ q, Walk five id q → ¬ Transversal five (cols q)) ∧
    (∃ q : Order 5, moved q = 4 ∧ Transversal five (cols q)) :=
  ⟨five_trap.1, five_trap.2.2.1, five_trap.2.2.2, four_suffice⟩

example : Latin hard ∧ (∃ cs, Transversal hard cs) ∧
    ∀ p : Order 7, Valid p → ¬ BipartiteSymbols (fun i j => hard i (p j)) :=
  no_bipartite_order

#print axioms Ryser.Exchange.neutral
#print axioms Ryser.Exchange.mobile_trap
#print axioms Ryser.Exchange.last_swap
#print axioms Ryser.Exchange.trapped
#print axioms Ryser.Exchange.five_trap
#print axioms Ryser.Exchange.escape
#print axioms Ryser.Exchange.smaller
#print axioms Ryser.Exchange.four_required
#print axioms Ryser.Exchange.four_suffice
#print axioms Ryser.Exchange.unavoidable
#print axioms Ryser.Exchange.no_bipartite_order
#print axioms Ryser.Exchange.small_converse
#print axioms Ryser.Exchange.two_states
#print axioms Ryser.Exchange.two_insufficient
