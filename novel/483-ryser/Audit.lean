import Completion
import Boundary
import Excursion
import Nine
import Persistence
import Bridge
import Seven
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

example {n : Nat} (L : Square n) (p t : Order n)
    (v : Valid p) (tr : Transversal L (cols t)) (one : (holes L p).length = 1)
    (near : ((List.finRange n).filter fun i => p i != t i).length ≤ 6) :
    ∃ moves : List (Fin n × Fin n), moves.length ≤ 5 ∧
      Transversal L (cols (follow p moves)) ∧
      ∀ a : Nat, Valid (follow p (moves.take a)) ∧
        (holes L (follow p (moves.take a))).length ≤ 2 :=
  (radius_six v tr one near).path

example {n : Nat} (L : Square n) (lat : Latin L) (odd : n % 2 = 1) (small : n ≤ 5)
    (p : Order n) (v : Valid p) (one : (holes L p).length = 1) :
    Repair L p 4 := through_five lat odd small v one

example : Repair five id 3 := sharp_five.1
#print axioms Ryser.Exchange.detour
#print axioms Ryser.Exchange.radius_five
#print axioms Ryser.Exchange.radius_six
#print axioms Ryser.Exchange.Repair.path
#print axioms Ryser.Exchange.sharp_five
#print axioms Ryser.Exchange.latin_five
#print axioms Ryser.Exchange.through_five
#print axioms Ryser.Exchange.overlap_repair
#print axioms Ryser.Exchange.covered_repair
#print axioms Ryser.Exchange.hard_cover
#print axioms Ryser.Exchange.seven_cover
#print axioms Ryser.Exchange.hard_repair
#print axioms Ryser.Exchange.seven_repair

example (L : Square 7) (p t : Order 7) (lat : Latin L) (v : Valid p)
    (tr : Transversal L (cols t)) (one : (holes L p).length = 1) :
    ∃ moves : List (Fin 7 × Fin 7), moves.length ≤ 8 ∧
      Transversal L (cols (follow p moves)) ∧
      ∀ a : Nat, Valid (follow p (moves.take a)) ∧
        (holes L (follow p (moves.take a))).length ≤ 2 :=
  (seven_bridge lat v tr one).path

example : (diff stall goal7).length = 6 ∧ Blocked hard stall goal7 ∧
    Repair hard stall 4 :=
  ⟨sharp_block.2.2.2.2.1,sharp_block.2.2.2.2.2.1,stall_repair⟩
#print axioms Ryser.Exchange.spare_install
#print axioms Ryser.Exchange.spare_seven
#print axioms Ryser.Exchange.singleton_barrier
#print axioms Ryser.Exchange.triple_seven
#print axioms Ryser.Exchange.minimum_distance
#print axioms Ryser.Exchange.sharp_block
#print axioms Ryser.Exchange.plateau
#print axioms Ryser.Exchange.stall_repair
#print axioms Ryser.Exchange.six_bridge
#print axioms Ryser.Exchange.seven_bridge

example {n : Nat} (L : Square n) (p t : Order n) (lat : Latin L)
    (tr : Transversal L (cols t)) (odd : n % 2 = 1) (small : n < 9)
    (v : Valid p) (cap : (holes L p).length ≤ 2) : ∃ d, Repair L p d :=
  (small_descent lat tr odd small v cap).repair

example : Latin nine ∧ Transversal nine (cols goal9) ∧ Valid (id : Order 9) ∧
    (holes nine id).length = 2 ∧ (diff id goal9).length = 6 ∧
    ¬ Descent nine goal9 id := nine_obstruction

example : Repair nine id 3 ∧ ¬ Repair nine id 2 := exact_three
#print axioms Ryser.Exchange.Descent.repair
#print axioms Ryser.Exchange.Locked.no_descent
#print axioms Ryser.Exchange.basin_criterion
#print axioms Ryser.Exchange.unlocked_seven
#print axioms Ryser.Exchange.small_descent
#print axioms Ryser.Exchange.pocket_basin
#print axioms Ryser.Exchange.nine_obstruction
#print axioms Ryser.Exchange.nine_escape
#print axioms Ryser.Exchange.nine_repair
#print axioms Ryser.Exchange.exact_three
#print axioms Ryser.Exchange.guarded
#print axioms Ryser.Exchange.persistence
#print axioms Ryser.Exchange.regenerate
#print axioms Ryser.Exchange.relay

section
variable {n d : Nat} {L : Square n} {p q t : Order n} {s i j x y : Fin n}

example (v : Valid p) (tr : Transversal L (cols t))
    (one : (holes L p).length = 1) (near : (diff p t).length ≤ 7)
    (dx : x ∈ diff p t) (dy : y ∈ diff p t) (xy : x ≠ y)
    (eq : sym L p x = sym L p y) : Repair L p 6 :=
  internal_seven v tr one near dx dy xy eq

example (h : Stranded L p) (tr : Transversal L (cols t)) :
    ∃ m, 6 ≤ m ∧ Floor L p m ∧ ∃ w u, Reach L p w ∧ Transversal L (cols u) ∧
      (diff w u).length = m ∧ (holes L w).length = 2 := global_minimum h tr

example (h : Stranded L p) (b : Floor L p d) (r : Reach L p q)
    (tr : Transversal L (cols t)) (one : holes L q = [s])
    (near : (diff q t).length ≤ d + 1) (f : Fix L q t s i j)
    (xy : x ≠ y) (eq : sym L q x = sym L q y) :
    let w := swap q i j
    (diff w t).length = d ∧ (holes L w).Perm [sym L q i,sym L q j] ∧
    ∀ u, Transversal L (cols u) → (diff w u).length ≤ d →
      ∀ a, a ∈ [sym L q i,sym L q j] → ∃ c e, Fix L w u a c e ∧
        ∀ z, z = c ∨ z = e → Single L w z ∧ z ∉ [j,x,y] :=
  protected_overlap h b r tr one near f xy eq

example : ¬ Descent nine goal9 id ∧ Transversal nine (cols alternate) ∧
    (diff id alternate).length = 4 ∧ Descent nine alternate id := retarget
end
#print axioms Ryser.Exchange.forced_cross
#print axioms Ryser.Exchange.internal_seven
#print axioms Ryser.Exchange.floor_lock
#print axioms Ryser.Exchange.global_minimum
#print axioms Ryser.Exchange.halo
#print axioms Ryser.Exchange.anchor
#print axioms Ryser.Exchange.protected_overlap
#print axioms Ryser.Exchange.retarget

example : ¬ Latin sparse9 ∧ Valid seed9 ∧ Transversal sparse9 (cols id) ∧
    (holes sparse9 seed9).length = 1 ∧ (diff seed9 id).length = 7 ∧
    ∀ m, ¬ Repair sparse9 seed9 m := sparse_failure

example {n : Nat} {L : Square n} {p t : Order n}
    (small : n ≤ 7) (v : Valid p) (tr : Transversal L (cols t))
    (one : (holes L p).length = 1) : Repair L p 6 := through_seven small v tr one

#print axioms Ryser.Exchange.sparse_failure
#print axioms Ryser.Exchange.through_seven

example : Latin filled9 ∧ Transversal filled9 (cols id) ∧
    (∀ i, filled9 i i = sparse9 i i ∧ filled9 i (seed9 i) = sparse9 i (seed9 i)) ∧
    (holes filled9 seed9).length = 1 ∧ Repair filled9 seed9 3 ∧
    ∀ m, ¬ Repair sparse9 seed9 m := same_orders
#print axioms Ryser.Exchange.same_orders
