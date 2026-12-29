/- Copyright 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
import C9Loss4CoreRows
import EdgeDiameter

namespace C9Loss4
open Finset

private theorem foldNatAdd (xs : List Nat) (a : Nat) :
    xs.foldl (·+·) a=a+xs.sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

/-- Edge-list tariff equals the sum of the two directed incidences
for each valid unordered PP edge, expressed in numeric coordinates.
This identity does not assume the actual graph transport. -/
theorem ppCost_eq_incidence (d : Data) (pp : List Edge)
    (hvalid : ∀ e∈pp,e.1<10 ∧ e.2<10 ∧ e.1≠e.2) :
    ppCost d pp =
      ∑ u∈Finset.range 10,(d.q.getD u 0) *
        ((neighbours pp u).map (fun v=>d.ell.getD v 0)).sum := by
  classical
  let q := fun u=>d.q.getD u 0
  let l := fun u=>d.ell.getD u 0
  unfold ppCost
  rw [foldNatAdd,zero_add]
  induction pp with
  | nil => simp [neighbours]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨ha,hb,hab⟩ := hvalid (a,b) (by simp)
    have ht : ∀ e∈es,e.1<10 ∧ e.2<10 ∧ e.1≠e.2 :=
      fun e he=>hvalid e (by simp [he])
    simp only [List.map_cons,List.sum_cons]
    rw [ih ht]
    have hloc : ∀ u∈Finset.range 10,
        q u * (((neighbours ((a,b)::es) u).map l).sum) =
        ((if u=a then q a*l b else 0)+(if u=b then q b*l a else 0))+
        q u * (((neighbours es u).map l).sum) := by
      intro u _
      change q u * ((((if a==u then [b] else if b==u then [a] else []) ++
        neighbours es u).map l).sum) = _
      by_cases hua : u=a
      · subst u
        simp [hab,Ne.symm hab,Nat.mul_add]
      · by_cases hub : u=b
        · subst u
          simp [hab,Ne.symm hab,Nat.mul_add]
        · simp [hua,hub,Ne.symm hua,Ne.symm hub]
    change q a*l b+q b*l a + (∑ u∈Finset.range 10,q u*((neighbours es u).map l).sum) =
      ∑ u∈Finset.range 10,q u*((neighbours ((a,b)::es) u).map l).sum
    rw [sum_congr rfl hloc,sum_add_distrib,sum_add_distrib]
    simp [ha,hb]

theorem ppCost_eq_incidence_of_choice (d : Data) (pp : List Edge) (hp : pp∈ppChoices) :
    ppCost d pp = ∑ u∈Finset.range 10,(d.q.getD u 0) *
        ((neighbours pp u).map (fun v=>d.ell.getD v 0)).sum := by
  apply ppCost_eq_incidence
  intro e he
  have h := (ppChoices_edges pp hp).2.1 e he
  exact ⟨by omega,h.2,by omega⟩

#print axioms ppCost_eq_incidence
#print axioms ppCost_eq_incidence_of_choice
end C9Loss4
