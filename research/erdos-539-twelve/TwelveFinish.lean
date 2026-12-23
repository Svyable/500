/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveActual
import TwelveCertBase
open Finset Erdos539Small Erdos539Eight Erdos539Nine Erdos539Twelve
namespace Erdos539Twelve
noncomputable section
open Classical

def checkLink (nodes : List Node) (a : Node) : Bool :=
    a.kids.all (fun s=>nodes.any (fun b=>decide (b.depth=a.depth+1 ∧ b.state=s)))

/-- A finite, closed, checked search graph certifies the dimension-free
twelve-point obstruction. Only the closed graph is computational. -/
theorem twelve_from_certificate (nodes : List Node)
    (hcheck : nodes.all checkNode=true)
    (hlink : nodes.all (checkLink nodes)=true)
    (hinit : nodes.any (fun a=>decide (a.depth=0 ∧ a.state=initial))=true)
    (hend : nodes.all (fun a=>decide (a.depth≠3))=true)
    {ι : Type*} (F : Finset (V ι)) (hF : F.card=12) : 10≤(shadow F).card := by
  by_contra! h
  have hD : (shadow F).card≤9 := by omega
  have hreach : ∀ n : ℕ, ∃ cs : List ι, ∃ a∈nodes, a.depth=n ∧
      a.state=(rows F cs,bounds F cs) ∧ (∀ i∈cs,2≤(levels F i).card) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨a,ha,hz⟩ := List.any_eq_true.mp hinit
      have he : a.depth=0 ∧ a.state=initial := of_decide_eq_true hz
      refine ⟨[],a,ha,he.1,?_ ,by simp⟩
      have hr : rows F []=List.replicate 12 0 := by
        apply List.eq_replicate_iff.mpr
        refine ⟨by rw [rows_length,hF],?_⟩
        intro x hx
        obtain ⟨z,hz,rfl⟩ := (rows_mem _ _).mp hx
        rfl
      simpa [bounds,initial,hr] using he.2
    | succ n ih =>
      obtain ⟨cs,a,ha,hd,hs,hc⟩ := ih
      have haok := List.all_eq_true.mp hcheck a ha
      obtain ⟨t,ht⟩ := checkNodeDup haok
      rw [hs] at ht
      obtain ⟨i,hi,hchild⟩ := actual_child F hF hD cs hc ht
      have hchild' : (rows F (i::cs),bounds F (i::cs))∈supportedChildren a.state := by
        rw [hs]; exact hchild
      have hk := checkNodeChild haok hchild'
      have hl := List.all_eq_true.mp hlink a ha
      have hh := List.all_eq_true.mp hl _ hk
      obtain ⟨b,hb,he⟩ := List.any_eq_true.mp hh
      have he' : b.depth=a.depth+1 ∧ b.state=(rows F (i::cs),bounds F (i::cs)) :=
        of_decide_eq_true he
      exact ⟨i::cs,b,hb,by omega,he'.2,by
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact hi
        · exact hc j hj⟩
  obtain ⟨cs,a,ha,hd,_,_⟩ := hreach 3
  exact (of_decide_eq_true (List.all_eq_true.mp hend a ha)) hd

theorem twelve_positive_from_bound
    (H : ∀ F : Finset (V ℕ), F.card=12→10≤(shadow F).card)
    (A : Finset ℕ) (hp : ∀ a∈A,0<a) (hA : A.card=12) :
    10≤(cofactorSet A).card := by
  have hcard : (A.image valuations).card=A.card :=
    card_image_of_injOn (by intro a ha b hb h; exact valuations_inj (hp a ha).ne' (hp b hb).ne' h)
  have h := H (A.image valuations) (by omega)
  rw [shadow_of_valuations A hp] at h
  exact h.trans card_image_le

theorem twelve_zero_from_bound
    (H : ∀ F : Finset (V ℕ), F.card=12→10≤(shadow F).card)
    (A : Finset ℕ) (hA : A.card=12) : 10≤(cofactorSet A).card := by
  by_cases hz : 0∈A
  · let B := A.erase 0
    have hB : B.card=11 := by rw [card_erase_of_mem hz,hA]
    have hp : ∀ a∈B,0<a := by intro a ha; exact Nat.pos_of_ne_zero (ne_of_mem_erase ha)
    have hl := Erdos539Eleven.eleven_positive_from_bound Erdos539Eleven.eleven_shadow_bound B hp hB
    have hsub : cofactorSet B ⊆ cofactorSet A := by
      intro z hz'
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hz'
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_of_mem_erase ha,mem_of_mem_erase hb⟩,rfl⟩
    have hzA : 0∈cofactorSet A := mem_image.mpr ⟨(0,0),mem_product.mpr ⟨hz,hz⟩,by decide⟩
    have hnB : 0∉cofactorSet B := by
      intro h
      obtain ⟨⟨a,b⟩,hab,he⟩ := mem_image.mp h
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      change a/a.gcd b=0 at he
      have ha' := hp a ha
      have hgpos : 0<a.gcd b := Nat.gcd_pos_of_pos_left _ ha'
      have hgle := Nat.gcd_le_left b ha'
      have hpos := Nat.div_pos hgle hgpos
      omega
    have h := card_le_card (insert_subset hzA hsub)
    rw [card_insert_of_notMem hnB] at h
    omega
  · exact twelve_positive_from_bound H A
      (by intro a ha; exact Nat.pos_of_ne_zero (by rintro rfl; exact hz ha)) hA

set_option maxRecDepth 10000 in
theorem attainable_twelve :
    ∃ A : Finset ℕ, (∀ a∈A,0<a) ∧ A.card=12 ∧ (cofactorSet A).card=10 := by
  exact ⟨{2,4,6,9,12,18,27,36,54,81,162,243},by decide,by decide,by decide⟩

#print axioms twelve_from_certificate
#print axioms attainable_twelve
end
end Erdos539Twelve
