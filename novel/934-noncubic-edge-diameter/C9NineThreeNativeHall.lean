/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Variable-size actual Hall capacity adapter: no fixed ten positives or six
blank vertices. Reuses the exact native finite-domain cut theorem. -/
import C9Loss4NativeHall
import C9NineThreeModel
import CycleNineM9T4Tariff
namespace Erdos934Subcubic
open Finset

/-- A single checked cut contradicts any simultaneous actual selection from
the static cross domains, for arbitrary finite coordinates. -/
theorem no_t3_hall_selection_of_cut (f : C9NineThree.Frame)
    (p : C9Loss4.PPData) (bb : List C9Loss4.Edge) (ds : List (List (List Nat)))
    (S : Nat→Finset Nat) (U : List Nat)
    (hn : U.Nodup) (hU : ∀ b∈U,b<C9NineThree.Z f)
    (hbad : C9NineThree.hallCapacity f p ds U < C9NineThree.hallNeed bb U)
    (hrow : ∀ b<C9NineThree.Z f,S b⊆Finset.range (C9NineThree.P f))
    (hsize : ∀ b<C9NineThree.Z f,(S b).card=3-(C9Loss4.neighbours bb b).length)
    (hDom : ∀ b<C9NineThree.Z f,∀ u∈S b,C9NineThree.support ds b u=true)
    (hcap : ∀ u<C9NineThree.P f,
      ((Finset.range (C9NineThree.Z f)).filter fun b=>u∈S b).card≤p.rem.getD u 0) :
    False := by
  classical
  let P := C9NineThree.P f
  let Z := C9NineThree.Z f
  let D := fun b : Nat=>(Finset.range P).filter fun u=>C9NineThree.support ds b u=true
  have hsub : U.toFinset⊆Finset.range Z := by
    intro b hb
    exact mem_range.mpr (hU b (List.mem_toFinset.mp hb))
  have hcut := finite_domain_capacity_cut_on (Finset.range P) (Finset.range Z)
    U.toFinset hsub S D (fun u=>p.rem.getD u 0)
    (fun b hb=>hrow b (mem_range.mp hb))
    (by
      intro b hb u hu
      exact mem_filter.mpr ⟨hrow b (mem_range.mp hb) hu,hDom b (mem_range.mp hb) u hu⟩)
    (fun u hu=>hcap u (mem_range.mp hu))
  have hsizeSum : (∑ b∈U.toFinset,(S b).card)=
      ∑ b∈U.toFinset,(3-(C9Loss4.neighbours bb b).length) := by
    apply sum_congr rfl
    intro b hb
    exact hsize b (mem_range.mp (hsub hb))
  have hneed : C9NineThree.hallNeed bb U=
      ∑ b∈U.toFinset,(3-(C9Loss4.neighbours bb b).length) := by
    unfold C9NineThree.hallNeed
    rw [C9NineFourKey.foldAdd_sum,zero_add,←List.sum_toFinset _ hn]
  have hcapacity : C9NineThree.hallCapacity f p ds U=
      ∑ u∈Finset.range P,min (p.rem.getD u 0) ((U.toFinset.filter fun b=>u∈D b).card) := by
    unfold C9NineThree.hallCapacity
    rw [C9NineFourKey.foldAdd_sum,zero_add,←List.sum_toFinset _ List.nodup_range]
    have hr : (List.range P).toFinset=Finset.range P := by ext u; simp
    rw [hr]
    apply sum_congr rfl
    intro u hu
    have hfilter : (U.filter (fun b=>C9NineThree.support ds b u)).length =
        (U.toFinset.filter fun b=>u∈D b).card := by
      rw [←List.toFinset_card_of_nodup (hn.filter _),List.toFinset_filter]
      congr 1
      ext b
      simp [D,hu]
    rw [hfilter]
  rw [hsizeSum,←hneed,←hcapacity] at hcut
  exact (not_lt_of_ge hcut) hbad

#print axioms no_t3_hall_selection_of_cut
end Erdos934Subcubic
