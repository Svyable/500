/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Exact list/Finset transfer for the static cross-domain cut.
-/
import C9Loss4NativeHall
import C9Loss4Hall

namespace Erdos934Subcubic
open Finset

private theorem listFoldNat_add (xs : List Nat) (a : Nat) :
    xs.foldl (·+·) a = a+xs.sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

/-- Every actual cross-neighbor selection in the static domains
would satisfy the finite Hall inequality. The kernel-extracted
violating subset therefore excludes it. -/
theorem no_native_hall_selection (f : C9Loss4.Frame) (hf : f∈C9Loss4.residualFrames)
    (pp : List C9Loss4.Edge) (hpp : pp∈C9Loss4.ppChoices)
    (p : C9Loss4.PPData) (hp : C9Loss4.preparePP true (C9Loss4.frameData f) pp=some p)
    (path : Bool) (S : Nat→Finset Nat)
    (hrow : ∀ b<6,S b⊆Finset.range 10)
    (hsize : ∀ b<6,(S b).card=3-(C9Loss4.neighbours (C9Loss4.bbEdges path) b).length)
    (hDom : ∀ b<6,∀ u∈S b,
      ((C9Loss4.domains true (C9Loss4.frameData f) p path).getD b []).any
        (fun s=>s.contains u)=true)
    (hcap : ∀ u<10,((Finset.range 6).filter fun b=>u∈S b).card≤p.rem.getD u 0) :
    False := by
  classical
  let d := C9Loss4.frameData f
  let ds := C9Loss4.domains true d p path
  let D := fun b : Nat=> (Finset.range 10).filter fun u=>(ds.getD b []).any (fun s=>s.contains u)=true
  obtain ⟨U,hU,hbad⟩ := C9Loss4.extract_hall f hf pp hpp p hp path
  obtain ⟨hn,hb⟩ := C9Loss4.blankSubsets_nodup_bounds U hU
  have hsub : U.toFinset⊆Finset.range 6 := by
    intro b' hb'
    exact mem_range.mpr (hb b' (List.mem_toFinset.mp hb'))
  have hcut := finite_domain_capacity_cut_on (Finset.range 10) (Finset.range 6)
    U.toFinset hsub S D (fun u=>p.rem.getD u 0)
    (fun b' hb'=>hrow b' (mem_range.mp hb'))
    (by
      intro b' hb' u hu
      exact mem_filter.mpr ⟨hrow b' (mem_range.mp hb') hu,hDom b' (mem_range.mp hb') u hu⟩)
    (fun u hu=>hcap u (mem_range.mp hu))
  have hsizeSum : (∑ b'∈U.toFinset,(S b').card)=
      ∑ b'∈U.toFinset,3-(C9Loss4.neighbours (C9Loss4.bbEdges path) b').length := by
    apply sum_congr rfl
    intro b' hb'
    exact hsize b' (mem_range.mp (hsub hb'))
  have hneed : C9Loss4.hallNeed path U=
      ∑ b'∈U.toFinset,3-(C9Loss4.neighbours (C9Loss4.bbEdges path) b').length := by
    unfold C9Loss4.hallNeed
    rw [listFoldNat_add,zero_add,←List.sum_toFinset _ hn]
  have hcapacity : C9Loss4.hallCapacity d p path U=
      ∑ u∈Finset.range 10,min (p.rem.getD u 0) ((U.toFinset.filter fun b'=>u∈D b').card) := by
    unfold C9Loss4.hallCapacity C9Loss4.hallCapacityFrom
    rw [listFoldNat_add,zero_add,←List.sum_toFinset _ List.nodup_range]
    have hr : (List.range 10).toFinset=Finset.range 10 := by ext u; simp
    rw [hr]
    apply sum_congr rfl
    intro u hu
    have huint := mem_range.mp hu
    have hfilter : (U.filter (fun b'=>( (C9Loss4.hallSupport d p path).getD u []).contains b')).length =
        (U.toFinset.filter fun b'=>u∈D b').card := by
      rw [←List.toFinset_card_of_nodup (hn.filter _),List.toFinset_filter]
      congr 1
      ext b'
      simp only [Finset.mem_filter,List.mem_toFinset]
      constructor
      · rintro ⟨hb',hmem⟩
        refine ⟨hb',mem_filter.mpr ⟨hu,?_⟩⟩
        rw [C9Loss4.hallSupport_getD _ _ _ _ huint] at hmem
        have hc : b'∈C9Loss4.supportColumn ds u := by simpa [ds] using hmem
        exact ((C9Loss4.supportColumn_mem ds u b').mp hc).2
      · rintro ⟨hb',hmem⟩
        have hd' := (mem_filter.mp hmem).2
        have hc : b'∈C9Loss4.supportColumn ds u :=
          (C9Loss4.supportColumn_mem ds u b').mpr ⟨hb b' hb',hd'⟩
        refine ⟨hb',?_⟩
        rw [C9Loss4.hallSupport_getD _ _ _ _ huint]
        simpa [ds] using hc
    rw [hfilter]
  rw [hsizeSum,←hneed,←hcapacity] at hcut
  exact (not_lt_of_ge hcut) hbad

#print axioms no_native_hall_selection
end Erdos934Subcubic
