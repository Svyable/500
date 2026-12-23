/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelvePartialCheck
import TwelveFinish
open Finset Erdos539Small Erdos539Eight Erdos539Nine
namespace Erdos539Twelve
set_option maxRecDepth 10000

theorem rcheckDup {a : RNode} (h : rcheck a=true) : ∃ t,firstDup a.node.state.1=some t := by
  cases ht : firstDup a.node.state.1 with
  | none => simp [rcheck,checkBlockP,ht] at h
  | some t => exact ⟨t,rfl⟩

theorem rcheckChild {a : RNode} (h : rcheck a=true) {z : State}
    (hz : z∈supportedFrom (catalog.take (a.limit+1)) a.node.state)
    (hpartial : ∀ R : List ℕ, R.Subperm z.1 → multiplicityOK z.2.length R=true) : z∈a.node.kids := by
  obtain ⟨t,ht⟩ := rcheckDup h
  simp only [rcheck,checkBlockP,ht] at h
  obtain ⟨hz,hm⟩ := List.mem_filter.mp hz
  simp only [childrenFrom,ht,List.mem_flatMap] at hz
  obtain ⟨p,hp,hz⟩ := hz
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
  have hcat : catalog.all (fun p=>(digits p.1).all fun v=>decide (v<9))=true := by decide +kernel
  have hrem : ∀ v∈digits p.1,v<9 := by
    intro v hv
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hcat p (List.mem_of_mem_take hp)) v hv)
  exact checkAuxP_sound _ _ _ _ _ _ _ [] (by simp) (List.all_eq_true.mp h p hp) hrem hr hpartial

theorem twelve_restricted_from_certificate (nodes : List RNode)
    (hcheck : nodes.all rcheck=true)
    (hlink : nodes.all (restrictedLink nodes)=true)
    (hinit : rootCovered nodes=true)
    (hend : nodes.all (fun a=>decide (a.node.depth≠3))=true)
    {ι : Type*} (F : Finset (V ι)) (hF : F.card=12) : 10≤(shadow F).card := by
  by_contra! h
  have hD : (shadow F).card≤9 := by omega
  obtain ⟨i,j,hj,hi,he,hpall⟩ := maximal_profile F hF hD
  have hroot := List.all_eq_true.mp hinit j (List.mem_range.mpr hj)
  obtain ⟨a,ha,ha'⟩ := List.any_eq_true.mp hroot
  have hroot' : a.limit=j ∧ a.node.depth=1 ∧
    a.node.state=rootState (catalog.getD j ([],0)) := of_decide_eq_true ha'
  have hget : catalog.getD j ([],0)=profileKey F i := by
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,he]
  have haState : a.node.state=(rows F [i],bounds F [i]) := by
    rw [hroot'.2.2,hget,initial_profile_state F hF hD i hi]
    rfl
  have step : ∀ (cs : List ι) (a : RNode), a∈nodes → a.limit=j →
      a.node.state=(rows F cs,bounds F cs) → (∀ k∈cs,2≤(levels F k).card) →
      ∃ k b, b∈nodes ∧ b.limit=j ∧ b.node.depth=a.node.depth+1 ∧
         b.node.state=(rows F (k::cs),bounds F (k::cs)) ∧
         (∀ l∈k::cs,2≤(levels F l).card) := by
    intro cs a ha hal hs hc
    have haok := List.all_eq_true.mp hcheck a ha
    obtain ⟨t,ht⟩ := rcheckDup haok
    rw [hs] at ht
    obtain ⟨k,hk,hc'⟩ := actual_child_from F hF hD cs hc
      (catalog.take (j+1)) hpall ht
    have hc'' : (rows F (k::cs),bounds F (k::cs))∈supportedFrom (catalog.take (a.limit+1)) a.node.state := by
      rw [hal,hs]; exact hc'
    have hcc : ∀ l∈k::cs,2≤(levels F l).card := by
      intro l hl
      rcases List.mem_cons.mp hl with rfl|hl
      · exact hk
      · exact hc l hl
    have hpart : ∀ R : List ℕ, R.Subperm (rows F (k::cs)) →
        multiplicityOK (bounds F (k::cs)).length R=true := by
      intro R hR
      simpa only [bounds,List.length_map] using rows_multiplicityOK_partial F hF hD (k::cs) hcc R hR
    have hk' := rcheckChild haok hc'' hpart
    have hl := List.all_eq_true.mp hlink a ha
    have hh := List.all_eq_true.mp hl _ hk'
    obtain ⟨b,hb,hb'⟩ := List.any_eq_true.mp hh
    have he' : b.limit=a.limit ∧ b.node.depth=a.node.depth+1 ∧ b.node.state=(rows F (k::cs),bounds F (k::cs)) :=
      of_decide_eq_true hb'
    refine ⟨k,b,hb,he'.1.trans hal,he'.2.1,he'.2.2,?_⟩
    intro l hl
    rcases List.mem_cons.mp hl with rfl|hl
    · exact hk
    · exact hc l hl
  obtain ⟨k,b,hb,hbl,hbd,hbs,hbc⟩ := step [i] a ha hroot'.1 haState (by simpa using hi)
  obtain ⟨l,c,hc,hcl,hcd,hcs,hcc⟩ := step [k,i] b hb hbl hbs hbc
  have hn := of_decide_eq_true (List.all_eq_true.mp hend c hc)
  exact hn (by omega)

#print axioms twelve_restricted_from_certificate
end Erdos539Twelve
