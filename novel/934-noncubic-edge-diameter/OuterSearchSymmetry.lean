/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import OuterSearchControl
namespace Erdos934Subcubic.OuterSearch
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Relabel both lower and upper records. An omitted branch may
be replaced by a representative only with an explicit checked
equality of the entire renamed state. -/
def renameState (S : State V) (σ : Equiv.Perm V) : State V :=
  ⟨S.known.image (fun p=>(σ p.1,σ p.2)),S.possible.image (fun p=>(σ p.1,σ p.2))⟩

theorem rename_noCompletion {S : State V} (σ : Equiv.Perm V)
    (h : NoCompletion (renameState S σ)) : NoCompletion S := by
  classical
  intro G inst hG
  letI := inst
  let H := G.comap σ.symm
  letI : DecidableRel H.Adj := fun u v=>Classical.propDecidable (H.Adj u v)
  let e : G ≃g H := ⟨σ,by
    intro u v
    change G.Adj (σ.symm (σ u)) (σ.symm (σ v)) ↔ G.Adj u v
    simp⟩
  apply h H inferInstance
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u v hu
    obtain ⟨p,hp,he⟩ := mem_image.mp hu
    have hu' : σ p.1=u := congrArg Prod.fst he
    have hv' : σ p.2=v := congrArg Prod.snd he
    subst u; subst v
    change G.Adj (σ.symm (σ p.1)) (σ.symm (σ p.2))
    simpa only [Equiv.symm_apply_apply] using hG.1 p.1 p.2 hp
  · intro u v hu
    have hu' : G.Adj (σ.symm u) (σ.symm v) := hu
    exact mem_image.mpr ⟨(σ.symm u,σ.symm v),hG.2.1 _ _ hu',by simp⟩
  · intro u
    have hd := e.degree_eq (σ.symm u)
    change H.degree (σ (σ.symm u))=G.degree (σ.symm u) at hd
    rw [Equiv.apply_symm_apply] at hd
    rw [card_neighborFinset_eq_degree,hd,←card_neighborFinset_eq_degree,hG.2.2.1]
  · intro u p hp
    have hp' : (p.map e.symm.toHom).IsCycle := hp.map e.symm.injective
    have hh := hG.2.2.2.1 _ hp'
    simpa using hh
  · intro hf
    obtain ⟨u,v,x,y,huv,hxy,hfar⟩ := hf
    apply hG.2.2.2.2
    refine ⟨σ.symm u,σ.symm v,σ.symm x,σ.symm y,huv,hxy,?_⟩
    intro a ha b hb
    have ha' : σ a∈({u,v}:Set V) := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha ⊢
      rcases ha with rfl|rfl <;> simp
    have hb' : σ b∈({x,y}:Set V) := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hb ⊢
      rcases hb with rfl|rfl <;> simp
    have hh := hfar (σ a) ha' (σ b) hb'
    have he := e.edist_eq a b
    change H.edist (σ a) (σ b)=G.edist a b at he
    rwa [he] at hh

theorem branch_complete_representatives {S : State V} (u : V)
    (R : Finset (Finset V))
    (hcover : ∀ N∈(pendingNbr S u).powersetCard (3-(knownNbr S u).card),
      ∃ M∈R,∃ σ : Equiv.Perm V,renameState (branchState S u N) σ=branchState S u M)
    (hproof : ∀ M∈R,NoCompletion (branchState S u M)) :
    NoCompletion S := by
  apply branch_complete u
  intro N hN
  obtain ⟨M,hM,σ,he⟩ := hcover N hN
  apply rename_noCompletion σ
  rw [he]
  exact hproof M hM


/-- Real twin symmetry on the held six-spoke control: both entire
known and candidate records agree after relabeling. Swapping
a labeled vertex with a blank vertex fails the same check. -/
theorem actual_twin_rename_controls :
    (renameState (branchState realOuter48 19 {20,22}) (Equiv.swap 20 21)).known=
      (branchState realOuter48 19 {21,22}).known ∧
    (renameState (branchState realOuter48 19 {20,22}) (Equiv.swap 20 21)).possible=
      (branchState realOuter48 19 {21,22}).possible ∧
    (renameState (branchState realOuter48 19 {20,22}) (Equiv.swap 19 21)).known≠
      (branchState realOuter48 19 {21,22}).known := by decide +kernel

#print axioms actual_twin_rename_controls
#print axioms rename_noCompletion
#print axioms branch_complete_representatives
end Erdos934Subcubic.OuterSearch
