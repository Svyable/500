/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ForestRebate
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Incidence cycles and a spanning overlap forest

The graph on tags is the two-step projection of the bipartite incidence
graph. Under single-output sharing per pair of distinct tags, a spanning
forest removes precisely the tree part of the cross deficit. The remaining
deficit is the cycle rank of the actual incidence graph.
-/

open Finset SimpleGraph

namespace QuasiSidonBudget

/-- Exact finite forest edge/component cardinality. Each connected component
is a tree, with disjoint vertex and edge partitions. -/
theorem forest_edges_add_components {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ha : G.IsAcyclic) :
    G.edgeFinset.card + Nat.card G.ConnectedComponent = Fintype.card V := by
  classical
  let : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let S : G.ConnectedComponent → Finset V := fun c => c.supp.toFinset
  let T : G.ConnectedComponent → Finset (Sym2 V) := fun c => G.edgeFinset ∩ (S c).sym2
  have hs : (univ : Finset G.ConnectedComponent).biUnion S = univ := by
    ext v
    simp only [mem_biUnion,mem_univ,true_and,iff_true]
    exact ⟨G.connectedComponentMk v, by simp [S]⟩
  have hsd : ∀ c ∈ (univ : Finset G.ConnectedComponent), ∀ d ∈ (univ : Finset G.ConnectedComponent),
      c ≠ d → Disjoint (S c) (S d) := by
    intro c _ d _ hn
    rw [Finset.disjoint_left]
    intro v hv hw
    have hvc : v ∈ c.supp := by simpa [S] using hv
    have hvd : v ∈ d.supp := by simpa [S] using hw
    exact hn (ConnectedComponent.eq_of_common_vertex hvc hvd)
  have ht : (univ : Finset G.ConnectedComponent).biUnion T = G.edgeFinset := by
    ext e
    constructor
    · intro h
      obtain ⟨c,_,he⟩ := mem_biUnion.1 h
      exact (mem_inter.1 he).1
    · intro he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := by simpa using he
        refine mem_biUnion.2 ⟨G.connectedComponentMk u,mem_univ _,mem_inter.2 ⟨he,?_⟩⟩
        apply mk_mem_sym2_iff.2
        constructor
        · simp [S]
        · simpa [S,ConnectedComponent.mem_supp_iff] using
            (ConnectedComponent.sound hadj.reachable).symm
  have htd : ∀ c ∈ (univ : Finset G.ConnectedComponent), ∀ d ∈ (univ : Finset G.ConnectedComponent),
      c ≠ d → Disjoint (T c) (T d) := by
    intro c hc d hd hn
    rw [Finset.disjoint_left]
    intro e he hf
    induction e using Sym2.ind with
    | _ u v =>
      exact (Finset.disjoint_left.1 (hsd c hc d hd hn))
        (mk_mem_sym2_iff.1 (mem_inter.1 he).2).1
        (mk_mem_sym2_iff.1 (mem_inter.1 hf).2).1
  have hvc : Fintype.card V = ∑ c : G.ConnectedComponent, (S c).card := by
    rw [← card_univ,← hs,card_biUnion hsd]
  have hec : G.edgeFinset.card = ∑ c : G.ConnectedComponent, (T c).card := by
    rw [← ht,card_biUnion htd]
  have htree (c : G.ConnectedComponent) : (T c).card+1=(S c).card := by
    have h := (ha.isTree_connectedComponent c).card_edgeFinset
    have hS : (↑(S c) : Set V) = c.supp := by simp [S]
    have hT := G.card_filter_edgeFinset_toFinset_subset (S c)
    rw [G.filter_edgeFinset_toFinset_subset,SimpleGraph.edgeFinset_card,← Nat.card_eq_fintype_card] at hT
    rw [hS] at hT
    change (T c).card = Nat.card c.toSimpleGraph.edgeSet at hT
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card] at hT
    rw [hT]
    have hc : Fintype.card ↥c = (S c).card :=
      Fintype.card_of_subtype (p := fun x => x ∈ c) (S c) (fun x => by simp [S]; rfl)
    exact h.trans hc
  rw [Nat.card_eq_fintype_card,hec,hvc,← card_univ]
  calc
    _ = (∑ c : G.ConnectedComponent, (T c).card) + ∑ _c : G.ConnectedComponent, (1 : ℕ) := by simp
    _ = ∑ c : G.ConnectedComponent, ((T c).card+1) := by rw [sum_add_distrib]
    _ = _ := sum_congr rfl fun c _ => htree c

section Incidence

variable {κ β : Type*}

/-- Actual simple bipartite graph of a tag/output incidence relation. -/
def incidenceGraph (R : κ → β → Prop) : SimpleGraph (κ ⊕ β) where
  Adj x y := match x,y with
    | .inl k,.inr b => R k b
    | .inr b,.inl k => R k b
    | _,_ => False
  symm.symm := by intro x y h; cases x <;> cases y <;> exact h
  loopless.irrefl := by intro x h; cases x <;> exact h

instance (R : κ → β → Prop) [DecidableRel R] (x y : κ ⊕ β) :
    Decidable ((incidenceGraph R).Adj x y) := by
  cases x <;> cases y <;> simp only [incidenceGraph] <;> infer_instance

/-- The tag overlap graph joins distinct tags whenever they share an output. -/
def overlapGraph (R : κ → β → Prop) : SimpleGraph κ where
  Adj k j := k ≠ j ∧ ∃ b, R k b ∧ R j b
  symm.symm := by rintro k j ⟨hn,b,hk,hj⟩; exact ⟨hn.symm,b,hj,hk⟩
  loopless.irrefl := by intro k h; exact h.1 rfl

/-- A shared output lifts an overlap edge to two incidence edges. -/
theorem overlap_reachable_lift (R : κ → β → Prop) {k j : κ}
    (h : (overlapGraph R).Reachable k j) :
    (incidenceGraph R).Reachable (.inl k) (.inl j) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.rfl
  | @cons u v w huv p ih =>
    obtain ⟨_,b,hu,hv⟩ := huv
    exact (Adj.reachable (G := incidenceGraph R) (u := .inl u) (v := .inr b) hu).trans
      ((Adj.reachable (G := incidenceGraph R) (u := .inr b) (v := .inl v) hv).trans ih)

noncomputable def collapseOutput (R : κ → β → Prop) (h : ∀ b, ∃ k, R k b) : κ ⊕ β → κ
  | .inl k => k
  | .inr b => Classical.choose (h b)

private theorem collapse_adj (R : κ → β → Prop) (h : ∀ b, ∃ k, R k b) {x y : κ ⊕ β}
    (ha : (incidenceGraph R).Adj x y) :
    (overlapGraph R).Reachable (collapseOutput R h x) (collapseOutput R h y) := by
  classical
  cases x with
  | inl k =>
    cases y with
    | inl j => exact False.elim ha
    | inr b =>
      change R k b at ha
      change (overlapGraph R).Reachable k (Classical.choose (h b))
      by_cases he : k = Classical.choose (h b)
      · rw [he]
      · exact Adj.reachable ⟨he,b,ha,Classical.choose_spec (h b)⟩
  | inr b =>
    cases y with
    | inl k =>
      change R k b at ha
      change (overlapGraph R).Reachable (Classical.choose (h b)) k
      by_cases he : Classical.choose (h b) = k
      · rw [he]
      · exact Adj.reachable ⟨he,b,Classical.choose_spec (h b),ha⟩
    | inr c => exact False.elim ha

/-- Incidence connectivity descends to tag connectivity by collapsing each
attained output onto any incident tag. The choice need not be canonical. -/
theorem incidence_reachable_collapse (R : κ → β → Prop) (h : ∀ b, ∃ k, R k b)
    {x y : κ ⊕ β} (hr : (incidenceGraph R).Reachable x y) :
    (overlapGraph R).Reachable (collapseOutput R h x) (collapseOutput R h y) := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact Reachable.rfl
  | cons ha p ih => exact (collapse_adj R h ha).trans ih

/-- Tag connectivity iff its lifted incidence connectivity. -/
theorem overlap_reachable_iff_incidence (R : κ → β → Prop) (h : ∀ b, ∃ k, R k b)
    (k j : κ) :
    (overlapGraph R).Reachable k j ↔ (incidenceGraph R).Reachable (.inl k) (.inl j) :=
  ⟨overlap_reachable_lift R,incidence_reachable_collapse R h⟩

/-- Components of the actual incidence graph and the overlap graph correspond
bijectively whenever all outputs are attained. Isolated tags are allowed. -/
noncomputable def incidenceComponentEquiv (R : κ → β → Prop) (h : ∀ b, ∃ k, R k b) :
    (overlapGraph R).ConnectedComponent ≃ (incidenceGraph R).ConnectedComponent where
  toFun := Quot.lift (fun k => (incidenceGraph R).connectedComponentMk (.inl k))
    (fun _ _ hr => ConnectedComponent.sound (overlap_reachable_lift R hr))
  invFun := Quot.lift (fun x => (overlapGraph R).connectedComponentMk (collapseOutput R h x))
    (fun _ _ hr => ConnectedComponent.sound (incidence_reachable_collapse R h hr))
  left_inv := by intro c; induction c using ConnectedComponent.ind; rfl
  right_inv := by
    intro c
    induction c using ConnectedComponent.ind with
    | h x =>
      cases x with
      | inl k => rfl
      | inr b =>
        apply ConnectedComponent.sound
        exact Adj.reachable (Classical.choose_spec (h b))


section FiniteIncidence

variable [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β]
variable (R : κ → β → Prop) [DecidableRel R]

/-- Every actual incidence counted once, as a tag/output pair. -/
def relationPairs : Finset (κ × β) := univ.filter fun kb => R kb.1 kb.2

/-- Native incidence-graph edge count agrees with the actual incidence count. -/
theorem incidence_edge_count :
    (incidenceGraph R).edgeFinset.card = (relationPairs R).card := by
  let g : κ × β → Sym2 (κ ⊕ β) := fun p => s(Sum.inl p.1,Sum.inr p.2)
  have hi : Set.InjOn g ↑(relationPairs R) := by
    intro p _ q _ he
    rcases (Sym2.mk_eq_mk_iff (p := (Sum.inl p.1,Sum.inr p.2))
      (q := (Sum.inl q.1,Sum.inr q.2))).1 he with h | h
    · exact Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inr.inj (congrArg Prod.snd h))
    · have hn : (Sum.inl p.1 : κ ⊕ β) = Sum.inr q.2 :=
        congrArg (fun x : (κ ⊕ β) × (κ ⊕ β) => x.1) h
      cases hn
  have hs : (relationPairs R).image g = (incidenceGraph R).edgeFinset := by
    ext e
    constructor
    · intro he
      obtain ⟨p,hp,rfl⟩ := mem_image.1 he
      have hp' : R p.1 p.2 := (mem_filter.1 hp).2
      exact SimpleGraph.mem_edgeFinset.2 ((SimpleGraph.mem_edgeSet (incidenceGraph R)).2 hp')
    · intro he
      induction e using Sym2.ind with
      | _ u v =>
        have ha : (incidenceGraph R).Adj u v := by simpa using he
        cases u with
        | inl k =>
          cases v with
          | inl j => exact False.elim ha
          | inr b =>
            exact mem_image.2 ⟨(k,b),mem_filter.2 ⟨mem_univ _,ha⟩,rfl⟩
        | inr b =>
          cases v with
          | inl k =>
            exact mem_image.2 ⟨(k,b),mem_filter.2 ⟨mem_univ _,ha⟩,Sym2.eq_swap⟩
          | inr c => exact False.elim ha
  rw [← hs,card_image_of_injOn hi]

theorem relation_outputTags (b : β) (k : κ) :
    k ∈ outputTags (relationPairs R) Prod.snd Prod.fst b ↔ R k b := by
  constructor
  · intro hk
    obtain ⟨_,hc⟩ := mem_filter.1 hk
    obtain ⟨⟨i,j⟩,hj,he⟩ := mem_image.1 hc
    obtain ⟨hr,hki⟩ := mem_filter.1 hj
    change i = k at hki
    change j = b at he
    subst i
    subst j
    exact (mem_filter.1 hr).2
  · intro h
    have hp : (k,b) ∈ relationPairs R := mem_filter.2 ⟨mem_univ _,h⟩
    exact mem_filter.2 ⟨mem_image.2 ⟨(k,b),hp,rfl⟩,
      mem_image.2 ⟨(k,b),mem_filter.2 ⟨hp,rfl⟩,rfl⟩⟩

omit [DecidableEq κ] in
private theorem relation_outputs_univ (h : ∀ b, ∃ k, R k b) :
    (relationPairs R).image Prod.snd = univ := by
  ext b
  simp only [mem_image,mem_univ,iff_true]
  obtain ⟨k,hk⟩ := h b
  exact ⟨(k,b),mem_filter.2 ⟨mem_univ _,hk⟩,rfl⟩

/-- The cross deficit of the full relation is I minus the attained outputs.
No duplicated tag-output pair is present in the actual incidence graph. -/
theorem relation_cross_count (h : ∀ b, ∃ k, R k b) :
    crossDeficit (relationPairs R) Prod.snd Prod.fst = (relationPairs R).card - Fintype.card β := by
  rw [crossDeficit,mapDeficit,taggedImage_snd,relation_outputs_univ R h,card_univ,taggedImage,
    card_image_of_injOn]
  intro x _ y _ he
  exact he

/-- Every edge of a subgraph of the overlap graph contributes precisely one
if no pair of distinct tags has two shared outputs. -/
theorem overlap_forest_unit_weight (F : SimpleGraph κ) [DecidableRel F.Adj]
    (hF : F ≤ overlapGraph R) (h : ∀ b, ∃ k, R k b)
    (hu : ∀ k j, k ≠ j → ∀ b c, R k b → R j b → R k c → R j c → b=c) :
    forestCharge (relationPairs R) Prod.snd Prod.fst F = F.edgeFinset.card := by
  rw [forestCharge_eq_intersections]
  calc
    _ = ∑ _e ∈ F.edgeFinset, (1 : ℕ) := by
      apply sum_congr rfl
      intro e he
      induction e using Sym2.ind with
      | _ k j =>
        have hf : F.Adj k j := by simpa using he
        obtain ⟨hn,b,hkb,hjb⟩ := hF hf
        have hs : ((relationPairs R).image Prod.snd).filter
            (fun y => (s(k,j) : Sym2 κ).toFinset ⊆ outputTags (relationPairs R) Prod.snd Prod.fst y) = {b} := by
          ext c
          rw [relation_outputs_univ R h]
          simp only [mem_filter,mem_univ,true_and,mem_singleton]
          rw [Sym2.toFinset_mk_eq]
          constructor
          · intro hc
            exact hu k j hn c b ((relation_outputTags R c k).1 (hc (by simp)))
              ((relation_outputTags R c j).1 (hc (by simp))) hkb hjb
          · intro hc
            subst c
            intro x hx
            simp only [mem_insert,mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact (relation_outputTags R b _).2 hkb
            · exact (relation_outputTags R b _).2 hjb
        rw [hs,card_singleton]
    _ = _ := by simp

/-- Exact incidence cycle rank after the spanning overlap forest rebate.
Use I+C-(T+O), not truncated I-T-O+C: the former is the exact natural
arithmetic expression even for a forest. The pair-share-at-most-one
condition is load-bearing. -/
theorem incidence_cycle_rank_after_rebate
    (F : SimpleGraph κ) [DecidableRel F.Adj] (ha : F.IsAcyclic)
    (hle : F ≤ overlapGraph R) (hreach : F.Reachable = (overlapGraph R).Reachable)
    (h : ∀ b, ∃ k, R k b)
    (hu : ∀ k j, k ≠ j → ∀ b c, R k b → R j b → R k c → R j c → b=c) :
    crossDeficit (relationPairs R) Prod.snd Prod.fst -
      forestCharge (relationPairs R) Prod.snd Prod.fst F =
      (incidenceGraph R).edgeFinset.card +
        Nat.card (incidenceGraph R).ConnectedComponent - Fintype.card (κ ⊕ β) := by
  have hfc := forest_edges_add_components F ha
  have hcc : Nat.card F.ConnectedComponent = Nat.card (overlapGraph R).ConnectedComponent := by
    unfold SimpleGraph.ConnectedComponent
    rw [hreach]
  have hic := Nat.card_congr (incidenceComponentEquiv R h)
  have hi := incidence_edge_count R
  have hD := relation_cross_count R h
  have hC := overlap_forest_unit_weight R F hle h hu
  rw [Fintype.card_sum,hi,← hic,← hcc,hD,hC]
  omega

end FiniteIncidence

/-- Repeated-overlap falsifier: complete two-by-two incidence graph has
cycle rank one, but its single tag edge has weight two and fully refunds
the excess. The single-output-sharing premise cannot be removed. -/
theorem repeated_overlap_cycle_control :
    let R : Fin 2 → Fin 2 → Prop := fun _ _ => True
    let P := relationPairs R
    crossDeficit P Prod.snd Prod.fst = 2 ∧
      forestCharge P Prod.snd Prod.fst (⊤ : SimpleGraph (Fin 2)) = 2 ∧
      (incidenceGraph R).edgeFinset.card = 4 := by
  decide


/-- The complete two-by-two graph really has cycle rank one while the
weighted forest rebate leaves zero; the failed extension is explicit. -/
theorem repeated_overlap_cycle_rank_false :
    let R : Fin 2 → Fin 2 → Prop := fun _ _ => True
    crossDeficit (relationPairs R) Prod.snd Prod.fst -
      forestCharge (relationPairs R) Prod.snd Prod.fst (⊤ : SimpleGraph (Fin 2)) = 0 ∧
    (incidenceGraph R).edgeFinset.card +
      Nat.card (incidenceGraph R).ConnectedComponent - Fintype.card (Fin 2 ⊕ Fin 2) = 1 := by
  let R : Fin 2 → Fin 2 → Prop := fun _ _ => True
  have h : ∀ b, ∃ k, R k b := fun _ => ⟨0,trivial⟩
  have hc : Nat.card (incidenceGraph R).ConnectedComponent = 1 := by
    rw [← Nat.card_congr (incidenceComponentEquiv R h)]
    apply Nat.card_eq_one_iff_unique.2
    refine ⟨⟨fun c d => ConnectedComponent.ind₂ (fun k j => ?_) c d⟩,inferInstance⟩
    by_cases he : k=j
    · rw [he]
    · exact ConnectedComponent.sound (Adj.reachable (G := overlapGraph R) ⟨he,0,trivial,trivial⟩)
  obtain ⟨hd,hf,hi⟩ := repeated_overlap_cycle_control
  change crossDeficit (relationPairs R) Prod.snd Prod.fst = 2 at hd
  change forestCharge (relationPairs R) Prod.snd Prod.fst (⊤ : SimpleGraph (Fin 2)) = 2 at hf
  change (incidenceGraph R).edgeFinset.card = 4 at hi
  change crossDeficit (relationPairs R) Prod.snd Prod.fst -
    forestCharge (relationPairs R) Prod.snd Prod.fst (⊤ : SimpleGraph (Fin 2)) = 0 ∧
    (incidenceGraph R).edgeFinset.card +
      Nat.card (incidenceGraph R).ConnectedComponent - Fintype.card (Fin 2 ⊕ Fin 2) = 1
  rw [hd,hf,hi,hc,Fintype.card_sum]
  decide

/-- An actual finite prime-blocker incidence relation on exactly the attained
offsets, with the original finite prime labels, including isolated labels. -/
def actualBlockerRel (n : ℕ) (S : Finset ℕ) {m : ℕ} (p : Fin m → ℕ)
    (k : Fin m) (b : ↥((primeBlockerIncidence n S p).image Prod.fst)) : Prop :=
  (b.val,k) ∈ primeBlockerIncidence n S p

instance (n : ℕ) (S : Finset ℕ) {m : ℕ} (p : Fin m → ℕ) :
    DecidableRel (actualBlockerRel n S p) := fun k b => inferInstanceAs (Decidable ((b.val,k) ∈ primeBlockerIncidence n S p))

/-- Instantiate cycle rank at the actual finite prime divisibility
incidence graph, with no assertion about unlisted blockers or all n. -/
theorem prime_blocker_cycle_rank (n : ℕ) (S : Finset ℕ) {m : ℕ} (p : Fin m → ℕ)
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] (ha : F.IsAcyclic)
    (hle : F ≤ overlapGraph (actualBlockerRel n S p))
    (hreach : F.Reachable = (overlapGraph (actualBlockerRel n S p)).Reachable)
    (hu : ∀ k j, k ≠ j → ∀ b c,
      actualBlockerRel n S p k b → actualBlockerRel n S p j b →
      actualBlockerRel n S p k c → actualBlockerRel n S p j c → b=c) :
    crossDeficit (relationPairs (actualBlockerRel n S p)) Prod.snd Prod.fst -
      forestCharge (relationPairs (actualBlockerRel n S p)) Prod.snd Prod.fst F =
      (incidenceGraph (actualBlockerRel n S p)).edgeFinset.card +
        Nat.card (incidenceGraph (actualBlockerRel n S p)).ConnectedComponent -
          (m + ((primeBlockerIncidence n S p).image Prod.fst).card) := by
  have h : ∀ b, ∃ k, actualBlockerRel n S p k b := by
    intro b
    obtain ⟨⟨d,k⟩,hd,he⟩ := mem_image.1 b.property
    change d = b.val at he
    exact ⟨k,by rw [actualBlockerRel,← he]; exact hd⟩
  have hc := incidence_cycle_rank_after_rebate (actualBlockerRel n S p) F ha hle hreach h hu
  simpa only [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] using hc

end Incidence
end QuasiSidonBudget

#print axioms QuasiSidonBudget.forest_edges_add_components
#print axioms QuasiSidonBudget.overlap_reachable_lift
#print axioms QuasiSidonBudget.incidence_reachable_collapse
#print axioms QuasiSidonBudget.overlap_reachable_iff_incidence
#print axioms QuasiSidonBudget.incidenceComponentEquiv
#print axioms QuasiSidonBudget.incidence_edge_count
#print axioms QuasiSidonBudget.relation_outputTags
#print axioms QuasiSidonBudget.relation_cross_count
#print axioms QuasiSidonBudget.overlap_forest_unit_weight
#print axioms QuasiSidonBudget.incidence_cycle_rank_after_rebate
#print axioms QuasiSidonBudget.repeated_overlap_cycle_control
#print axioms QuasiSidonBudget.repeated_overlap_cycle_rank_false
#print axioms QuasiSidonBudget.prime_blocker_cycle_rank
