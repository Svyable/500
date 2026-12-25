/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EdgeDiameter
import Mathlib.Tactic.FinCases

namespace Erdos934Subcubic

open Finset SimpleGraph

variable {V : Type*}
variable (G : SimpleGraph V)

/-- A short walk between disjoint root classes whose only exits lie
in an independent child set must use a common child. -/
theorem short_walk_common_child (A B C : Set V)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (exitA : ∀ a ∈ A, ∀ x, G.Adj a x → x∈A ∨ x∈C)
    (exitB : ∀ b ∈ B, ∀ x, G.Adj b x → x∈B ∨ x∈C)
    (ind : ∀ x∈C, ∀ y∈C, ¬G.Adj x y)
    {p q : V} (hp : p∈A) (hq : q∈B)
    (w : G.Walk p q) (len : w.length<4) :
    ∃ a∈A, ∃ b∈B, ∃ c∈C, G.Adj a c ∧ G.Adj b c := by
  have hAB := Set.disjoint_left.mp ab
  have hAC := Set.disjoint_left.mp ac
  have hBC := Set.disjoint_left.mp bc
  cases w with
  | nil => exact (hAB hp hq).elim
  | cons e w =>
    cases w with
    | nil =>
      rcases exitA _ hp _ e with h|h
      · exact (hAB h hq).elim
      · exact (hBC hq h).elim
    | cons e' w =>
      cases w with
      | nil =>
        rcases exitA _ hp _ e with a|c <;> rcases exitB _ hq _ e'.symm with b|c'
        · exact (hAB a b).elim
        · exact (hAC a c').elim
        · exact (hBC b c).elim
        · exact ⟨_,hp,_,hq,_,c,e,e'.symm⟩
      | cons e'' w =>
        cases w with
        | nil =>
          rcases exitA _ hp _ e with a|c <;> rcases exitB _ hq _ e''.symm with b|c'
          · rcases exitA _ a _ e' with aa|cc
            · exact (hAB aa b).elim
            · exact (hBC b cc).elim
          · exact ⟨_,a,_,hq,_,c',e',e''.symm⟩
          · exact ⟨_,hp,_,b,_,c,e,e'.symm⟩
          · exact (ind _ c _ c' e').elim
        | cons e''' w =>
          simp only [Walk.length_cons] at len
          omega

/-- Exact FC metric hypothesis, not just a surrogate path count. -/
theorem no_far_common_child (hfar : ¬HasFarEdges G 4)
    {a b c d : V} (hab : G.Adj a b) (hcd : G.Adj c d) (Y : Set V)
    (ab : Disjoint ({a,b}:Set V) ({c,d}:Set V))
    (ay : Disjoint ({a,b}:Set V) Y) (by' : Disjoint ({c,d}:Set V) Y)
    (exitA : ∀ x∈({a,b}:Set V), ∀ y, G.Adj x y → y∈({a,b}:Set V) ∨ y∈Y)
    (exitB : ∀ x∈({c,d}:Set V), ∀ y, G.Adj x y → y∈({c,d}:Set V) ∨ y∈Y)
    (ind : ∀ x∈Y, ∀ y∈Y, ¬G.Adj x y) :
    ∃ p∈({a,b}:Set V), ∃ q∈({c,d}:Set V), ∃ y∈Y, G.Adj p y ∧ G.Adj q y := by
  have near : ∃ p ∈ ({a,b}:Set V), ∃ q ∈ ({c,d}:Set V), G.edist p q < 4 := by
    by_contra! h
    exact hfar ⟨a,b,c,d,hab,hcd,h⟩
  obtain ⟨p,hp,q,hq,hd⟩ := near
  have nt : G.edist p q ≠ ⊤ := by
    intro h
    rw [h] at hd
    exact (not_lt_of_ge le_top) hd
  obtain ⟨w,hw⟩ := G.exists_walk_of_edist_ne_top nt
  have len : w.length<4 := by rw [←hw] at hd; exact_mod_cast hd
  exact short_walk_common_child G _ _ Y ab ay by' exitA exitB ind hp hq w len

/-- Labels of the compressed final six-cycle tube. The six cycle
vertices themselves are unnecessary for the last contradiction. -/
inductive TubeNode
  | spoke (i : Fin 6)
  | child (i : Fin 6) (a : Fin 2)
  | pair (t : Fin 3) (a : Fin 2)
  | triple (p : Fin 2) (a : Fin 2)
  deriving DecidableEq

open TubeNode

def branchType (i : Fin 6) : Fin 3 := ⟨i.val%3,by omega⟩
def branchParity (i : Fin 6) : Fin 2 := ⟨i.val%2,by omega⟩

abbrev PairId := Fin 3 × Fin 2

def pairNode (p : PairId) : TubeNode := .pair p.1 p.2

/-- The three distinct-type matched edges AB, AC, BC. -/
def mate (p : PairId) : PairId :=
  if p.1=0 then (if p.2=0 then (1,0) else (2,0))
  else if p.1=1 then (if p.2=0 then (0,0) else (2,1))
  else (if p.2=0 then (0,1) else (1,1))

/-- The remaining typed interface is deliberately explicit. It is a
conditional actual-graph statement: the geometric six-cycle tube
transport is not silently assumed to be certified. -/
structure FinalTube where
  emb : TubeNode ↪ V
  exits : ∀ p : PairId, ∀ v, G.Adj (emb (pairNode p)) v →
    v=emb (pairNode (mate p)) ∨ ∃ i a,branchType i=p.1 ∧ v=emb (.child i a)
  rootEdges : ∀ p : PairId, G.Adj (emb (pairNode p)) (emb (pairNode (mate p)))
  childIndependent : ∀ i a j b, ¬G.Adj (emb (.child i a)) (emb (.child j b))
  tripleAttach : ∀ i a, ∃ j, G.Adj (emb (.triple (branchParity i) a)) (emb (.child i j))
  spokeAttach : ∀ i a, G.Adj (emb (.spoke i)) (emb (.child i a))

namespace FinalTube

variable {G} (T : FinalTube G)

def pv (p : PairId) := T.emb (pairNode p)
def cv (i : Fin 6) (a : Fin 2) := T.emb (.child i a)
def tv (p a : Fin 2) := T.emb (.triple p a)
def children : Set V := {v | ∃ i a, v=T.cv i a}

theorem pv_inj : Function.Injective T.pv := by
  intro p q h
  have hh := T.emb.injective h
  rcases p with ⟨t,a⟩
  rcases q with ⟨u,b⟩
  simp only [pairNode,TubeNode.pair.injEq] at hh
  exact Prod.ext hh.1 hh.2

theorem pv_ne_cv (p : PairId) (i : Fin 6) (a : Fin 2) : T.pv p ≠ T.cv i a := by
  intro h
  have hh := T.emb.injective h
  cases hh

theorem children_independent : ∀ x∈T.children, ∀ y∈T.children, ¬G.Adj x y := by
  intro x hx y hy
  obtain ⟨i,a,rfl⟩ := hx
  obtain ⟨j,b,rfl⟩ := hy
  exact T.childIndependent i a j b

theorem edge_disjoint_children (p q : PairId) :
    Disjoint ({T.pv p,T.pv q}:Set V) T.children := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨i,a,rfl⟩ := hy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  exact hx.elim (fun h => T.pv_ne_cv p i a h.symm) (fun h => T.pv_ne_cv q i a h.symm)

theorem edge_exits (p q : PairId) (hp : mate p=q) (hq : mate q=p) :
    ∀ x∈({T.pv p,T.pv q}:Set V), ∀ y, G.Adj x y →
      y∈({T.pv p,T.pv q}:Set V) ∨ y∈T.children := by
  intro x hx y hxy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl
  · rcases T.exits p y hxy with h|⟨i,a,_,h⟩
    · left
      change y=T.pv (mate p) at h
      rw [hp] at h
      simp [h]
    · exact Or.inr ⟨i,a,h⟩
  · rcases T.exits q y hxy with h|⟨i,a,_,h⟩
    · left
      change y=T.pv (mate q) at h
      rw [hq] at h
      simp [h]
    · exact Or.inr ⟨i,a,h⟩

theorem child_type (p : PairId) (i : Fin 6) (a : Fin 2)
    (h : G.Adj (T.pv p) (T.cv i a)) : branchType i=p.1 := by
  rcases T.exits p (T.cv i a) h with h|⟨j,b,ht,he⟩
  · exact (T.pv_ne_cv (mate p) i a h.symm).elim
  · have hh := T.emb.injective he
    simp only [TubeNode.child.injEq] at hh
    rwa [hh.1]

def Block (i : Fin 6) : Prop :=
  ∃ a : Fin 2, G.Adj (T.pv (branchType i,0)) (T.cv i a) ∧
    G.Adj (T.pv (branchType i,1)) (T.cv i a)

/-- Common-child extraction for two specific disjoint matching edges. -/
theorem contact_block (hfar : ¬HasFarEdges G 4)
    (p q r s : PairId) (hpq : mate p=q) (hqp : mate q=p)
    (hrs : mate r=s) (hsr : mate s=r)
    (sep : p≠r ∧ p≠s ∧ q≠r ∧ q≠s)
    (t : Fin 3)
    (common : ∀ a∈({p,q}:Set PairId), ∀ b∈({r,s}:Set PairId),
      a.1=b.1 → a.1=t ∧ a.2≠b.2) :
    ∃ i : Fin 6, branchType i=t ∧ T.Block i := by
  have dis : Disjoint ({T.pv p,T.pv q}:Set V) ({T.pv r,T.pv s}:Set V) := by
    rw [Set.disjoint_left]
    intro x hx hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with h|h
    · exact sep.1 (T.pv_inj h)
    · exact sep.2.1 (T.pv_inj h)
    · exact sep.2.2.1 (T.pv_inj h)
    · exact sep.2.2.2 (T.pv_inj h)
  have e1 := T.rootEdges p
  have e2 := T.rootEdges r
  change G.Adj (T.pv p) (T.pv (mate p)) at e1
  change G.Adj (T.pv r) (T.pv (mate r)) at e2
  rw [hpq] at e1
  rw [hrs] at e2
  obtain ⟨a,ha,b,hb,y,hy,hya,hyb⟩ := no_far_common_child G hfar e1 e2 T.children dis
    (T.edge_disjoint_children p q) (T.edge_disjoint_children r s)
    (T.edge_exits p q hpq hqp) (T.edge_exits r s hrs hsr) T.children_independent
  obtain ⟨i,j,rfl⟩ := hy
  have preA : ∃ a'∈({p,q}:Set PairId), a=T.pv a' := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with h|h
    · exact ⟨p,by simp,h⟩
    · exact ⟨q,by simp,h⟩
  have preB : ∃ b'∈({r,s}:Set PairId), b=T.pv b' := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hb
    rcases hb with h|h
    · exact ⟨r,by simp,h⟩
    · exact ⟨s,by simp,h⟩
  obtain ⟨a',ha',rfl⟩ := preA
  obtain ⟨b',hb',rfl⟩ := preB
  have aT := T.child_type a' i j hya
  have bT := T.child_type b' i j hyb
  obtain ⟨ht,ne⟩ := common a' ha' b' hb' (aT.symm.trans bT)
  refine ⟨i,aT.trans ht,j,?_⟩
  rcases a' with ⟨ta,aa⟩
  rcases b' with ⟨tb,bb⟩
  change branchType i=ta at aT
  change branchType i=tb at bT
  change aa≠bb at ne
  subst ta
  subst tb
  fin_cases aa <;> fin_cases bb <;> simp_all

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Degree-three forbids attaching a third Z node to a child
which already meets both pair nodes and its spoke. -/
theorem no_triple_at_block (hdeg : ∀ v,(G.neighborFinset v).card≤3)
    {i : Fin 6} {a : Fin 2}
    (h0 : G.Adj (T.pv (branchType i,0)) (T.cv i a))
    (h1 : G.Adj (T.pv (branchType i,1)) (T.cv i a))
    (b : Fin 2) : ¬G.Adj (T.tv (branchParity i) b) (T.cv i a) := by
  intro he
  let s : Finset TubeNode := {.pair (branchType i) 0,.pair (branchType i) 1,
    .triple (branchParity i) b,.spoke i}
  have sc : s.card=4 := by simp [s]
  have sub : s.map T.emb ⊆ G.neighborFinset (T.cv i a) := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hv
    simp only [s,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · simpa [pv,pairNode] using h0.symm
    · simpa [pv,pairNode] using h1.symm
    · simpa [tv] using he.symm
    · rw [SimpleGraph.mem_neighborFinset]
      change G.Adj (T.emb (.child i a)) (T.emb (.spoke i))
      exact (T.spokeAttach i a).symm
  have c := card_le_card sub
  rw [card_map,sc] at c
  have := hdeg (T.cv i a)
  omega

theorem other_child (a b : Fin 2) (h : b≠a) : b=a.rev := by
  fin_cases a <;> fin_cases b <;> simp_all

theorem triple_other (hdeg : ∀ v,(G.neighborFinset v).card≤3)
    {i : Fin 6} {a : Fin 2}
    (h0 : G.Adj (T.pv (branchType i,0)) (T.cv i a))
    (h1 : G.Adj (T.pv (branchType i,1)) (T.cv i a))
    (b : Fin 2) : G.Adj (T.tv (branchParity i) b) (T.cv i a.rev) := by
  obtain ⟨c,hc⟩ := T.tripleAttach i b
  have ne : c≠a := by
    intro h
    subst c
    exact T.no_triple_at_block hdeg h0 h1 b hc
  have eq := other_child a c ne
  rwa [eq] at hc

/-- Actual four-cycle exclusion, the girth fragment consumed by the
final tube contradiction. -/
def FourCycleFree (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V, a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
    G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False

theorem blocks_separate_parity (hdeg : ∀ v,(G.neighborFinset v).card≤3)
    (h4 : FourCycleFree G) {i j : Fin 6} (ne : i≠j)
    (hi : T.Block i) (hj : T.Block j) : branchParity i≠branchParity j := by
  intro eq
  obtain ⟨a,ha0,ha1⟩ := hi
  obtain ⟨b,hb0,hb1⟩ := hj
  have h00 := T.triple_other hdeg ha0 ha1 0
  have h01 := T.triple_other hdeg ha0 ha1 1
  have h10 := T.triple_other hdeg hb0 hb1 0
  have h11 := T.triple_other hdeg hb0 hb1 1
  rw [←eq] at h10 h11
  apply h4 (T.tv (branchParity i) 0) (T.cv i a.rev)
    (T.tv (branchParity i) 1) (T.cv j b.rev)
  · intro he
    have hh := T.emb.injective he
    cases hh
  · intro he
    have hh := T.emb.injective he
    simp only [TubeNode.triple.injEq] at hh
    exact (by decide : (0:Fin 2)≠1) hh.2
  · intro he
    have hh := T.emb.injective he
    cases hh
  · intro he
    have hh := T.emb.injective he
    cases hh
  · intro he
    have hh := T.emb.injective he
    simp only [TubeNode.child.injEq] at hh
    exact ne hh.1
  · intro he
    have hh := T.emb.injective he
    cases hh
  · exact h00
  · exact h01.symm
  · exact h11
  · exact h10.symm

/-- Compressed final wiring contradiction. No graph automorphism is
required; the six coordinates are just simultaneous labels.
The full geometric tube adapter remains separate. -/
theorem tube_far (M : FinalTube G) (hdeg : ∀ v,(G.neighborFinset v).card≤3)
    (h4 : FourCycleFree G) : HasFarEdges G 4 := by
  classical
  by_contra hfar
  have b0 := M.contact_block hfar (0,0) (1,0) (0,1) (2,0)
    (by decide) (by decide) (by decide) (by decide) (by decide) 0 (by
      intro a ha b hb h
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> (norm_num at h; norm_num))
  have b1 := M.contact_block hfar (0,0) (1,0) (1,1) (2,1)
    (by decide) (by decide) (by decide) (by decide) (by decide) 1 (by
      intro a ha b hb h
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> (norm_num at h; norm_num))
  have b2 := M.contact_block hfar (0,1) (2,0) (1,1) (2,1)
    (by decide) (by decide) (by decide) (by decide) (by decide) 2 (by
      intro a ha b hb h
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> (norm_num at h; norm_num))
  obtain ⟨i,hi,bi⟩ := b0
  obtain ⟨j,hj,bj⟩ := b1
  obtain ⟨l,hl,bl⟩ := b2
  have ij : i≠j := by intro h; rw [h,hj] at hi; exact (by decide : (1:Fin 3)≠0) hi
  have il : i≠l := by intro h; rw [h,hl] at hi; exact (by decide : (2:Fin 3)≠0) hi
  have jl : j≠l := by intro h; rw [h,hl] at hj; exact (by decide : (2:Fin 3)≠1) hj
  have p := M.blocks_separate_parity hdeg h4 ij bi bj
  have q := M.blocks_separate_parity hdeg h4 il bi bl
  have r := M.blocks_separate_parity hdeg h4 jl bj bl
  have p' : (branchParity i).val≠(branchParity j).val := fun h => p (Fin.ext h)
  have q' : (branchParity i).val≠(branchParity l).val := fun h => q (Fin.ext h)
  have r' : (branchParity j).val≠(branchParity l).val := fun h => r (Fin.ext h)
  have hi' := (branchParity i).isLt
  have hj' := (branchParity j).isLt
  have hl' := (branchParity l).isLt
  omega

#print axioms short_walk_common_child
#print axioms no_far_common_child
#print axioms FinalTube.contact_block
#print axioms FinalTube.no_triple_at_block
#print axioms FinalTube.blocks_separate_parity
#print axioms FinalTube.tube_far

end FinalTube
end Erdos934Subcubic
