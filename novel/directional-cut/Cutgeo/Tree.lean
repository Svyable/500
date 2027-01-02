/-
Copyright (c) 2027 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Cutgeo.Directional

/-!
# Exactness of the cut relaxation on trees

Let `G` be a finite tree carrying the network. An edge `e` *splits* a group `S` when two
members of `S` are disconnected in `G - e`; the *edge demand* `De e` is the total size of
the groups it splits.

* `tree_feasible`: the allocation `c = De` satisfies every cut inequality.
* `tree_lower`: every cut-feasible allocation has `De e ≤ c e` on each tree edge.
  The cut used is the component of one endpoint in `G - e`; only `e` crosses it.
* `tree_optimum`: for nonnegative costs the relaxation optimum is exactly `∑ₑ wₑ Deₑ`,
  and it equals `∑ᵢ bᵢ w(Fᵢ)`, where `Fᵢ` is the set of edges that split `Sᵢ`.
* `splits_iff_mem_path`: `Fᵢ` is exactly the union of the tree paths between members of
  `Sᵢ` (the spanning subtree of `Sᵢ`). `splits_needed`: every subgraph that connects `Sᵢ`
  contains all of `Fᵢ`. So delivering each group along its spanning subtree uses exactly
  the capacity `De`, and no smaller capacity on any edge is cut-feasible.
-/

open Finset SimpleGraph

namespace Cutgeo.Tree

variable {V : Type*} {G : SimpleGraph V}

/-- A walk that avoids `e` survives the deletion of `e`. -/
lemma reach_of_notMem {e : Sym2 V} : ∀ {a b : V} (q : G.Walk a b), e ∉ q.edges →
    (G.deleteEdges {e}).Reachable a b
  | _, _, .nil, _ => Reachable.refl _
  | _, _, .cons h q, he => by
    rw [Walk.edges_cons, List.mem_cons, not_or] at he
    have hadj : (G.deleteEdges {e}).Adj _ _ :=
      deleteEdges_adj.2 ⟨h, fun h' => he.1 (Set.mem_singleton_iff.1 h').symm⟩
    exact hadj.reachable.trans (reach_of_notMem q he.2)

/-- In an acyclic graph, a path leaving `A` crosses `A` along an edge whose deletion
separates the path's endpoints. -/
lemma exists_cross (hT : G.IsAcyclic) (A : Set V) : ∀ {u v : V} (p : G.Walk u v),
    p.IsPath → u ∈ A → v ∉ A → ∃ x y, G.Adj x y ∧ x ∈ A ∧ y ∉ A ∧ s(x, y) ∈ p.edges ∧
      ¬ (G.deleteEdges {s(x, y)}).Reachable u v
  | _, _, .nil, _, hu, hv => absurd hu hv
  | u, v, .cons (v := w) h q, hp, hu, hv => by
    rw [Walk.cons_isPath_iff] at hp
    have hnot : s(u, w) ∉ q.edges := fun hm => hp.2 (q.fst_mem_support_of_mem_edges hm)
    by_cases hw : w ∈ A
    · obtain ⟨x, y, hxy, hx, hy, hmem, hsep⟩ := exists_cross hT A q hp.1 hw hv
      refine ⟨x, y, hxy, hx, hy, by simp [hmem], fun hr => hsep ?_⟩
      have hne : s(u, w) ≠ s(x, y) := fun heq => hnot (heq ▸ hmem)
      have hadj : (G.deleteEdges {s(x, y)}).Adj u w :=
        deleteEdges_adj.2 ⟨h, fun h' => hne (Set.mem_singleton_iff.1 h')⟩
      exact hadj.reachable.symm.trans hr
    · refine ⟨u, w, h, hu, hw, by simp, fun hr => ?_⟩
      have hb := isAcyclic_iff_forall_adj_isBridge.mp hT h
      rw [isBridge_iff] at hb
      exact hb (hr.trans (reach_of_notMem q hnot).symm)

/-- Deleting one edge `s(x, y)` of a connected graph leaves every vertex reachable from
`x` or from `y`. -/
lemma reach_or_reach {x y : V} : ∀ {z : V}, G.Walk z x →
    (G.deleteEdges {s(x, y)}).Reachable x z ∨ (G.deleteEdges {s(x, y)}).Reachable y z
  | _, .nil => Or.inl (Reachable.refl _)
  | z, .cons (v := w) h q => by
    by_cases he : s(z, w) = s(x, y)
    · rcases Sym2.eq_iff.1 he with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl (Reachable.refl _)
      · exact Or.inr (Reachable.refl _)
    · have hadj : (G.deleteEdges {s(x, y)}).Adj w z :=
        deleteEdges_adj.2 ⟨h.symm, fun h' => he (by rw [Sym2.eq_swap]; exact h')⟩
      rcases reach_or_reach q with hr | hr
      · exact Or.inl (hr.trans hadj.reachable)
      · exact Or.inr (hr.trans hadj.reachable)

/-- Edge `e` splits `S`: two members of `S` are disconnected in `G - e`. -/
def EdgeSplits (G : SimpleGraph V) (e : Sym2 V) (S : Finset V) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, ¬ (G.deleteEdges {e}).Reachable u v

/-- Edge `e` crosses the cut `A`. -/
def Crosses (A : Set V) (e : Sym2 V) : Prop := ∃ a b, e = s(a, b) ∧ a ∈ A ∧ b ∉ A

variable [Fintype V] [DecidableRel G.Adj] {I : Type*} [Fintype I]

open scoped Classical in
/-- Total size of the groups split by `e`. -/
noncomputable def De (G : SimpleGraph V) (S : I → Finset V) (b : I → ℝ) (e : Sym2 V) : ℝ :=
  ∑ i, if EdgeSplits G e (S i) then b i else 0

open scoped Classical in
/-- Capacity of the tree network crossing `A`. -/
noncomputable def capCross (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → ℝ)
    (A : Set V) : ℝ :=
  ∑ e ∈ G.edgeFinset.filter (Crosses A), c e

open scoped Classical in
/-- **Sufficiency.** The edge demands are cut-feasible on a tree (sizes `b ≥ 0`). -/
theorem tree_feasible (hT : G.IsTree) (S : I → Finset V) (b : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    (A : Set V) : demand S b A ≤ capCross G (De G S b) A := by
  classical
  unfold demand capCross De
  rw [sum_comm]
  refine sum_le_sum (fun i _ => ?_)
  split_ifs with hs
  · obtain ⟨⟨u, hu, huA⟩, ⟨v, hv, hvA⟩⟩ := hs
    obtain ⟨p⟩ := hT.connected.preconnected u v
    obtain ⟨x, y, hxy, hx, hy, _, hsep⟩ :=
      exists_cross hT.isAcyclic A p.bypass p.bypass_isPath huA hvA
    have hmem : s(x, y) ∈ G.edgeFinset.filter (Crosses A) :=
      mem_filter.2 ⟨mem_edgeFinset.2 hxy, x, y, rfl, hx, hy⟩
    have hsp : EdgeSplits G s(x, y) (S i) := ⟨u, hu, v, hv, hsep⟩
    calc b i = if EdgeSplits G s(x, y) (S i) then b i else 0 := by
          simp only [hsp, ↓reduceIte]
      _ ≤ _ := single_le_sum (f := fun e => if EdgeSplits G e (S i) then b i else 0)
          (fun e _ => by split_ifs <;> simp [hb i]) hmem
  · exact sum_nonneg (fun e _ => by split_ifs <;> simp [hb i])

/-- Component of `x` after deleting `s(x, y)`. -/
def side (G : SimpleGraph V) (x y : V) : Set V := {z | (G.deleteEdges {s(x, y)}).Reachable x z}

omit [Fintype V] [DecidableRel G.Adj] in
lemma splits_side_iff (hT : G.IsTree) {x y : V} (S : Finset V) :
    Splits (side G x y) S ↔ EdgeSplits G s(x, y) S := by
  unfold Splits EdgeSplits side
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨u, hu, hxu⟩, ⟨v, hv, hxv⟩⟩
    exact ⟨u, hu, v, hv, fun h => hxv (hxu.trans h)⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    obtain ⟨pu⟩ := hT.connected.preconnected u x
    obtain ⟨pv⟩ := hT.connected.preconnected v x
    rcases reach_or_reach (y := y) pu with hxu | hyu <;>
      rcases reach_or_reach (y := y) pv with hxv | hyv
    · exact absurd (hxu.symm.trans hxv) huv
    · exact ⟨⟨u, hu, hxu⟩, ⟨v, hv, fun h => huv (hxu.symm.trans h)⟩⟩
    · exact ⟨⟨v, hv, hxv⟩, ⟨u, hu, fun h => huv (h.symm.trans hxv)⟩⟩
    · exact absurd (hyu.symm.trans hyv) huv

open scoped Classical in
lemma cross_side (hT : G.IsTree) {x y : V} (hxy : G.Adj x y) :
    G.edgeFinset.filter (Crosses (side G x y)) = {s(x, y)} := by
  ext f
  simp only [mem_filter, mem_edgeFinset, mem_singleton]
  constructor
  · rintro ⟨hf, a, b', rfl, ha, hb'⟩
    by_contra hne
    exact hb' (show (G.deleteEdges {s(x, y)}).Reachable x b' from
      ha.trans (deleteEdges_adj.2 ⟨hf, fun h => hne (Set.mem_singleton_iff.1 h)⟩).reachable)
  · rintro rfl
    have hb := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hxy
    rw [isBridge_iff] at hb
    exact ⟨hxy, x, y, rfl, Reachable.refl _, hb⟩

open scoped Classical in
/-- **Necessity.** Every cut-feasible allocation carries at least `De e` on each tree edge. -/
theorem tree_lower (hT : G.IsTree) (S : I → Finset V) (b : I → ℝ) (c : Sym2 V → ℝ)
    (hfeas : ∀ A : Set V, demand S b A ≤ capCross G c A) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    De G S b e ≤ c e := by
  induction e using Sym2.ind with
  | _ x y =>
  have hxy : G.Adj x y := he
  have h := hfeas (side G x y)
  unfold capCross at h
  rw [cross_side hT hxy, sum_singleton] at h
  unfold demand at h
  unfold De
  simpa only [splits_side_iff hT] using h

open scoped Classical in
/-- **Tree optimum.** With nonnegative costs, `c = De` is cut-feasible and no feasible
allocation is cheaper; its cost is `∑ᵢ bᵢ w(Fᵢ)` with `Fᵢ` the edges splitting `Sᵢ`. -/
theorem tree_optimum (hT : G.IsTree) (S : I → Finset V) (b : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    (w : Sym2 V → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (∀ A, demand S b A ≤ capCross G (De G S b) A) ∧
    (∀ c : Sym2 V → ℝ, (∀ A, demand S b A ≤ capCross G c A) →
      ∑ e ∈ G.edgeFinset, w e * De G S b e ≤ ∑ e ∈ G.edgeFinset, w e * c e) ∧
    ∑ e ∈ G.edgeFinset, w e * De G S b e =
      ∑ i, b i * ∑ e ∈ G.edgeFinset.filter (fun e => EdgeSplits G e (S i)), w e := by
  refine ⟨tree_feasible hT S b hb, fun c hc => ?_, ?_⟩
  · exact sum_le_sum (fun e he =>
      mul_le_mul_of_nonneg_left (tree_lower hT S b c hc (mem_edgeFinset.1 he)) (hw e))
  · unfold De
    simp_rw [mul_sum, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun e _ => ?_))
    split_ifs <;> ring

omit [Fintype V] [DecidableRel G.Adj] in
/-- **Spanning subtree.** On a tree, `e` splits `S` iff `e` lies on the path between two
members of `S`. -/
theorem splits_iff_mem_path (hT : G.IsTree) (e : Sym2 V) (S : Finset V) :
    EdgeSplits G e S ↔ ∃ u ∈ S, ∃ v ∈ S, ∃ p : G.Walk u v, p.IsPath ∧ e ∈ p.edges := by
  classical
  constructor
  · rintro ⟨u, hu, v, hv, huv⟩
    obtain ⟨p⟩ := hT.connected.preconnected u v
    refine ⟨u, hu, v, hv, p.bypass, p.bypass_isPath, ?_⟩
    by_contra hne
    exact huv (reach_of_notMem _ hne)
  · rintro ⟨u, hu, v, hv, p, hp, hep⟩
    refine ⟨u, hu, v, hv, fun hr => ?_⟩
    obtain ⟨q⟩ := hr
    let q' : G.Walk u v := q.bypass.mapLe (deleteEdges_le _)
    have hq' : q'.IsPath := q.bypass_isPath.mapLe _
    have heq : (⟨q', hq'⟩ : G.Path u v) = ⟨p, hp⟩ :=
      (hT.isAcyclic.subsingleton_path u v).elim _ _
    have hpq : p = q' := (congrArg Subtype.val heq).symm
    have he' : e ∈ q.bypass.edges := by
      have : e ∈ q'.edges := hpq ▸ hep
      simpa [q', Walk.edges_mapLe_eq_edges] using this
    have := q.bypass.edges_subset_edgeSet he'
    simp [edgeSet_deleteEdges] at this

omit [Fintype V] [DecidableRel G.Adj] in
/-- **Each group needs all of its spanning subtree.** A subgraph connecting `S` contains
every edge that splits `S`. -/
theorem splits_needed (H : SimpleGraph V) (hH : H ≤ G) (S : Finset V)
    (hconn : ∀ u ∈ S, ∀ v ∈ S, H.Reachable u v) {e : Sym2 V} (he : EdgeSplits G e S) :
    e ∈ H.edgeSet := by
  obtain ⟨u, hu, v, hv, huv⟩ := he
  by_contra hne
  apply huv
  refine (hconn u hu v hv).mono ?_
  intro a b hab
  refine deleteEdges_adj.2 ⟨hH hab, fun h => hne ?_⟩
  rw [← Set.mem_singleton_iff.1 h]
  exact hab

end Cutgeo.Tree
