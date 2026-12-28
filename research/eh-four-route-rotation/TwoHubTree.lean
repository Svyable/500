import RotationCover

/-! Structural certificate for the explicit two-hub rotation family.
The parent map orients every genuine edge towards its earlier spine or
arm vertex. Together with connectivity and finite cardinality this
proves the graph is a tree. The degree bound uses explicit three-point
covers of all neighborhoods. -/

namespace RotationCover.TwoHub

open SimpleGraph Finset Relation

def root (L : ℕ) : Node L := core ⟨0,by omega⟩
def prev {L : ℕ} (i : Fin (L+1)) : Fin (L+1) := ⟨i.val-1,by have := i.isLt; omega⟩
def next {L : ℕ} (i : Fin (L+1)) : Fin (L+1) := ⟨min (i.val+1) L,by omega⟩

def parent {L : ℕ} : Node L → Node L
  | .inl i => core (prev i)
  | .inr (i,false) => core (hubIndex L i)
  | .inr (i,true) => middle i

theorem core_ne_root {L : ℕ} {i : Fin (L+1)} (hi : 0 < i.val) :
    core i ≠ root L := by
  intro e
  have ee : i = (⟨0,by omega⟩ : Fin (L+1)) := Sum.inl.inj e
  have h := congrArg Fin.val ee
  change i.val = 0 at h
  omega

theorem parent_adj {L : ℕ} {v : Node L} (hv : v≠root L) :
    (graph L).Adj v (parent v) := by
  cases v with
  | inl i =>
    have hi : 0 < i.val := by
      by_contra! h
      apply hv
      exact congrArg (fun j : Fin (L+1) => core j) (Fin.ext (by change i.val = 0; omega))
    change i.val+1 = (prev i).val ∨ (prev i).val+1=i.val
    right
    simp only [prev]
    omega
  | inr t =>
    rcases t with ⟨i,b⟩
    cases b <;> simp [graph,adjacency,parent,core,middle]

/-- Every edge is oriented by the parent relation. -/
theorem parent_orient {L : ℕ} {v w : Node L} (h : (graph L).Adj v w) :
    (v≠root L ∧ parent v=w) ∨ (w≠root L ∧ parent w=v) := by
  cases v with
  | inl i =>
    cases w with
    | inl j =>
      change i.val+1=j.val ∨ j.val+1=i.val at h
      rcases h with h | h
      · right
        exact ⟨core_ne_root (i := j) (by omega),
          congrArg (fun k : Fin (L+1) => core k) (Fin.ext (by simp only [prev]; omega))⟩
      · left
        exact ⟨core_ne_root (by omega),
          congrArg (fun k : Fin (L+1) => core k) (Fin.ext (by simp only [prev]; omega))⟩
    | inr t =>
      rcases t with ⟨j,b⟩
      change i=hubIndex L j ∧ b=false at h
      obtain ⟨rfl,rfl⟩ := h
      right
      simp [parent,root,core]
  | inr t =>
    rcases t with ⟨i,b⟩
    cases w with
    | inl j =>
      change j=hubIndex L i ∧ b=false at h
      obtain ⟨rfl,rfl⟩ := h
      left
      simp [parent,root,core]
    | inr u =>
      rcases u with ⟨j,c⟩
      change i=j ∧ b≠c at h
      obtain ⟨rfl,hbc⟩ := h
      cases b <;> cases c <;> simp [parent,middle,root,core] at hbc ⊢

theorem route_reachable {L : ℕ} {x y v w : Node L}
    (h : Route (graph L) x y v w) : (graph L).Reachable v w := by
  induction h with
  | refl => exact .rfl
  | tail _ hs ih => exact ih.trans hs.1.reachable

theorem graph_connected (L : ℕ) : (graph L).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨root L,?_⟩
  intro v
  cases v with
  | inl i =>
    exact route_reachable (spine_route L 0 1 i.val (by have := i.isLt; omega))
  | inr t =>
    rcases t with ⟨i,b⟩
    have hh : (graph L).Reachable (root L) (core (hubIndex L i)) :=
      route_reachable (spine_route L 0 1 (hubIndex L i).val (by
        have := (hubIndex L i).isLt
        omega))
    have ha : (graph L).Adj (core (hubIndex L i)) (middle i) := by
      simp [graph,adjacency,core,middle]
    have hb : (graph L).Adj (middle i) (leaf i) := by
      simp [graph,adjacency,middle,leaf]
    cases b
    · exact hh.trans ha.reachable
    · exact (hh.trans ha.reachable).trans hb.reachable

/-- The parent edges, one per nonroot vertex, cover the whole edge set. -/
theorem edge_card_le (L : ℕ) : Nat.card (graph L).edgeSet ≤ L+8 := by
  classical
  let S : Finset (Node L) := univ.erase (root L)
  let f : S → (graph L).edgeSet := fun v =>
    ⟨s(v.val,parent v.val),(mem_edgeSet (graph L)).mpr (parent_adj (mem_erase.mp v.prop).1)⟩
  have hf : Function.Surjective f := by
    rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | hf v w =>
      obtain h | h := parent_orient ((mem_edgeSet (graph L)).mp he)
      · refine ⟨⟨v,mem_erase.mpr ⟨h.1,mem_univ _⟩⟩,?_⟩
        apply Subtype.ext
        change s(v,parent v)=s(v,w)
        rw [h.2]
      · refine ⟨⟨w,mem_erase.mpr ⟨h.1,mem_univ _⟩⟩,?_⟩
        apply Subtype.ext
        change s(w,parent w)=s(v,w)
        rw [h.2,Sym2.eq_swap]
  let : Fintype (graph L).edgeSet := Fintype.ofFinite _
  have h := Fintype.card_le_of_surjective f hf
  rw [Fintype.card_coe] at h
  have hS : S.card = L+8 := by
    dsimp [S]
    rw [card_erase_of_mem (mem_univ _),card_univ,vertex_count]
    omega
  rw [hS] at h
  simpa only [Nat.card_eq_fintype_card] using h

/-- The rotating two-hub graph is genuinely a tree for every spine length. -/
theorem graph_tree (L : ℕ) : (graph L).IsTree := by
  have hc := graph_connected L
  have he := edge_card_le L
  have hl := hc.card_vert_le_card_edgeSet_add_one
  have hv : Nat.card (Node L)=L+9 := by
    rw [Nat.card_eq_fintype_card,vertex_count]
  exact (isTree_iff_connected_and_card).mpr ⟨hc,by omega⟩

private theorem neighbor_bound {L : ℕ} {v : Node L} (S : Finset (Node L))
    (hS : S.card≤3) (hin : ∀ w, (graph L).Adj v w → w∈S) :
    Nat.card ((graph L).neighborSet v) ≤3 := by
  classical
  let : Fintype ((graph L).neighborSet v) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
  exact (card_le_card (fun w hw => hin w ((mem_neighborFinset _ _ _).mp hw))).trans hS

/-- For positive spine length every vertex has at most three neighbors,
so the rotating family cannot contain the degree-four illustrated gadget. -/
theorem subcubic {L : ℕ} (hL : 0<L) (v : Node L) :
    Nat.card ((graph L).neighborSet v) ≤3 := by
  classical
  cases v with
  | inl i =>
    by_cases hi : i.val=0
    · let j₁ : Fin (L+1) := ⟨1,by omega⟩
      apply neighbor_bound {core j₁,middle 0,middle 1} card_le_three
      intro w hw
      cases w with
      | inl j =>
        change i.val+1=j.val ∨ j.val+1=i.val at hw
        have he : j=j₁ := Fin.ext (by dsimp [j₁]; omega)
        rw [he]
        simp [core]
      | inr t =>
        rcases t with ⟨j,b⟩
        change i=hubIndex L j ∧ b=false at hw
        have hv := congrArg Fin.val hw.1
        change i.val=(if j.val<2 then 0 else L) at hv
        have hj : j.val<2 := by
          by_contra! h
          rw [ite_eq_right (by omega : ¬ j.val < 2), hi] at hv
          omega
        have hj' : j=0 ∨ j=1 := by
          fin_cases j <;> norm_num at * <;> simp_all
        obtain rfl | rfl := hj' <;> rw [hw.2] <;> simp [middle]
    · by_cases hi' : i.val=L
      · apply neighbor_bound {core (prev i),middle 2,middle 3} card_le_three
        intro w hw
        cases w with
        | inl j =>
          change i.val+1=j.val ∨ j.val+1=i.val at hw
          have he : j=prev i := Fin.ext (by
            have hj := j.isLt
            simp only [prev]
            omega)
          rw [he]
          simp [core]
        | inr t =>
          rcases t with ⟨j,b⟩
          change i=hubIndex L j ∧ b=false at hw
          have hv := congrArg Fin.val hw.1
          change i.val=(if j.val<2 then 0 else L) at hv
          have hj : 2≤j.val := by
            by_contra! h
            rw [ite_eq_left (by omega : j.val < 2), hi'] at hv
            omega
          have hj' : j=2 ∨ j=3 := by
            fin_cases j <;> norm_num at * <;> simp_all
          obtain rfl | rfl := hj' <;> rw [hw.2] <;> simp [middle]
      · apply neighbor_bound {core (prev i),core (next i)}
          (card_le_two.trans (by decide))
        intro w hw
        cases w with
        | inl j =>
          change i.val+1=j.val ∨ j.val+1=i.val at hw
          rcases hw with h | h
          · have he : j=next i := Fin.ext (by
              have hj := j.isLt
              simp only [next]
              omega)
            rw [he]
            simp [core]
          · have he : j=prev i := Fin.ext (by simp only [prev]; omega)
            rw [he]
            simp [core]
        | inr t =>
          rcases t with ⟨j,b⟩
          change i=hubIndex L j ∧ b=false at hw
          have hv := congrArg Fin.val hw.1
          change i.val=(if j.val<2 then 0 else L) at hv
          split_ifs at hv <;> contradiction
  | inr t =>
    rcases t with ⟨i,b⟩
    apply neighbor_bound {core (hubIndex L i),middle i,leaf i} card_le_three
    intro w hw
    cases w with
    | inl j =>
      change j=hubIndex L i ∧ b=false at hw
      rw [hw.1]
      simp [core]
    | inr t =>
      rcases t with ⟨j,c⟩
      change i=j ∧ b≠c at hw
      obtain ⟨rfl,hbc⟩ := hw
      cases c <;> simp [middle,leaf]

/-- The book-ready family theorem packages the actual rotation together
with verified tree structure, exact order and the subcubic bound. -/
theorem rotating_subcubic_tree {L : ℕ} (hL : 0<L) :
    (graph L).IsTree ∧ Rotates (graph L) ∧
      Fintype.card (Node L)=L+9 ∧
      ∀ v, Nat.card ((graph L).neighborSet v)≤3 :=
  ⟨graph_tree L,rotates_family L,vertex_count L,subcubic hL⟩

end RotationCover.TwoHub

#print axioms RotationCover.TwoHub.core_ne_root
#print axioms RotationCover.TwoHub.parent_adj
#print axioms RotationCover.TwoHub.parent_orient
#print axioms RotationCover.TwoHub.route_reachable
#print axioms RotationCover.TwoHub.graph_connected
#print axioms RotationCover.TwoHub.edge_card_le
#print axioms RotationCover.TwoHub.graph_tree
#print axioms RotationCover.TwoHub.subcubic
#print axioms RotationCover.TwoHub.rotating_subcubic_tree
