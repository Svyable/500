/- Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE. -/
import MixedGraph
import Seed

namespace SmallCutTwins

variable (p : Array Nat) (cut : Fin 32 → Bool)

/-- The spanning graph retaining a child edge exactly when its mask is false. -/
def keptGraph : SimpleGraph (Fin 32) :=
  SimpleGraph.fromRel (fun u v => u = parent32 p v ∧ cut v = false)

/-- The deleted parent edges as an actual undirected edge set. -/
def cutEdges : Set (Sym2 (Fin 32)) :=
  (SimpleGraph.fromRel (fun u v => u = parent32 p v ∧ cut v = true)).edgeSet

theorem parent_orient_unique (hroot : parent32 p 0 = 0)
    (hparent : ∀ v : Fin 32, v ≠ 0 → (parent32 p v).val < v.val)
    {u v : Fin 32} (hne : u ≠ v) (hu : u = parent32 p v) (hv : v = parent32 p u) :
    False := by
  have u0 : u ≠ 0 := by
    intro h
    have hv0 : v = 0 := hv.trans ((congrArg (parent32 p) h).trans hroot)
    exact hne (h.trans hv0.symm)
  have v0 : v ≠ 0 := by
    intro h
    have hu0 : u = 0 := hu.trans ((congrArg (parent32 p) h).trans hroot)
    exact hne (hu0.trans h.symm)
  have h₁ := hparent u u0
  have h₂ := hparent v v0
  rw [← hv] at h₁
  rw [← hu] at h₂
  exact (Nat.lt_asymm h₁ h₂)

/-- The computable mask graph is exactly ordinary undirected edge deletion. -/
theorem keptGraph_deleteEdges (hroot : parent32 p 0 = 0)
    (hparent : ∀ v : Fin 32, v ≠ 0 → (parent32 p v).val < v.val) :
    keptGraph p cut = (parentGraph p).deleteEdges (cutEdges p cut) := by
  ext u v
  rw [SimpleGraph.deleteEdges_adj]
  unfold cutEdges
  rw [SimpleGraph.mem_edgeSet]
  change (u ≠ v ∧ ((u = parent32 p v ∧ cut v = false) ∨
      (v = parent32 p u ∧ cut u = false))) ↔
    (u ≠ v ∧ (u = parent32 p v ∨ v = parent32 p u)) ∧
    ¬ (u ≠ v ∧ ((u = parent32 p v ∧ cut v = true) ∨
      (v = parent32 p u ∧ cut u = true)))
  by_cases hne : u ≠ v
  · have hcontra : ¬(u = parent32 p v ∧ v = parent32 p u) :=
      fun ⟨hu, hv⟩ => parent_orient_unique p hroot hparent hne hu hv
    cases cut u <;> cases cut v <;> simp [hne] <;> tauto
  · simp [hne]

def componentRepFuel : Nat → Fin 32 → Fin 32
  | 0, v => v
  | n + 1, v =>
    if v = 0 ∨ cut v = true then v else componentRepFuel n (parent32 p v)

def componentRep (v : Fin 32) : Fin 32 := componentRepFuel p cut 32 v

private theorem componentRepFuel_stable
    (hparent : ∀ v : Fin 32, v ≠ 0 → (parent32 p v).val < v.val)
    (n : Nat) (v : Fin 32) (h : v.val < n) :
    componentRepFuel p cut (n + 1) v = componentRepFuel p cut n v := by
  induction n generalizing v with
  | zero => omega
  | succ n ih =>
    by_cases hc : v = 0 ∨ cut v = true
    · simp [componentRepFuel, hc]
    · have h0 : v ≠ 0 := fun e => hc (Or.inl e)
      have hp := hparent v h0
      simp only [componentRepFuel, ite_eq_right hc]
      exact ih _ (by omega)

private theorem componentRep_up
    (hparent : ∀ v : Fin 32, v ≠ 0 → (parent32 p v).val < v.val)
    (v : Fin 32) (h0 : v ≠ 0) (hc : cut v = false) :
    componentRep p cut v = componentRep p cut (parent32 p v) := by
  have hp := hparent v h0
  have hv := v.isLt
  have h : ¬(v = 0 ∨ cut v = true) := by simp [h0, hc]
  change (if v = 0 ∨ cut v = true then v else componentRepFuel p cut 31 (parent32 p v))
      = componentRepFuel p cut 32 (parent32 p v)
  rw [ite_eq_right h]
  exact (componentRepFuel_stable p cut hparent 31 _ (by omega)).symm

private theorem componentRep_adj (hroot : parent32 p 0 = 0)
    (hparent : ∀ v : Fin 32, v ≠ 0 → (parent32 p v).val < v.val)
    {u v : Fin 32} (ha : (keptGraph p cut).Adj u v) :
    componentRep p cut u = componentRep p cut v := by
  obtain ⟨hne, h | h⟩ := ha
  · have h0 : v ≠ 0 := by
      intro e
      subst v
      exact hne (h.1.trans hroot)
    rw [h.1]
    exact (componentRep_up p cut hparent v h0 h.2).symm
  · have h0 : u ≠ 0 := by
      intro e
      subst u
      exact hne (h.1.trans hroot).symm
    rw [h.1]
    exact componentRep_up p cut hparent u h0 h.2

private theorem reaches_componentRep
    (hparent : ∀ v : Fin 32, v ≠ 0 → (parent32 p v).val < v.val)
    (v : Fin 32) : (keptGraph p cut).Reachable v (componentRep p cut v) := by
  have go (k : Nat) : ∀ v : Fin 32, v.val = k →
      (keptGraph p cut).Reachable v (componentRep p cut v) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hv
      by_cases hc : v = 0 ∨ cut v = true
      · have hr : componentRep p cut v = v := by
          change (if v = 0 ∨ cut v = true then v
            else componentRepFuel p cut 31 (parent32 p v)) = v
          rw [ite_eq_left hc]
        simpa only [hr] using
          (SimpleGraph.Reachable.rfl : (keptGraph p cut).Reachable v v)
      · have h0 : v ≠ 0 := fun e => hc (Or.inl e)
        have hcut : cut v = false := by
          cases h : cut v
          · rfl
          · exact False.elim (hc (Or.inr h))
        have hp := hparent v h0
        have ha : (keptGraph p cut).Adj v (parent32 p v) :=
          ⟨fun e => (Nat.ne_of_lt hp) (congrArg Fin.val e.symm), Or.inr ⟨rfl, hcut⟩⟩
        rw [componentRep_up p cut hparent v h0 hcut]
        exact ha.reachable.trans (ih _ (hv ▸ hp) _ rfl)
  exact go v.val v rfl

/-- Walking up uncut parent edges gives exactly the components of the
ordinary graph after undirected edge deletion. -/
theorem deleted_reachable_iff_componentRep (hroot : parent32 p 0 = 0)
    (hparent : ∀ v : Fin 32, v ≠ 0 → (parent32 p v).val < v.val)
    (u v : Fin 32) :
    ((parentGraph p).deleteEdges (cutEdges p cut)).Reachable u v ↔
      componentRep p cut u = componentRep p cut v := by
  rw [← keptGraph_deleteEdges p cut hroot hparent]
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | cons ha _ ih => exact (componentRep_adj p cut hroot hparent ha).trans ih
  · intro e
    have hu := reaches_componentRep p cut hparent u
    have hv := reaches_componentRep p cut hparent v
    rw [e] at hu
    exact hu.trans hv.symm

/-- If the bridge is deleted and the local cut budget is below the sum
of the two agreement orders, one seed pair stays inside its checked deck. -/
theorem crossed_bridge_low_side {a b c d r s : Nat}
    (h : a+b+c+d < r+s) : (a < r ∧ b < r) ∨ (c < s ∧ d < s) := by
  omega

#print axioms crossed_bridge_low_side
#print axioms keptGraph_deleteEdges
#print axioms deleted_reachable_iff_componentRep

/-- Encode an ordinary edge subset as a mask at the child endpoints. The root
has no parent edge and is never selected. -/
noncomputable def maskOfEdges (E : Set (Sym2 (Fin 32))) : Fin 32 → Bool := by
  classical
  exact fun v => decide (v ≠ 0 ∧ s(parent32 p v, v) ∈ E)

theorem parent_pair_mem_cutEdges (hroot : parent32 p 0 = 0)
    (hparent : ∀ v : Fin 32, v ≠ 0 → (parent32 p v).val < v.val)
    (v : Fin 32) (hv : v ≠ 0) :
    s(parent32 p v, v) ∈ cutEdges p cut ↔ cut v = true := by
  have hne : parent32 p v ≠ v := fun h =>
    (Nat.ne_of_lt (hparent v hv)) (congrArg Fin.val h)
  have hb : v ≠ parent32 p (parent32 p v) := fun h =>
    parent_orient_unique p hroot hparent hne rfl h
  rw [cutEdges, SimpleGraph.mem_edgeSet]
  change (parent32 p v ≠ v ∧
    ((parent32 p v = parent32 p v ∧ cut v = true) ∨
     (v = parent32 p (parent32 p v) ∧ cut (parent32 p v) = true))) ↔
    cut v = true
  simp [hne, hb]

/-- Every ordinary deleted-edge subset is realized by a parent mask. -/
theorem maskOfEdges_realizes (hroot : parent32 p 0 = 0)
    (hparent : ∀ v : Fin 32, v ≠ 0 → (parent32 p v).val < v.val)
    (E : Set (Sym2 (Fin 32))) (hE : E ⊆ (parentGraph p).edgeSet) :
    cutEdges p (maskOfEdges p E) = E := by
  classical
  ext e
  refine Sym2.inductionOn e ?_
  intro u v
  constructor
  · intro he
    rw [cutEdges, SimpleGraph.mem_edgeSet] at he
    obtain ⟨_, h | h⟩ := he
    · have hh : v ≠ 0 ∧ s(parent32 p v, v) ∈ E := by simpa [maskOfEdges] using h.2
      simpa only [← h.1] using hh.2
    · have hh : u ≠ 0 ∧ s(parent32 p u, u) ∈ E := by simpa [maskOfEdges] using h.2
      rw [← h.1, Sym2.eq_swap] at hh
      exact hh.2
  · intro he
    have ha := hE he
    rw [SimpleGraph.mem_edgeSet] at ha
    obtain ⟨hne, h | h⟩ := ha
    · have h0 : v ≠ 0 := fun hv => hne (h.trans ((congrArg (parent32 p) hv).trans hroot) |>.trans hv.symm)
      rw [h]
      apply (parent_pair_mem_cutEdges p (maskOfEdges p E) hroot hparent v h0).2
      simpa [maskOfEdges, h0, ← h] using he
    · have h0 : u ≠ 0 := fun hu => hne (h.trans ((congrArg (parent32 p) hu).trans hroot) |>.trans hu.symm).symm
      rw [h, Sym2.eq_swap]
      apply (parent_pair_mem_cutEdges p (maskOfEdges p E) hroot hparent u h0).2
      have he' : s(v, u) ∈ E := by rw [Sym2.eq_swap]; exact he
      simpa [maskOfEdges, h0, ← h] using he'

/-- With the root bit fixed, the encoding also recovers the original mask. -/
theorem maskOfEdges_recovers (hroot : parent32 p 0 = 0)
    (hparent : ∀ v : Fin 32, v ≠ 0 → (parent32 p v).val < v.val)
    (hcut : cut 0 = false) : maskOfEdges p (cutEdges p cut) = cut := by
  classical
  funext v
  by_cases hv : v = 0
  · subst v
    simp [maskOfEdges, hcut]
  · have hmem := parent_pair_mem_cutEdges p cut hroot hparent v hv
    cases hc : cut v <;> simp [maskOfEdges, hv, hmem, hc]

#print axioms maskOfEdges_realizes
#print axioms maskOfEdges_recovers

/-- The cut grade counts actual undirected edges, once each. -/
noncomputable def selectedChildrenEquivCutEdges
    (hroot : parent32 p 0 = 0)
    (hparent : ∀ v : Fin 32, v ≠ 0 → (parent32 p v).val < v.val) :
    {v : Fin 32 // v ≠ 0 ∧ cut v = true} ≃ ↥(cutEdges p cut) := by
  classical
  let f : {v : Fin 32 // v ≠ 0 ∧ cut v = true} → ↥(cutEdges p cut) :=
    fun v => ⟨s(parent32 p v.val, v.val),
      (parent_pair_mem_cutEdges p cut hroot hparent v.val v.property.1).2 v.property.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro u v h
    apply Subtype.ext
    have e := congrArg Subtype.val h
    change s(parent32 p u.val, u.val) = s(parent32 p v.val, v.val) at e
    rcases Sym2.eq_iff.mp e with h' | h'
    · exact h'.2
    · by_cases huv : u.val = v.val
      · exact huv
      · exact (parent_orient_unique p hroot hparent huv h'.2 h'.1.symm).elim
  · rintro ⟨e, he⟩
    revert he
    refine Sym2.inductionOn e ?_
    intro u v he
    have hv := he
    rw [cutEdges, SimpleGraph.mem_edgeSet] at hv
    obtain ⟨hne, h | h⟩ := hv
    · have h0 : v ≠ 0 := by
        intro e
        subst v
        exact hne (h.1.trans hroot)
      refine ⟨⟨v,h0,h.2⟩, Subtype.ext ?_⟩
      change s(parent32 p v, v) = s(u,v)
      rw [← h.1]
    · have h0 : u ≠ 0 := by
        intro e
        subst u
        exact hne (h.1.trans hroot).symm
      refine ⟨⟨u,h0,h.2⟩, Subtype.ext ?_⟩
      change s(parent32 p u, u) = s(u,v)
      rw [← h.1, Sym2.eq_swap]

theorem cut_grade_eq_edge_count
    (hroot : parent32 p 0 = 0)
    (hparent : ∀ v : Fin 32, v ≠ 0 → (parent32 p v).val < v.val) :
    Nat.card {v : Fin 32 // v ≠ 0 ∧ cut v = true} = Nat.card ↥(cutEdges p cut) :=
  Nat.card_congr (selectedChildrenEquivCutEdges p cut hroot hparent)

/-- Counting the vertices of a representative fiber counts exactly the
ordinary undirected connected component of the corresponding vertex. -/
theorem representative_fiber_eq_component_count
    (hroot : parent32 p 0 = 0)
    (hparent : ∀ v : Fin 32, v ≠ 0 → (parent32 p v).val < v.val)
    (v : Fin 32) :
    Nat.card {w : Fin 32 // ((parentGraph p).deleteEdges (cutEdges p cut)).Reachable v w} =
    Nat.card {w : Fin 32 // componentRep p cut w = componentRep p cut v} := by
  refine Nat.card_congr
    { toFun := fun w => ⟨w.val, ((deleted_reachable_iff_componentRep p cut hroot hparent v w.val).1
        w.property).symm⟩,
      invFun := fun w => ⟨w.val, (deleted_reachable_iff_componentRep p cut hroot hparent v w.val).2
        w.property.symm⟩,
      left_inv := fun _ => rfl,
      right_inv := fun _ => rfl }

#print axioms cut_grade_eq_edge_count
#print axioms representative_fiber_eq_component_count

/-- Local parent steps commute with the embedding into the ordinary tree.
The local root is not forced to stay a global root: the global representative
of its image is used, so this covers both settings of the bridge edge. -/
theorem representative_of_embedded_block
    (hparent : ∀ v : Fin 32, v ≠ 0 → (parent32 p v).val < v.val)
    (q : Array Nat) (localCuts : List Nat) (emb : Nat → Fin 32)
    (desc : ∀ v, v < q.size → v ≠ 0 → q[v]! < v)
    (embed_parent : ∀ v, v < q.size → v ≠ 0 →
      emb v ≠ 0 ∧ parent32 p (emb v) = emb q[v]! ∧ cut (emb v) = localCuts.contains v)
    (fuel v : Nat) (hv : v < q.size) (hf : v < fuel) :
    componentRep p cut (emb v) =
      componentRep p cut (emb (component q localCuts fuel v)) := by
  induction fuel generalizing v with
  | zero => omega
  | succ fuel ih =>
    by_cases h0 : v = 0
    · simp [component, h0]
    · cases hmem : localCuts.contains v with
      | true =>
        have hm : v ∈ localCuts := by simpa using hmem
        simp [component, h0, hm]
      | false =>
        have hm : v ∉ localCuts := by simpa using hmem
        have hp := desc v hv h0
        obtain ⟨hglobal, he, hcut⟩ := embed_parent v hv h0
        have hc : cut (emb v) = false := hcut.trans hmem
        rw [componentRep_up p cut hparent _ hglobal hc, he]
        simpa [component, h0, hm] using ih q[v]! (by omega) (by omega)

#print axioms representative_of_embedded_block

end SmallCutTwins
