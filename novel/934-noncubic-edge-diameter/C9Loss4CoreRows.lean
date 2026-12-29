/- Copyright 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9Loss4Semantics
@[expose] public section

namespace C9Loss4

theorem length_addEdge (g : Graph) (u v : Nat) :
    (addEdge g u v).length = g.length := by
  simp [addEdge]

theorem length_addEdges (g : Graph) (es : List Edge) :
    (addEdges g es).length = g.length := by
  induction es generalizing g with
  | nil => rfl
  | cons e es ih =>
    change (addEdges (addEdge g e.1 e.2) es).length = g.length
    rw [ih,length_addEdge]

theorem row_addEdges_iff (g : Graph) (es : List Edge) (a b : Nat)
    (hvalid : ∀ e ∈ es, e.1 < g.length ∧ e.2 < g.length ∧ e.1 ≠ e.2) :
    ((addEdges g es).getD a 0).testBit b = true ↔
      (g.getD a 0).testBit b = true ∨
        ∃ e ∈ es, (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1) := by
  induction es generalizing g with
  | nil => simp [addEdges]
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    have hc := hvalid (u,v) (by simp)
    have ht : ∀ e ∈ es, e.1 < (addEdge g u v).length ∧
        e.2 < (addEdge g u v).length ∧ e.1 ≠ e.2 := by
      intro e he
      rw [length_addEdge]
      exact hvalid e (by simp [he])
    change ((addEdges (addEdge g u v) es).getD a 0).testBit b = true ↔ _
    rw [ih _ ht,row_addEdge_iff g u v a b hc.1 hc.2.1 hc.2.2]
    constructor
    · rintro ((h|h|h)|⟨e,he,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(u,v),by simp,Or.inl h⟩
      · exact Or.inr ⟨(u,v),by simp,Or.inr h⟩
      · exact Or.inr ⟨e,by simp [he],h⟩
    · rintro (h|⟨e,he,h⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp he with rfl|he
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨e,he,h⟩

def coreEdges (f : Frame) : List Edge :=
  let cyc := (List.range 9).map (fun i => (i,(i+1)%9))
  let spokes := (List.range 9).map (fun i => (i,9+indexOf (labels f) (rep f i)))
  let children := (List.range 10).flatMap (fun u =>
    ((parents f).getD u []).map (fun p => (16+u,9+indexOf (labels f) p)))
  cyc ++ spokes ++ children

theorem core_as_addEdges (f : Frame) :
    core f = addEdges (List.replicate 32 0) (coreEdges f) := rfl

theorem core_length (f : Frame) : (core f).length = 32 := by
  rw [core_as_addEdges,length_addEdges]
  simp

theorem coreEdges_guard :
    residualFrames.all (fun f => (coreEdges f).all
      (fun e => decide (e.1 < 32 ∧ e.2 < 32 ∧ e.1 ≠ e.2 ∧
        (e.1 < 16 ∨ e.2 < 16)))) = true := by decide +kernel

theorem coreEdges_valid (f : Frame) (hf : f ∈ residualFrames) {e : Edge}
    (he : e ∈ coreEdges f) :
    e.1 < 32 ∧ e.2 < 32 ∧ e.1 ≠ e.2 ∧ (e.1 < 16 ∨ e.2 < 16) :=
  of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp coreEdges_guard) f hf)) e he)

theorem core_row_iff (f : Frame) (hf : f ∈ residualFrames) (a b : Nat) :
    ((core f).getD a 0).testBit b = true ↔
      ∃ e ∈ coreEdges f, (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1) := by
  have hv : ∀ e ∈ coreEdges f, e.1 < (List.replicate 32 (0:Nat)).length ∧
      e.2 < (List.replicate 32 (0:Nat)).length ∧ e.1 ≠ e.2 := by
    intro e he
    have h := coreEdges_valid f hf he
    simpa using And.intro h.1 (And.intro h.2.1 h.2.2.1)
  rw [core_as_addEdges,row_addEdges_iff _ _ _ _ hv]
  have hr : ∀ n i : Nat, (List.replicate n (0:Nat)).getD i 0 = 0 := by
    intro n i
    induction i generalizing n with
    | zero => cases n <;> rfl
    | succ i ih =>
      cases n with
      | zero => rfl
      | succ n =>
        change (List.replicate n (0:Nat)).getD i 0 = 0
        exact ih n
  rw [hr]
  simp

theorem core_row_sound (f : Frame) (hf : f ∈ residualFrames) (R : Nat → Nat → Prop)
    (hforward : ∀ e ∈ coreEdges f, R e.1 e.2)
    (hreverse : ∀ e ∈ coreEdges f, R e.2 e.1)
    {a b : Nat} (h : ((core f).getD a 0).testBit b = true) :
    R a b ∧ (a < 16 ∨ b < 16) := by
  obtain ⟨e,he,hEq⟩ := (core_row_iff f hf a b).mp h
  have hv := coreEdges_valid f hf he
  rcases hEq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨hforward e he,hv.2.2.2⟩
  · exact ⟨hreverse e he,hv.2.2.2.symm⟩

theorem mem_neighbours_iff (es : List Edge) (u v : Nat) :
    v ∈ neighbours es u ↔ (u,v) ∈ es ∨ (v,u) ∈ es := by
  induction es with
  | nil => simp [neighbours]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    change v ∈ (if a == u then [b] else if b == u then [a] else []) ++ neighbours es u ↔ _
    by_cases ha : a = u
    · subst a
      by_cases hb : b = u
      · subst b
        simp [ih,Prod.mk.injEq,or_assoc,or_left_comm]
      · simp [ih,Ne.symm hb,Prod.mk.injEq,or_assoc]
    · by_cases hb : b = u
      · subst b
        simp [ih,ha,Ne.symm ha,Prod.mk.injEq,or_left_comm]
      · simp [ih,ha,hb,Prod.mk.injEq,Ne.symm ha,Ne.symm hb]

theorem ppChoices_guard :
    ppChoices.all (fun pp => (decide (pp.length = 2) &&
      pp.all (fun e => decide (e.1 < e.2 ∧ e.2 < 10))) &&
      (List.range 10).all (fun u => decide (neighbours pp u).Nodup)) = true := by
  decide +kernel

theorem ppChoices_edges (pp : List Edge) (hp : pp ∈ ppChoices) :
    pp.length = 2 ∧ (∀ e ∈ pp, e.1 < e.2 ∧ e.2 < 10) ∧
      (∀ u < 10, (neighbours pp u).Nodup) := by
  have h := (List.all_eq_true.mp ppChoices_guard) pp hp
  rw [Bool.and_eq_true_iff,Bool.and_eq_true_iff] at h
  exact ⟨of_decide_eq_true h.1.1,
    fun e he => of_decide_eq_true ((List.all_eq_true.mp h.1.2) e he),
    fun u hu => of_decide_eq_true ((List.all_eq_true.mp h.2) u (List.mem_range.mpr hu))⟩

theorem bbEdges_endpoints (path : Bool) (e : Edge) (he : e ∈ bbEdges path) :
    e.1 < e.2 ∧ e.2 < 6 := by
  cases path <;> simp [bbEdges] at he <;> rcases he with rfl | rfl <;> decide

theorem bbEdges_neighbours_nodup (path : Bool) (u : Nat) (hu : u < 6) :
    (neighbours (bbEdges path) u).Nodup := by
  cases path
  · exact (by decide +kernel : ∀ u : Fin 6, (neighbours (bbEdges false) u.val).Nodup) ⟨u,hu⟩
  · exact (by decide +kernel : ∀ u : Fin 6, (neighbours (bbEdges true) u.val).Nodup) ⟨u,hu⟩

end C9Loss4

#print axioms C9Loss4.length_addEdge
#print axioms C9Loss4.length_addEdges
#print axioms C9Loss4.row_addEdges_iff
#print axioms C9Loss4.core_as_addEdges
#print axioms C9Loss4.core_length
#print axioms C9Loss4.coreEdges_guard
#print axioms C9Loss4.coreEdges_valid
#print axioms C9Loss4.core_row_iff
#print axioms C9Loss4.core_row_sound
#print axioms C9Loss4.mem_neighbours_iff
#print axioms C9Loss4.ppChoices_guard
#print axioms C9Loss4.ppChoices_edges
#print axioms C9Loss4.bbEdges_endpoints
#print axioms C9Loss4.bbEdges_neighbours_nodup
