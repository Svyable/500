/- Copyright 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9Loss4Finite
@[expose] public section
namespace C9Loss4
inductive RowWithin (g : Graph) (u : Nat) : Nat → Nat → Prop
  | zero : RowWithin g u 0 u
  | stay {k v : Nat} : RowWithin g u k v → RowWithin g u (k+1) v
  | edge {k w v : Nat} : RowWithin g u k w →
      (g.getD w 0).testBit v = true → RowWithin g u (k+1) v

theorem spreadAux_sound (rows : List Nat) (i s acc v : Nat) (P : Prop)
    (hacc : acc.testBit v = true → P)
    (hrows : ∀ j, j < rows.length → s.testBit (i+j) = true →
      (rows.getD j 0).testBit v = true → P)
    (h : (spreadAux rows i s acc).testBit v = true) : P := by
  induction rows generalizing i acc with
  | nil => exact hacc h
  | cons row rs ih =>
    have ht : ∀ j, j < rs.length → s.testBit (i+1+j) = true →
        (rs.getD j 0).testBit v = true → P := by
      intro j hj hs hr
      exact hrows (j+1) (by simpa using Nat.succ_lt_succ hj)
        (by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hs) (by simpa using hr)
    by_cases hi : s.testBit i = true
    · have ha : (acc ||| row).testBit v = true → P := by
        rw [Nat.testBit_or, Bool.or_eq_true_iff]
        intro hh
        rcases hh with ha | hr
        · exact hacc ha
        · exact hrows 0 (by simp) (by simpa using hi) (by simpa using hr)
      exact ih (i+1) (acc ||| row) ha ht (by simpa [spreadAux,hi] using h)
    · exact ih (i+1) acc hacc ht (by simpa [spreadAux,hi] using h)

theorem near_sound (g : Graph) (u v depth : Nat) (h : near g u v depth = true) :
    RowWithin g u depth v := by
  induction depth generalizing v with
  | zero =>
    have huv : u = v := by
      simpa [near,reach,bit,Nat.shiftLeft_eq,Nat.testBit_two_pow] using h
    subst v
    exact RowWithin.zero
  | succ k ih =>
    let a := reach g (bit u) k
    apply spreadAux_sound g 0 a a v (RowWithin g u (k+1) v)
    · intro hv
      exact RowWithin.stay (ih v hv)
    · intro j _ hj hr
      apply RowWithin.edge (w := j)
      · apply ih j
        simpa [a,near] using hj
      · exact hr
    · exact h

theorem bit_testBit_iff (u v : Nat) : (bit u).testBit v = true ↔ v = u := by
  simp [bit,Nat.shiftLeft_eq,Nat.testBit_two_pow,eq_comm]

theorem getD_set_self_of_lt (g : Graph) (i value : Nat) (hi : i < g.length) :
    (g.set i value).getD i 0 = value := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_set_self hi]
  rfl

theorem getD_set_ne (g : Graph) (i j value : Nat) (h : i ≠ j) :
    (g.set i value).getD j 0 = g.getD j 0 := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_set_ne h,← List.getD_eq_getElem?_getD]

theorem row_addEdge_iff (g : Graph) (u v a b : Nat)
    (hu : u < g.length) (hv : v < g.length) (huv : u ≠ v) :
    ((addEdge g u v).getD a 0).testBit b = true ↔
      (g.getD a 0).testBit b = true ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  by_cases hau : a = u
  · subst a
    simp [addEdge,getD_set_ne,Ne.symm huv,getD_set_self_of_lt,hu,Nat.testBit_or,
      Bool.or_eq_true_iff,bit_testBit_iff,huv]
  · by_cases hav : a = v
    · subst a
      have hv' : v < (g.set u (g.getD u 0 ||| bit v)).length := by simpa using hv
      simp [addEdge,getD_set_self_of_lt,hv',Nat.testBit_or,Bool.or_eq_true_iff,
        bit_testBit_iff,Ne.symm huv]
    · simp [addEdge,getD_set_ne,Ne.symm hau,Ne.symm hav,hau,hav]

theorem row_addEdge_sound (g : Graph) (R : Nat → Nat → Prop) (u v : Nat)
    (hu : u < g.length) (hv : v < g.length) (huv : u ≠ v)
    (hR : ∀ a b, (g.getD a 0).testBit b = true → R a b)
    (h₁ : R u v) (h₂ : R v u) :
    ∀ a b, ((addEdge g u v).getD a 0).testBit b = true → R a b := by
  intro a b h
  rcases (row_addEdge_iff g u v a b hu hv huv).mp h with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hR _ _ h
  · exact h₁
  · exact h₂

def NoShortPrefixes (g : Graph) : List Edge → Prop
  | [] => True
  | (u,v)::es => (¬ RowWithin g u 4 v) ∧ NoShortPrefixes (addEdge g u v) es

theorem safeEdges_accepted_of_noShortPrefixes (g : Graph) (es : List Edge)
    (h : NoShortPrefixes g es) : safeEdges g es = some (addEdges g es) := by
  induction es generalizing g with
  | nil => rfl
  | cons e rs ih =>
    obtain ⟨u,v⟩ := e
    change (¬ RowWithin g u 4 v) ∧ NoShortPrefixes (addEdge g u v) rs at h
    have hn : near g u v 4 = false := by
      cases he : near g u v 4 with
      | false => rfl
      | true => exact False.elim (h.1 (near_sound g u v 4 he))
    simpa [safeEdges,addEdges,hn] using ih (addEdge g u v) h.2

theorem subsets_complete {s xs : List Nat} (h : List.Sublist s xs) :
    s ∈ subsets xs s.length := by
  induction h with
  | slnil => simp [subsets]
  | @cons s xs x h ih =>
    cases s with
    | nil => simp [subsets]
    | cons y ys =>
      simp only [List.length_cons,subsets,List.mem_append]
      exact Or.inr ih
  | @cons_cons s xs x h ih =>
    simp only [List.length_cons,subsets,List.mem_append]
    exact Or.inl (List.mem_map_of_mem ih)

theorem unorderedPairs_complete {α : Type} (a b : α) (xs : List α)
    (h : List.Sublist [a,b] xs) : (a,b) ∈ unorderedPairs xs := by
  induction xs with
  | nil => have hl := h.length_le; simp at hl
  | cons x rs ih =>
    rcases List.sublist_cons_iff.mp h with hh | ⟨tail,he,ht⟩
    · exact List.mem_append.mpr (Or.inr (ih hh))
    · have hx : a = x := (List.cons.inj he).1
      have hr : [b] = tail := (List.cons.inj he).2
      subst x
      subst tail
      have hb : b ∈ rs := ht.mem (by simp)
      exact List.mem_append.mpr (Or.inl (List.mem_map_of_mem hb))

theorem ppChoices_complete (e₁ e₂ : Edge)
    (h : List.Sublist [e₁,e₂] (unorderedPairs (List.range 10))) :
    [e₁,e₂] ∈ ppChoices :=
  List.mem_map.mpr ⟨(e₁,e₂),unorderedPairs_complete e₁ e₂ _ h,rfl⟩
end C9Loss4
#print axioms C9Loss4.spreadAux_sound
#print axioms C9Loss4.near_sound
#print axioms C9Loss4.bit_testBit_iff
#print axioms C9Loss4.getD_set_self_of_lt
#print axioms C9Loss4.getD_set_ne
#print axioms C9Loss4.row_addEdge_iff
#print axioms C9Loss4.row_addEdge_sound
#print axioms C9Loss4.safeEdges_accepted_of_noShortPrefixes
#print axioms C9Loss4.subsets_complete
#print axioms C9Loss4.unorderedPairs_complete
#print axioms C9Loss4.ppChoices_complete
