module

public import GracefulExchangeLift

/-!
# Exact cut criterion for one-edge graceful exchange

Native graph acyclicity and length-cardinality turn the C++ crossing-cut
heuristic of Atlas #477 into an if-and-only-if legality certificate. The
prior reflection-lift module is unchanged. No global reachability claim.
-/

@[expose] public section

namespace GracefulExchange

/-- Remove one length field from the graph, retaining all other actual edges. -/
def withoutField {m : ℕ} (a : Code m) (d : Fin m) : SimpleGraph (Fin (m + 1)) where
  Adj u v := ∃ e, e ≠ d ∧
    ((u = lo a e ∧ v = hi a e) ∨ (u = hi a e ∧ v = lo a e))
  symm := ⟨by
    rintro u v ⟨e, he, h | h⟩
    · exact ⟨e, he, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨e, he, Or.inl ⟨h.2, h.1⟩⟩⟩
  loopless := ⟨by
    rintro u ⟨e, _, h | h⟩
    · have he := congrArg Fin.val (h.1.symm.trans h.2)
      have hh := lo_lt_hi a e
      omega
    · have he := congrArg Fin.val (h.2.symm.trans h.1)
      have hh := lo_lt_hi a e
      omega⟩

theorem withoutField_le {m : ℕ} (a : Code m) (d : Fin m) :
    withoutField a d ≤ graph a := by
  rintro u v ⟨e, _, he⟩
  exact ⟨e, he⟩

theorem lo_ne_hi {m : ℕ} (a : Code m) (d : Fin m) : lo a d ≠ hi a d := by
  intro h
  have he := congrArg Fin.val h
  have hh := lo_lt_hi a d
  omega

/-- If all other fields stay unchanged, the target graph is exactly the
one-field-deleted graph with the new endpoint pair added. -/
theorem graph_replace {m : ℕ} (a b : Code m) (d : Fin m)
    (hrest : ∀ e, e ≠ d → a e = b e) :
    graph b = withoutField a d ⊔ SimpleGraph.edge (lo b d) (hi b d) := by
  ext u v
  change (∃ e, (u = lo b e ∧ v = hi b e) ∨ (u = hi b e ∧ v = lo b e)) ↔
    (∃ e, e ≠ d ∧ ((u = lo a e ∧ v = hi a e) ∨ (u = hi a e ∧ v = lo a e))) ∨
      (SimpleGraph.edge (lo b d) (hi b d)).Adj u v
  rw [SimpleGraph.edge_adj]
  have hlo (e : Fin m) (he : e ≠ d) : lo a e = lo b e := by
    apply Fin.ext
    change (a e).val = (b e).val
    exact congrArg (fun x : Fin (m - e.val) => x.val) (hrest e he)
  have hhi (e : Fin m) (he : e ≠ d) : hi a e = hi b e := by
    apply Fin.ext
    simp only [hi, hrest e he]
  constructor
  · rintro ⟨e, he⟩
    by_cases h : e = d
    · subst e
      refine Or.inr ⟨he, ?_⟩
      rintro rfl
      rcases he with hh | hh
      · exact lo_ne_hi b d (hh.1.symm.trans hh.2)
      · exact lo_ne_hi b d (hh.2.symm.trans hh.1)
    · exact Or.inl ⟨e, h, by rw [hlo e h, hhi e h]; exact he⟩
  · rintro (⟨e, he, hh⟩ | ⟨hh, _⟩)
    · exact ⟨e, by rw [← hlo e he, ← hhi e he]; exact hh⟩
    · exact ⟨d, hh⟩

/-- None of the retained fields already has the proposed new length. -/
theorem withoutField_no_target_edge {m : ℕ} (a b : Code m) (d : Fin m) :
    ¬ (withoutField a d).Adj (lo b d) (hi b d) := by
  rintro ⟨e, he, hh | hh⟩
  · apply he
    apply Fin.ext
    have h₁ := congrArg Fin.val hh.1
    have h₂ := congrArg Fin.val hh.2
    have hd := edge_weight b d
    have hn := edge_weight a e
    omega
  · have h₁ := congrArg Fin.val hh.1
    have h₂ := congrArg Fin.val hh.2
    have hd := lo_lt_hi b d
    have hn := lo_lt_hi a e
    omega

/-- Exact cut recombination test for the actual code. Given a legal source
and unchanged other fields, a target is a tree iff the proposed endpoints
are in different connected components after deleting that field. This is the
mathematical justification of the crossing-cut mask in the C++ search. -/
theorem target_tree_iff_cut {m : ℕ} (a b : Code m) (d : Fin m)
    (ha : (graph a).IsTree) (hrest : ∀ e, e ≠ d → a e = b e) :
    (graph b).IsTree ↔ ¬ (withoutField a d).Reachable (lo b d) (hi b d) := by
  have hcard : (graph b).edgeSet.ncard = m := by
    rw [← Nat.card_coe_set_eq, edge_card]
  have ht : (graph b).IsTree ↔ (graph b).IsAcyclic := by
    rw [SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card, hcard]
    simp
  rw [ht, graph_replace a b d hrest, SimpleGraph.isAcyclic_sup_fromEdgeSet_iff]
  constructor
  · rintro ⟨_, h⟩ hp
    exact (h hp).elim (lo_ne_hi b d) (withoutField_no_target_edge a b d)
  · intro hn
    exact ⟨ha.isAcyclic.anti (withoutField_le a d), fun hp => (hn hp).elim⟩


/-- Actual dependent update of the selected field (the C++ setv operation). -/
def replaceField {m : ℕ} (a : Code m) (d : Fin m) (l : Fin (m - d.val)) : Code m :=
  Function.update a d l

/-- For a specified replacement field, the connected components give the
complete native test, with no appeal to a second tree search. -/
theorem replacement_tree_iff_components {m : ℕ} (a : LegalCode m)
    (d : Fin m) (l : Fin (m - d.val)) :
    (graph (replaceField a.1 d l)).IsTree ↔
      (withoutField a.1 d).connectedComponentMk (lo (replaceField a.1 d l) d) ≠
        (withoutField a.1 d).connectedComponentMk (hi (replaceField a.1 d l) d) := by
  rw [ne_eq, SimpleGraph.ConnectedComponent.eq]
  exact target_tree_iff_cut a.1 (replaceField a.1 d l) d a.2
    (fun e he => by rw [replaceField, Function.update_of_ne he])

/-- Append the new maximum to zero, keeping all old length fields intact. -/
def appendMaximum {m : ℕ} (a : Code m) : Code (m + 1) := fun d =>
  ⟨if hd : d.val < m then (a ⟨d.val, hd⟩).val else 0, by
    split
    · rename_i hd
      have h := (a ⟨d.val, hd⟩).isLt
      change (a ⟨d.val, hd⟩).val < m - d.val at h
      omega
    · have h := d.isLt
      omega⟩

theorem append_field_val {m : ℕ} (a : Code m) (d : Fin m) :
    (appendMaximum a d.castSucc).val = (a d).val := by
  simp [appendMaximum, d.isLt]

theorem append_lo {m : ℕ} (a : Code m) (d : Fin m) :
    lo (appendMaximum a) d.castSucc = (lo a d).castSucc := by
  apply Fin.ext
  exact append_field_val a d

theorem append_hi {m : ℕ} (a : Code m) (d : Fin m) :
    hi (appendMaximum a) d.castSucc = (hi a d).castSucc := by
  apply Fin.ext
  change (appendMaximum a d.castSucc).val + d.val + 1 = (a d).val + d.val + 1
  rw [append_field_val]

/-- Old edges embed under the actual unchanged label map. -/
def appendHom {m : ℕ} (a : Code m) : graph a →g graph (appendMaximum a) where
  toFun := Fin.castSucc
  map_rel' := by
    rintro u v ⟨d, h | h⟩
    · exact ⟨d.castSucc, Or.inl
        ⟨(congrArg Fin.castSucc h.1).trans (append_lo a d).symm,
         (congrArg Fin.castSucc h.2).trans (append_hi a d).symm⟩⟩
    · exact ⟨d.castSucc, Or.inr
        ⟨(congrArg Fin.castSucc h.1).trans (append_hi a d).symm,
         (congrArg Fin.castSucc h.2).trans (append_lo a d).symm⟩⟩

/-- Appending the new spoke preserves actual tree legality. -/
theorem append_tree {m : ℕ} (a : LegalCode m) : (graph (appendMaximum a.1)).IsTree := by
  rw [tree_iff_connected, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  by_cases hv : v.val < m + 1
  · let u : Fin (m + 1) := ⟨v.val, hv⟩
    have he : v = u.castSucc := Fin.ext rfl
    rw [he]
    exact (a.2.connected 0 u).map (appendHom a.1)
  · have he : v = Fin.last (m + 1) := by
      apply Fin.ext
      have h := v.isLt
      change v.val = m + 1
      omega
    rw [he]
    have hh : (graph (appendMaximum a.1)).Adj 0 (Fin.last (m + 1)) := by
      refine ⟨Fin.last m, Or.inl ⟨?_, ?_⟩⟩
      · apply Fin.ext
        simp [lo, appendMaximum]
      · apply Fin.ext
        simp [hi, appendMaximum]
    exact ⟨hh.toWalk⟩

/-- The new maximum field is unique. Equality of all old fields therefore
forces equality of the entire extended code. -/
theorem ext_old_fields {m : ℕ} {a b : Code (m + 1)}
    (h : ∀ d : Fin m, a d.castSucc = b d.castSucc) : a = b := by
  funext e
  by_cases he : e.val < m
  · let d : Fin m := ⟨e.val, he⟩
    have hd : e = d.castSucc := Fin.ext rfl
    rw [hd]
    exact h d
  · apply Fin.ext
    have ha := (a e).isLt
    have hb := (b e).isLt
    have hv := e.isLt
    omega

/-- The old-field tariff is exact: either append alone or append followed by
one specified old-field replacement. This covers every possible predecessor
of the fixed-label growth rule. -/
theorem oneOldChange_iff_replace {m : ℕ} (a : Code m) (b : Code (m + 1)) :
    OneOldChange a b ↔ b = appendMaximum a ∨
      ∃ d : Fin m, ∃ l : Fin (m + 1 - d.castSucc.val),
        b = replaceField (appendMaximum a) d.castSucc l := by
  constructor
  · rintro ⟨changed, h⟩
    cases changed with
    | none =>
      left
      apply ext_old_fields
      intro d
      apply Fin.ext
      exact (h d (by simp)).trans (append_field_val a d).symm
    | some d =>
      right
      refine ⟨d, b d.castSucc, ?_⟩
      apply ext_old_fields
      intro e
      by_cases he : e = d
      · subst e
        rw [replaceField, Function.update_self]
      · rw [replaceField, Function.update_of_ne (by
          intro hval
          exact he (Fin.ext (congrArg (fun x : Fin (m + 1) => x.val) hval)))]
        apply Fin.ext
        exact (h e (by simpa using he)).trans (append_field_val a e).symm
  · rintro (rfl | ⟨d, l, rfl⟩)
    · exact ⟨none, fun e _ => append_field_val a e⟩
    · refine ⟨some d, fun e he => ?_⟩
      have hne : e ≠ d := by
        intro h
        exact he (congrArg some h)
      rw [replaceField, Function.update_of_ne (by
        intro hval
        exact hne (Fin.ext (congrArg (fun x : Fin (m + 1) => x.val) hval)))]
      exact append_field_val a e

/-- The actual fixed-label one-old-edge growth criterion. All legal
post-append replacements are exactly those crossing the deleted-edge cut. -/
theorem growth_tree_iff_components {m : ℕ} (a : LegalCode m)
    (d : Fin m) (l : Fin (m + 1 - d.castSucc.val)) :
    (graph (replaceField (appendMaximum a.1) d.castSucc l)).IsTree ↔
      (withoutField (appendMaximum a.1) d.castSucc).connectedComponentMk
        (lo (replaceField (appendMaximum a.1) d.castSucc l) d.castSucc) ≠
      (withoutField (appendMaximum a.1) d.castSucc).connectedComponentMk
        (hi (replaceField (appendMaximum a.1) d.castSucc l) d.castSucc) :=
  replacement_tree_iff_components ⟨appendMaximum a.1, append_tree a⟩ d.castSucc l

/-- End-to-end legal growth: no illegal replacement, nor missing one-field
history, can survive the exact cut test. -/
theorem legal_growth_iff {m : ℕ} (a : LegalCode m) (b : Code (m + 1)) :
    (OneOldChange a.1 b ∧ (graph b).IsTree) ↔
      b = appendMaximum a.1 ∨
      ∃ d : Fin m, ∃ l : Fin (m + 1 - d.castSucc.val),
        b = replaceField (appendMaximum a.1) d.castSucc l ∧
        (withoutField (appendMaximum a.1) d.castSucc).connectedComponentMk
          (lo b d.castSucc) ≠ (withoutField (appendMaximum a.1) d.castSucc).connectedComponentMk
          (hi b d.castSucc) := by
  constructor
  · rintro ⟨h, ht⟩
    rcases (oneOldChange_iff_replace a.1 b).mp h with h | ⟨d, l, hh⟩
    · exact Or.inl h
    · refine Or.inr ⟨d, l, hh, ?_⟩
      rw [hh] at ht ⊢
      exact (growth_tree_iff_components a d l).mp ht
  · rintro (h | ⟨d, l, h, hc⟩)
    · exact ⟨(oneOldChange_iff_replace a.1 b).mpr (Or.inl h), by rw [h]; exact append_tree a⟩
    · refine ⟨(oneOldChange_iff_replace a.1 b).mpr (Or.inr ⟨d, l, h⟩), ?_⟩
      rw [h] at hc ⊢
      exact (growth_tree_iff_components a d l).mpr hc

/-- An actual accepted growth successor: append 0–3 to the 2-edge star,
then move length one from 0–1 to 1–2. Vertices 1 and 2 are in different
components after deletion of the original spoke. -/
theorem concrete_growth_accepted :
    let b := replaceField (appendMaximum (star 2)) (0 : Fin 3) 1
    OneOldChange (star 2) b ∧ (graph b).IsTree := by
  let a : LegalCode 2 := ⟨star 2, star_tree 2⟩
  let b := replaceField (appendMaximum (star 2)) (0 : Fin 3) 1
  change OneOldChange a.1 b ∧ (graph b).IsTree
  apply (legal_growth_iff a b).mpr
  right
  refine ⟨0, ⟨1, by decide⟩, rfl, ?_⟩
  intro h
  have hr := SimpleGraph.ConnectedComponent.exact h
  have h₁ : lo b (0 : Fin 3) = (1 : Fin 4) := by decide
  have h₂ : hi b (0 : Fin 3) = (2 : Fin 4) := by decide
  change (withoutField (appendMaximum (star 2)) (0 : Fin 3)).Reachable (lo b 0) (hi b 0) at hr
  rw [h₁, h₂] at hr
  have isolated (w : Fin 4) : ¬ (withoutField (appendMaximum (star 2)) (0 : Fin 3)).Adj 1 w := by
    rintro ⟨e, he, hh | hh⟩
    · have h' := hh.1
      fin_cases e
      · exact he rfl
      · norm_num [lo, appendMaximum, star] at h'
      · norm_num [lo, appendMaximum, star] at h'
    · have h' := hh.1
      fin_cases e
      · exact he rfl
      · norm_num [hi, appendMaximum, star] at h'
      · norm_num [hi, appendMaximum, star] at h'
  obtain ⟨p⟩ := hr
  cases p with
  | cons h _ => exact isolated _ h

/-- A rejected growth successor: moving length one to 2–3 instead creates
a cycle. Its proposed endpoints are already connected through zero. -/
theorem concrete_growth_rejected :
    ¬ (graph (replaceField (appendMaximum (star 2)) (0 : Fin 3) 2)).IsTree := by
  intro h
  let a : LegalCode 2 := ⟨star 2, star_tree 2⟩
  let b := replaceField (appendMaximum (star 2)) (0 : Fin 3) 2
  have hcomp := (growth_tree_iff_components a 0 ⟨2, by decide⟩).mp h
  apply hcomp
  apply SimpleGraph.ConnectedComponent.sound
  have h₁ : lo b (0 : Fin 3) = (2 : Fin 4) := by decide
  have h₂ : hi b (0 : Fin 3) = (3 : Fin 4) := by decide
  change (withoutField (appendMaximum (star 2)) (0 : Fin 3)).Reachable (lo b 0) (hi b 0)
  rw [h₁, h₂]
  have h20 : (withoutField (appendMaximum (star 2)) (0 : Fin 3)).Adj 2 0 :=
    ⟨1, by decide, Or.inr ⟨rfl, rfl⟩⟩
  have h03 : (withoutField (appendMaximum (star 2)) (0 : Fin 3)).Adj 0 3 :=
    ⟨2, by decide, Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨h20.toWalk.append h03.toWalk⟩

end GracefulExchange

#print axioms GracefulExchange.withoutField_le
#print axioms GracefulExchange.graph_replace
#print axioms GracefulExchange.withoutField_no_target_edge
#print axioms GracefulExchange.target_tree_iff_cut
#print axioms GracefulExchange.replacement_tree_iff_components
#print axioms GracefulExchange.append_field_val
#print axioms GracefulExchange.append_tree
#print axioms GracefulExchange.ext_old_fields
#print axioms GracefulExchange.oneOldChange_iff_replace
#print axioms GracefulExchange.growth_tree_iff_components
#print axioms GracefulExchange.legal_growth_iff

#print axioms GracefulExchange.concrete_growth_accepted
#print axioms GracefulExchange.concrete_growth_rejected
