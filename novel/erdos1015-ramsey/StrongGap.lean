import Gap

/-!
# Two extra vertices beyond the diagonal obstruction

We specialize the construction of Xiaodong Xu, Zehui Shao and Stanisław
P. Radziszowski, *More constructive lower bounds on classical Ramsey
numbers*, SIAM J. Discrete Math. 25 (2011), 394–400, Theorem 3 and
Corollary 3, DOI 10.1137/10080868X.

Take a red clique of size t−1 in the old colouring and add two indexed
copies V and W. Split W into two red cliques of sizes 2 and t−3, with
blue edges between them. An old vertex sees its copy in V in red, and
it sees copies in W according to its old red neighbourhood.
-/

namespace Erdos1015

open Finset SimpleGraph

namespace StrongGap

variable {r t : ℕ}

/-- Attach one vertex with only red incident edges. -/
private def enlarged (H : SimpleGraph (Fin r)) : SimpleGraph (Fin r ⊕ Fin 1) where
  Adj
    | .inl x, .inl y => H.Adj x y
    | .inl _, .inr _ | .inr _, .inl _ => True
    | .inr _, .inr _ => False
  symm := by
    constructor
    rintro (x|i) (y|j) h
    · exact h.symm
    all_goals exact h
  loopless := by
    constructor
    rintro (x|i) h
    · exact h.ne rfl
    · exact h

private theorem old_clique (ht : 5 ≤ t) (H : SimpleGraph (Fin r))
    (hr : classicalRamsey t (t-1) ≤ r+1) (hb : Hᶜ.CliqueFree (t-1)) :
    ∃ e : Fin (t-1) ↪ Fin r, ∀ i j, i ≠ j → H.Adj (e i) (e j) := by
  rcases ramsey (enlarged H) univ t (t-1)
    (by simpa only [card_univ, Fintype.card_sum, Fintype.card_fin] using hr) with
    ⟨K,_,hk⟩ | ⟨K,_,hk⟩
  · have hs := card_toLeft_add_card_toRight.trans hk.card_eq
    have hle := K.toRight.card_le_univ
    rw [Fintype.card_fin] at hle
    obtain ⟨L,hL,hl⟩ := exists_subset_card_eq (show t-1 ≤ K.toLeft.card by omega)
    let e : Fin (t-1) ↪ Fin r :=
      (equivFinOfCardEq hl).symm.toEmbedding.trans (Function.Embedding.subtype _)
    have he (i) : Sum.inl (e i) ∈ K :=
      mem_toLeft.mp (hL ((equivFinOfCardEq hl).symm i).property)
    exact ⟨e, fun i j h => hk.isClique (he i) (he j)
      (fun eq => h (e.injective (Sum.inl.inj eq)))⟩
  have hs := card_toLeft_add_card_toRight.trans hk.card_eq
  have hle := K.toRight.card_le_univ
  rw [Fintype.card_fin] at hle
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < K.toLeft.card by omega)
  have hz : K.toRight.card = 0 := by
    by_contra! h
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    exact (((enlarged H).compl_adj _ _).mp
      (hk.isClique (mem_toLeft.mp hx) (mem_toRight.mp hi) (by simp))).2 trivial
  exfalso
  refine hb K.toLeft ⟨?_, by omega⟩
  intro y hy z hz' h
  have h' := hk.isClique (mem_toLeft.mp hy) (mem_toLeft.mp hz') (fun e => h (Sum.inl.inj e))
  exact (H.compl_adj y z).mpr ⟨h, (((enlarged H).compl_adj _ _).mp h').2⟩

private def enlargedTwo (H : SimpleGraph (Fin r)) (e : Fin (t-1) ↪ Fin r)
    (Z : Finset (Fin (t-1))) : SimpleGraph (Fin r ⊕ Fin (t-1) ⊕ Fin (t-1)) where
  Adj
    | .inl x, .inl y => H.Adj x y
    | .inl x, .inr (.inl i) | .inr (.inl i), .inl x => x = e i
    | .inl x, .inr (.inr i) | .inr (.inr i), .inl x => H.Adj x (e i)
    | .inr (.inl i), .inr (.inl j)
    | .inr (.inl i), .inr (.inr j)
    | .inr (.inr i), .inr (.inl j) => i ≠ j
    | .inr (.inr i), .inr (.inr j) => i ≠ j ∧ (i ∈ Z ↔ j ∈ Z)
  symm := by
    constructor
    rintro (x|i|i) (y|j|j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h
    · exact h.symm
    · exact h.symm
    · exact h
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    rintro (x|i|i) h
    · exact h.ne rfl
    · exact h rfl
    · exact h.1 rfl

variable {H : SimpleGraph (Fin r)} {e : Fin (t-1) ↪ Fin r} {Z : Finset (Fin (t-1))}

private theorem no_red (ht : 5 ≤ t) (hr : H.CliqueFree t)
    (he : ∀ i j, i ≠ j → H.Adj (e i) (e j)) (hz : Z.card = 2) :
    (enlargedTwo H e Z).CliqueFree t := by
  intro K hk
  let U := K.toLeft
  let V := K.toRight.toLeft
  let W := K.toRight.toRight
  have hs : U.card + (V.card + W.card) = t :=
    by unfold U V W; rw [card_toLeft_add_card_toRight, card_toLeft_add_card_toRight, hk.card_eq]
  have hU (x) (hx : x ∈ U) : Sum.inl x ∈ K := mem_toLeft.mp hx
  have hV (i) (hi : i ∈ V) : Sum.inr (Sum.inl i) ∈ K := mem_toRight.mp (mem_toLeft.mp hi)
  have hW (i) (hi : i ∈ W) : Sum.inr (Sum.inr i) ∈ K := mem_toRight.mp (mem_toRight.mp hi)
  have hdis : Disjoint V W := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    have h : i ≠ i := hk.isClique (hV i hi) (hW i hi') (by simp)
    exact h rfl
  have hbound := (V ∪ W).card_le_univ
  rw [card_union_of_disjoint hdis, Fintype.card_fin] at hbound
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  have hxw (y) (hy : y ∈ U) (j) (hj : j ∈ W) : H.Adj y (e j) :=
    hk.isClique (hU y hy) (hW j hj) (by simp)
  by_cases hv : V.card = 0
  · have hd : Disjoint U (W.map e) := by
      refine disjoint_left.mpr fun y hy hym => ?_
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hym
      exact (hxw _ hy j hj).ne rfl
    refine hr (U ∪ W.map e) ⟨?_, by rw [card_union_of_disjoint hd, card_map]; omega⟩
    intro y hy z hz' h
    rcases mem_union.mp hy with hy | hy <;> rcases mem_union.mp hz' with hz' | hz'
    · exact hk.isClique (hU y hy) (hU z hz') (fun eq => h (Sum.inl.inj eq))
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp hz'
      exact hxw y hy j hj
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp hy
      exact (hxw z hz' i hi).symm
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp hy
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hz'
      exact he i j (fun eq => h (congrArg e eq))
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hv)
  have huv (y) (hy : y ∈ U) (j) (hj : j ∈ V) : y = e j :=
    hk.isClique (hU y hy) (hV j hj) (by simp)
  have hu : U.card ≤ 1 := card_le_one.mpr fun a ha b hb =>
    (huv a ha i hi).trans (huv b hb i hi).symm
  have hv' : V.card ≤ 1 := card_le_one.mpr fun a ha b hb =>
    e.injective ((huv x hx a ha).symm.trans (huv x hx b hb))
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < W.card by omega)
  have hz' (l) (hl : l ∈ W) : j ∈ Z ↔ l ∈ Z := by
    by_cases h : j = l
    · rw [h]
    have hp : j ≠ l ∧ (j ∈ Z ↔ l ∈ Z) :=
      hk.isClique (hW j hj) (hW l hl) (by simpa using h)
    exact hp.2
  by_cases hjz : j ∈ Z
  · have := card_le_card (show W ⊆ Z from fun l hl => (hz' l hl).mp hjz)
    omega
  have hsub : W ⊆ univ \ Z :=
    fun l hl => mem_sdiff.mpr ⟨mem_univ _, fun hlz => hjz ((hz' l hl).mpr hlz)⟩
  have := card_le_card hsub
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at this
  omega

private theorem no_blue (ht : 5 ≤ t) (hb : Hᶜ.CliqueFree (t-1))
    (he : ∀ i j, i ≠ j → H.Adj (e i) (e j)) :
    (enlargedTwo H e Z)ᶜ.CliqueFree t := by
  intro K hk
  let U := K.toLeft
  let V := K.toRight.toLeft
  let W := K.toRight.toRight
  have hs : U.card + (V.card + W.card) = t :=
    by unfold U V W; rw [card_toLeft_add_card_toRight, card_toLeft_add_card_toRight, hk.card_eq]
  have hU (x) (hx : x ∈ U) : Sum.inl x ∈ K := mem_toLeft.mp hx
  have hV (i) (hi : i ∈ V) : Sum.inr (Sum.inl i) ∈ K := mem_toRight.mp (mem_toLeft.mp hi)
  have hW (i) (hi : i ∈ W) : Sum.inr (Sum.inr i) ∈ K := mem_toRight.mp (mem_toRight.mp hi)
  have hn {x y} (hx : x ∈ K) (hy : y ∈ K) (h : x ≠ y) : ¬ (enlargedTwo H e Z).Adj x y :=
    (((enlargedTwo H e Z).compl_adj x y).mp (hk.isClique hx hy h)).2
  have hc : Hᶜ.IsClique U := fun x hx y hy h =>
    (H.compl_adj x y).mpr ⟨h, hn (hU x hx) (hU y hy) (fun eq => h (Sum.inl.inj eq))⟩
  have hu : U.card < t - 1 := by
    by_contra! h
    obtain ⟨L,hL,hl⟩ := exists_subset_card_eq h
    exact hb L ⟨hc.subset (coe_subset.mpr hL), hl⟩
  have hv : V.card ≤ 1 := by
    refine card_le_one.mpr fun i hi j hj => ?_
    by_contra h
    exact hn (hV i hi) (hV j hj) (by simpa using h) h
  have hw (i) (hi : i ∈ W) (j) (hj : j ∈ W) (hz : i ∈ Z ↔ j ∈ Z) : i = j := by
    by_contra h
    exact hn (hW i hi) (hW j hj) (by simpa using h) ⟨h, hz⟩
  have hw' : W.card ≤ 2 := by
    have hl : (W ∩ Z).card ≤ 1 := card_le_one.mpr fun i hi j hj =>
      hw i (mem_inter.mp hi).1 j (mem_inter.mp hj).1
        (iff_of_true (mem_inter.mp hi).2 (mem_inter.mp hj).2)
    have hr : (W \ Z).card ≤ 1 := card_le_one.mpr fun i hi j hj =>
      hw i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1
        (iff_of_false (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2)
    have := card_sdiff_add_card_inter W Z
    omega
  have hvw (i) (hi : i ∈ V) (j) (hj : j ∈ W) : i = j := by
    by_contra h
    exact hn (hV i hi) (hW j hj) (by simp) h
  have hsize : V.card + W.card = 2 := by
    by_cases h : V.card = 0
    · omega
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    have : W.card ≤ 1 := card_le_one.mpr fun j hj k hk' =>
      (hvw i hi j hj).symm.trans (hvw i hi k hk')
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < W.card by omega)
  have hnew : e i ∉ U := by
    intro h
    by_cases hzero : V.card = 0
    · obtain ⟨j,hj,k,hk',hjk⟩ := one_lt_card.mp (show 1 < W.card by omega)
      by_cases hij : i = j
      · exact hn (hU _ h) (hW k hk') (by simp) (he i k (hij.symm ▸ hjk))
      · exact hn (hU _ h) (hW j hj) (by simp) (he i j hij)
    obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero hzero)
    exact hn (hU _ h) (hV j hj) (by simp) (congrArg e (hvw j hj i hi).symm)
  refine hb (insert (e i) U) ⟨?_, by rw [card_insert_of_notMem hnew]; omega⟩
  rw [coe_insert]
  exact hc.insert fun x hx h => (H.compl_adj _ _).mpr
    ⟨h, fun ha => hn (hU x hx) (hW i hi) (by simp) ha.symm⟩

/-- Diagonal specialization of Xu–Shao–Radziszowski, Corollary 3. -/
theorem _root_.Erdos1015.ramsey_strong_gap {t : ℕ} (ht : 5 ≤ t) :
    classicalRamsey t (t-1) + (2*t-2) ≤ classicalRamsey t t := by
  obtain ⟨H,hr,hb⟩ := critical t (t-1) (by omega) (by omega)
  obtain ⟨e,he⟩ := old_clique ht H (by omega) hb
  obtain ⟨Z,_,hz⟩ := exists_subset_card_eq
    (show 2 ≤ (univ : Finset (Fin (t-1))).card by rw [card_univ, Fintype.card_fin]; omega)
  by_contra! h
  rcases ramsey (enlargedTwo H e Z) univ t t
    (by simp only [card_univ, Fintype.card_sum, Fintype.card_fin]; omega) with
    ⟨K,_,hk⟩ | ⟨K,_,hk⟩
  · exact no_red ht hr he hz K hk
  · exact no_blue (Z := Z) ht hb he K hk

end StrongGap
end Erdos1015

#print axioms Erdos1015.ramsey_strong_gap
