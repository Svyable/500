import Threshold

/-!
# Exact onset for triangles

Moon's theorem on disjoint monochromatic triangles (Math. Mag., 1966),
in the definitions of Erdős 1015. The eight-vertex step is proved using
the regularity of the complements of triangles in a proposed obstruction.
-/

open SimpleGraph Finset

namespace Erdos1015

private def mono3 {V : Type} (G : SimpleGraph V) (K : Finset V) : Prop :=
  G.IsNClique 3 K ∨ Gᶜ.IsNClique 3 K

private def clear3 {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ K ⊆ S, ¬mono3 G K

variable {V : Type} {G : SimpleGraph V} {S A Q U W : Finset V}

private lemma clear3.flip (h : clear3 G S) : clear3 Gᶜ S := by
  intro K hk hm
  unfold mono3 at hm
  rw [compl_compl] at hm
  exact h K hk hm.symm

private lemma pair_of_adj {x y : V} [DecidableEq V] (h : G.Adj x y) :
    G.IsNClique 2 {x,y} :=
  ⟨by rw [coe_insert, coe_singleton]; exact isClique_pair.mpr fun _ => h, card_pair h.ne⟩

/-- All-red triples or a blue pair. -/
private lemma three_two (G : SimpleGraph V) (S : Finset V) (hs : 3 ≤ S.card) :
    (∃ K ⊆ S, G.IsNClique 3 K) ∨ (∃ K ⊆ S, Gᶜ.IsNClique 2 K) := by
  classical
  by_cases h : ∃ K ⊆ S, Gᶜ.IsNClique 2 K
  · exact Or.inr h
  obtain ⟨K,hK,hc⟩ := exists_subset_card_eq hs
  refine Or.inl ⟨K,hK,?_,hc⟩
  intro x hx y hy hxy
  by_contra hno
  exact h ⟨{x,y}, insert_subset (hK hx) (singleton_subset_iff.mpr (hK hy)), pair_of_adj ((G.compl_adj x y).mpr ⟨hxy,hno⟩)⟩

theorem ramsey_three_two : classicalRamsey 3 2 = 3 := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨G, hr, hb⟩ := critical 3 2 (by decide) (by decide)
    rcases three_two G univ (by rw [card_fin]; omega) with ⟨K, _, hc⟩ | ⟨K, _, hc⟩
    · exact hr K hc
    · exact hb K hc
  by_contra! h
  rcases ramsey (⊤ : SimpleGraph (Fin 2)) univ 3 2 (by rw [card_fin]; omega) with
    ⟨K, _, hc⟩ | ⟨K, _, hc⟩
  · have := K.card_le_univ
    rw [hc.card_eq, Fintype.card_fin] at this
    omega
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (by rw [hc.card_eq]; decide : 1 < K.card)
  exact (((⊤ : SimpleGraph (Fin 2)).compl_adj _ _).mp (hc.isClique hx hy hxy)).2 hxy

variable [DecidableEq V]

open scoped Classical in
private noncomputable def degreeIn (G : SimpleGraph V) (x : V) (U : Finset V) : ℕ :=
  (U.filter (G.Adj x)).card

private lemma two_neighbors (h : clear3 G S) (hx : x ∈ S) :
    degreeIn G x S ≤ 2 := by
  classical
  by_contra! h3
  have hl : 3 ≤ (S.filter (G.Adj x)).card := h3
  rcases three_two Gᶜ (S.filter (G.Adj x)) hl with ⟨K, hK, hk⟩ | ⟨K, hK, hk⟩
  · exact h K (hK.trans (filter_subset _ _)) (Or.inr hk)
  rw [compl_compl] at hk
  exact h _ (insert_subset hx (hK.trans (filter_subset _ _)))
    (Or.inl (hk.insert fun y hy => (mem_filter.mp (hK hy)).2))

private lemma two_colors (G : SimpleGraph V) (S : Finset V) (x : V) :
    degreeIn G x S + degreeIn Gᶜ x S = (S.erase x).card := by
  classical
  have he (H : SimpleGraph V) [DecidablePred (H.Adj x)] :
      degreeIn H x S = ((S.erase x).filter (H.Adj x)).card := by
    unfold degreeIn
    rw [filter_erase, erase_eq_of_notMem]
    · congr 2
    · exact fun h => (mem_filter.mp h).2.ne rfl
  rw [he G, he Gᶜ, ← card_filter_add_card_filter_not (s := S.erase x) (G.Adj x)]
  congr 2
  ext y
  rw [mem_filter, mem_filter]
  exact and_congr_right fun hy =>
    (G.compl_adj x y).trans (and_iff_right (mem_erase.mp hy).1.symm)

private lemma clear3.regular (h : clear3 G S) (hs : S.card = 5) {x : V} (hx : x ∈ S) :
    degreeIn G x S = 2 := by
  have he := two_colors G S x
  rw [card_erase_of_mem hx, hs] at he
  have := two_neighbors h hx
  have := two_neighbors h.flip hx
  omega

private lemma six_triangle (G : SimpleGraph V) (S : Finset V) (hs : 6 ≤ S.card) :
    ∃ K ⊆ S, mono3 G K := by
  by_contra! h
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have hc : clear3 G S := h
  have := two_neighbors hc hx
  have := two_neighbors hc.flip hx
  have he := two_colors G S x
  rw [card_erase_of_mem hx] at he
  omega

theorem ramsey_three_three : classicalRamsey 3 3 = 6 := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨G,hr,hb⟩ := critical 3 3 (by decide) (by decide)
    obtain ⟨K,_,hk⟩ := six_triangle G univ (by rw [card_fin]; omega)
    exact hk.elim (hr K) (hb K)
  have h := ramsey_gap (t := 3) (by decide)
  rw [show 3-1 = 2 by decide, ramsey_three_two] at h
  exact h

private noncomputable def mass (G : SimpleGraph V) (U W : Finset V) : ℕ :=
  ∑ x ∈ U, degreeIn G x W

omit [DecidableEq V] in
private lemma mass_symm (G : SimpleGraph V) (U W : Finset V) :
    mass G U W = mass G W U := by
  classical
  simp only [mass,degreeIn,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => if_congr (G.adj_comm x y) rfl rfl

private lemma mass_add (G : SimpleGraph V) (hd : Disjoint A U) (W : Finset V) :
    mass G (A ∪ U) W = mass G A W + mass G U W := by
  unfold mass
  exact sum_union hd

private lemma mass_of_free (h : clear3 G S) (hs : S.card = 5) (hu : U ⊆ S) :
    mass G (S \ U) (S \ U) + 2 * U.card = (S \ U).card * 2 + mass G U U := by
  have count (T : Finset V) (hT : T ⊆ S) : mass G T S = T.card * 2 :=
    sum_const_nat (fun _ hx => h.regular hs (hT hx))
  have hc := count U hu
  have hc' := count (S \ U) sdiff_subset
  rw [mass_symm, ← sdiff_union_of_subset hu, mass_add G sdiff_disjoint] at hc
  rw [mass_symm] at hc'
  conv_lhs at hc' => lhs; rw [← sdiff_union_of_subset hu]
  rw [mass_add G sdiff_disjoint, mass_symm G U (S \ U)] at hc'
  omega

/-- If no two triangles are disjoint, a red one precludes every blue one.
The complements of the two triangles have the same degree sequence.
Deleting their common part must leave the same number of edges on both sides. -/
private lemma single_color (hs : S.card = 8)
    (bad : ∀ K ⊆ S, mono3 G K → clear3 G (S \ K))
    (hA : A ⊆ S) (ha : G.IsNClique 3 A) (hQ : Q ⊆ S) (hq : Gᶜ.IsNClique 3 Q) : False := by
  classical
  let T := (S \ A) ∩ (S \ Q)
  have h1 : (S \ A).card = 5 := by rw [card_sdiff_of_subset hA,hs,ha.card_eq]
  have h2 : (S \ Q).card = 5 := by rw [card_sdiff_of_subset hQ,hs,hq.card_eq]
  have h3 := mass_of_free (bad A hA (Or.inl ha)) h1 (show T ⊆ S \ A from inter_subset_left)
  have h4 := mass_of_free (bad Q hQ (Or.inr hq)) h2 (show T ⊆ S \ Q from inter_subset_right)
  have ht : (S \ A) \ T = Q \ A := by
    ext x
    simp only [T,mem_sdiff,mem_inter]
    have h := @hQ x
    tauto
  have hu : (S \ Q) \ T = A \ Q := by
    ext x
    simp only [T,mem_sdiff,mem_inter]
    have h := @hA x
    tauto
  have hl : (A ∩ Q).card ≤ 1 := by
    refine card_le_one_iff.mpr ?_
    intro x y hx hy
    by_contra h
    exact ((G.compl_adj x y).mp
      (hq.isClique (mem_inter.mp hx).2 (mem_inter.mp hy).2 h)).2
        (ha.isClique (mem_inter.mp hx).1 (mem_inter.mp hy).1 h)
  have hl' : 2 ≤ (A \ Q).card := by
    have hm := card_sdiff_add_card_inter A Q
    rw [ha.card_eq] at hm
    omega
  have hz : mass G (Q \ A) (Q \ A) = 0 := by
    unfold mass degreeIn
    refine sum_eq_zero fun x hx => card_filter_eq_zero_iff.mpr fun y hy h => ?_
    exact ((G.compl_adj x y).mp
      (hq.isClique (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 h.ne)).2 h
  have hp : 0 < mass G (A \ Q) (A \ Q) := by
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hl'
    have hm := ha.isClique (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 hxy
    exact lt_of_lt_of_le (show 0 < degreeIn G x (A \ Q) from
      card_pos.mpr ⟨y, mem_filter.mpr ⟨hy,hm⟩⟩)
      (single_le_sum (f := fun z => degreeIn G z (A \ Q)) (fun _ _ => Nat.zero_le _) hx)
  have heq : (Q \ A).card = (A \ Q).card := by
    rw [← ht, ← hu, card_sdiff_of_subset (show T ⊆ S \ A from inter_subset_left),
      card_sdiff_of_subset (show T ⊆ S \ Q from inter_subset_right), h1, h2]
  rw [ht,hz,heq] at h3
  rw [hu] at h4
  omega

private lemma force_four (hs : S.card = 8)
    (bad : ∀ K ⊆ S, mono3 G K → clear3 G (S \ K))
    (hA : A ⊆ S) (ha : G.IsNClique 3 A) : ∃ Q ⊆ S, G.IsNClique 4 Q := by
  classical
  let X := S \ A
  have hx : X.card = 5 := by unfold X; rw [card_sdiff_of_subset hA,hs,ha.card_eq]
  have hf := bad A hA (Or.inl ha)
  let N (a : V) := X.filter (G.Adj a)
  have many (a : V) (ha' : a ∈ A) : 3 ≤ (N a).card := by
    have hb : degreeIn Gᶜ a X ≤ 2 := by
      by_contra! h3
      let _ : DecidablePred (Gᶜ.Adj a) := fun _ => Classical.propDecidable _
      have h4 : 3 ≤ (X.filter (Gᶜ.Adj a)).card := h3
      rcases three_two G _ h4 with ⟨K,hK,hk⟩ | ⟨K,hK,hk⟩
      · exact hf K (hK.trans (filter_subset _ _)) (Or.inl hk)
      exact single_color hs bad hA ha
        (insert_subset (hA ha') (hK.trans ((filter_subset _ _).trans sdiff_subset)))
        (hk.insert fun y hy => (mem_filter.mp (hK hy)).2)
    have ht := two_colors G X a
    have hn : a ∉ X := fun h => (mem_sdiff.mp h).2 ha'
    rw [erase_eq_of_notMem hn, hx] at ht
    change 3 ≤ degreeIn G a X
    omega
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < A.card by rw [ha.card_eq]; decide)
  have ht := ha.erase_of_mem hc
  obtain ⟨a,b,_,hab⟩ := card_eq_two.mp ht.card_eq
  have hac : a ∈ A := (mem_erase.mp (show a ∈ A.erase c by rw [hab]; simp)).2
  have hbc : b ∈ A := (mem_erase.mp (show b ∈ A.erase c by rw [hab]; simp)).2
  have hu : (N a ∪ N b).card ≤ 5 :=
    (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans hx.le
  have hm := card_union_add_card_inter (N a) (N b)
  have := many a hac
  have := many b hbc
  obtain ⟨x,hx'⟩ := card_pos.mp (show 0 < (N a ∩ N b).card by omega)
  obtain ⟨hxa,hxb⟩ := mem_inter.mp hx'
  have hxX := (mem_filter.mp hxa).1
  have hxS := (mem_sdiff.mp hxX).1
  have hp (y) (hy : y ∈ A.erase c) : G.Adj x y := by
    rw [hab] at hy
    rcases mem_insert.mp hy with rfl | hy
    · exact (mem_filter.mp hxa).2.symm
    obtain rfl := mem_singleton.mp hy
    exact (mem_filter.mp hxb).2.symm
  have hg := bad _ (insert_subset hxS ((erase_subset c A).trans hA)) (Or.inl (ht.insert hp))
  have hxc : G.Adj x c := by
    by_contra hno
    have hcc : c ∈ S \ insert x (A.erase c) := mem_sdiff.mpr ⟨hA hc,
      fun h => (mem_insert.mp h).elim
        (fun he => (mem_sdiff.mp hxX).2 (he ▸ hc)) (notMem_erase c A)⟩
    have hv := two_neighbors hg hcc
    have hsub : N c ⊆ (S \ insert x (A.erase c)).filter (G.Adj c) := by
      intro y hy
      obtain ⟨hyX,hadj⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hyX).1, ?_⟩, hadj⟩
      intro h
      rcases mem_insert.mp h with rfl | hy'
      · exact hno hadj.symm
      exact (mem_sdiff.mp hyX).2 (mem_erase.mp hy').2
    exact (by decide : ¬3 ≤ 2) ((many c hc).trans ((card_le_card hsub).trans hv))
  refine ⟨insert x A, insert_subset hxS hA, ha.insert fun y hy => ?_⟩
  by_cases h : y = c
  · exact h.symm ▸ hxc
  exact hp y (mem_erase.mpr ⟨h,hy⟩)

private lemma split_four (hs : S.card = 8)
    (bad : ∀ K ⊆ S, mono3 G K → clear3 G (S \ K))
    (hQ : Q ⊆ S) (hq : G.IsNClique 4 Q) : False := by
  classical
  let Y := S \ Q
  have hY : Y.card = 4 := by unfold Y; rw [card_sdiff_of_subset hQ,hs,hq.card_eq]
  have hn {a} (ha : a ∈ Q) : a ∉ Y := fun h => (mem_sdiff.mp h).2 ha
  have reg (a) (ha : a ∈ Q) (z) (hz : z ∈ insert a Y) :
      degreeIn G z (insert a Y) = 2 := by
    have hc := bad (Q.erase a) ((erase_subset _ _).trans hQ) (Or.inl (hq.erase_of_mem ha))
    have he : S \ Q.erase a = insert a Y := by
      ext y
      simp only [Y,mem_sdiff,mem_insert,mem_erase]
      by_cases he : y = a
      · simp [he,hQ ha]
      simp [he]
    rw [he] at hc
    exact hc.regular (by rw [card_insert_of_notMem (hn ha),hY]) hz
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < Q.card by rw [hq.card_eq]; decide)
  have hdeg : (Y.filter (G.Adj a)).card = 2 := by
    have hh := reg a ha a (mem_insert_self ..)
    unfold degreeIn at hh
    rw [filter_insert, ite_eq_right (show ¬ G.Adj a a from fun h => h.ne rfl)] at hh
    exact hh
  have complete (y) (hy : y ∈ Y.filter (G.Adj a)) (b) (hb : b ∈ Q) : G.Adj y b := by
    obtain ⟨hyY, hadj⟩ := mem_filter.mp hy
    have hv := reg a ha y (mem_insert_of_mem hyY)
    have hw := reg b hb y (mem_insert_of_mem hyY)
    unfold degreeIn at hv hw
    rw [filter_insert, ite_eq_left hadj.symm, card_insert_of_notMem
      (show a ∉ Y.filter (G.Adj y) from fun h => hn ha (mem_filter.mp h).1)] at hv
    by_contra hno
    rw [filter_insert, ite_eq_right hno] at hw
    omega
  obtain ⟨y,hy,z,hz,hyz⟩ := one_lt_card.mp (by omega : 1 < (Y.filter (G.Adj a)).card)
  have hyY := (mem_filter.mp hy).1
  have hzY := (mem_filter.mp hz).1
  obtain ⟨P,hP,hp⟩ := exists_subset_card_eq (show 2 ≤ Q.card by rw [hq.card_eq]; decide)
  have hc : G.IsNClique 2 P := ⟨hq.isClique.subset (coe_subset.mpr hP),hp⟩
  have hc' : G.IsNClique 2 (Q \ P) :=
    ⟨hq.isClique.subset (coe_subset.mpr sdiff_subset),by rw [card_sdiff_of_subset hP,hp,hq.card_eq]⟩
  have hu := bad _ (insert_subset (mem_sdiff.mp hyY).1 (hP.trans hQ))
    (Or.inl (hc.insert fun b hb => complete _ hy b (hP hb)))
  refine hu (insert z (Q \ P)) ?_
    (Or.inl (hc'.insert fun b hb => complete _ hz b (mem_sdiff.mp hb).1))
  refine subset_sdiff.mpr ⟨insert_subset (mem_sdiff.mp hzY).1 (sdiff_subset.trans hQ),?_⟩
  rw [disjoint_insert_left,disjoint_insert_right]
  exact ⟨fun h => (mem_insert.mp h).elim hyz.symm
    (fun h' => (mem_sdiff.mp hzY).2 (hP h')),
    fun h => (mem_sdiff.mp hyY).2 (mem_sdiff.mp h).1,sdiff_disjoint⟩

/-- Moon's eight-vertex case, with both colours allowed in the packing. -/
theorem moon_eight (G : SimpleGraph V) (S : Finset V) (hs : S.card = 8) :
    ∃ A ⊆ S, (G.IsNClique 3 A ∨ Gᶜ.IsNClique 3 A) ∧
      ∃ B ⊆ S \ A, G.IsNClique 3 B ∨ Gᶜ.IsNClique 3 B := by
  by_contra h
  have bad : ∀ K ⊆ S, mono3 G K → clear3 G (S \ K) := by
    intro K hk hm L hl hL
    exact h ⟨K,hk,hm,L,hl,hL⟩
  obtain ⟨A,hA,hc⟩ := six_triangle G S (by omega)
  rcases hc with hc | hc
  · obtain ⟨Q,hQ,hq⟩ := force_four hs bad hA hc
    exact split_four hs bad hQ hq
  have bad' : ∀ K ⊆ S, mono3 Gᶜ K → clear3 Gᶜ (S \ K) := by
    intro K hk hm
    unfold mono3 at hm
    rw [compl_compl] at hm
    exact (bad K hk hm.symm).flip
  obtain ⟨Q,hQ,hq⟩ := force_four hs bad' hA hc
  exact split_four hs bad' hQ hq

private theorem triangle_pack (G : SimpleGraph V) (S : Finset V) (hs : S.card ≠ 5) :
    ∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ K ∈ P, mono3 G K) ∧ P.biUnion id ⊆ S ∧
      S.card - (P.biUnion id).card ≤ 4 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : S.card ≤ 4
    · exact ⟨∅, by simp, by simp, by simp, by simpa⟩
    obtain ⟨A,hA,ha,P,hd,hp,hsub,hsmall⟩ :
        ∃ A ⊆ S, mono3 G A ∧ ∃ P : Finset (Finset V),
          (P : Set (Finset V)).PairwiseDisjoint id ∧ (∀ K ∈ P, mono3 G K) ∧
          P.biUnion id ⊆ S \ A ∧ (S \ A).card - (P.biUnion id).card ≤ 4 := by
      by_cases eight : S.card = 8
      · obtain ⟨A,hA,ha,B,hB,hb⟩ := moon_eight G S eight
        have ca := ha.elim (·.card_eq) (·.card_eq)
        have cb := hb.elim (·.card_eq) (·.card_eq)
        refine ⟨A,hA,ha,{B},by simp,?_,?_,?_⟩
        · intro K hk
          obtain rfl := mem_singleton.mp hk
          exact hb
        · rw [singleton_biUnion,id_eq]
          exact hB
        rw [card_sdiff_of_subset hA, eight, ca, singleton_biUnion, id_eq, cb]
        decide
      obtain ⟨A,hA,ha⟩ := six_triangle G S (by omega)
      have ca := ha.elim (·.card_eq) (·.card_eq)
      exact ⟨A,hA,ha,ih (S \ A) (sdiff_ssubset hA (card_pos.mp (by omega)))
        (by rw [card_sdiff_of_subset hA]; omega)⟩
    obtain ⟨hu,hdis⟩ := subset_sdiff.mp hsub
    refine ⟨insert A P,?_,?_,?_,?_⟩
    · rw [coe_insert]
      refine hd.insert fun K hK _ => ?_
      exact hdis.symm.mono_right (fun _ hx => mem_biUnion.mpr ⟨K,hK,hx⟩)
    · intro K hK
      rcases mem_insert.mp hK with rfl | hK
      · exact ha
      exact hp K hK
    · rw [biUnion_insert,id_eq]
      exact union_subset hA hu
    rw [card_sdiff_of_subset hA] at hsmall
    rw [biUnion_insert,id_eq,card_union_of_disjoint hdis.symm]
    omega

/-- The exact uniform value in Moon's triangle problem once n reaches six. -/
theorem moon_formula {n : ℕ} (hn : 6 ≤ n) :
    f 3 n = erdos_1015.answer 3 n := by
  have hr : classicalRamsey 3 (3-1) = 3 := ramsey_three_two
  have h : CanLeave 3 n (erdos_1015.answer 3 n) := by
    intro G
    obtain ⟨P,hd,hp,hsub,hsmall⟩ := triangle_pack G univ (by rw [card_fin]; omega)
    have hl := card_le_card hsub
    rw [card_fin] at hsmall hl
    refine ⟨P,hd,hp,round_bound hl ?_ (by rw [hr]; omega)⟩
    rw [packed_card (G := G) (t := 3) hd hp]
    exact dvd_mul_left ..
  exact le_antisymm (Nat.sInf_le (s := {b | CanLeave 3 n b}) h)
    (lower (by decide) (by rw [hr]; omega) (Nat.sInf_mem (s := {b | CanLeave 3 n b}) ⟨_,h⟩))

/-- Before the diagonal Ramsey number a colouring can force every vertex
to stay uncovered. -/
theorem before_ramsey {n t : ℕ} (hn : n < classicalRamsey t t) : f t n = n := by
  have h : CanLeave t n n := fun _ => ⟨∅, by simp, by simp, by simp⟩
  apply le_antisymm (Nat.sInf_le (s := {b | CanLeave t n b}) h)
  by_contra! hf
  change f t n < n at hf
  have hc : CanLeave t n (f t n) := Nat.sInf_mem (s := {b | CanLeave t n b}) ⟨n,h⟩
  apply (not_le.mpr hn)
  unfold classicalRamsey graphRamsey
  apply Nat.sInf_le
  intro G
  obtain ⟨P,_,hp,hl⟩ := hc G
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (P.biUnion id).card by omega)
  obtain ⟨K,hK,_⟩ := mem_biUnion.mp hx
  rcases hp K hK with h | h
  · exact Or.inl ((not_cliqueFree_iff_top_isContained _).mp h.not_cliqueFree)
  exact Or.inr ((not_cliqueFree_iff_top_isContained _).mp h.not_cliqueFree)

/-- Exact triangle deficit at every order, including the five-vertex exception. -/
theorem triangle_all (n : ℕ) :
    f 3 n = if n < 6 then n else 2 + (n - 2) % 3 := by
  split
  · apply before_ramsey
    rwa [ramsey_three_three]
  simpa only [erdos_1015.answer, show 3 - 1 = 2 by decide, ramsey_three_two] using
    moon_formula (n := n) (by omega)

theorem onset_three : onset 3 = 6 := by
  apply le_antisymm
  · exact Nat.sInf_le (s := {n | ∀ m ≥ n, f 3 m = erdos_1015.answer 3 m})
      (fun _ h => moon_formula h)
  have hl := (onset_sandwich (t := 3) (by decide)).1
  rw [ramsey_three_three] at hl
  omega

end Erdos1015

#print axioms Erdos1015.ramsey_three_two
#print axioms Erdos1015.ramsey_three_three
#print axioms Erdos1015.moon_eight
#print axioms Erdos1015.moon_formula
#print axioms Erdos1015.before_ramsey
#print axioms Erdos1015.triangle_all
#print axioms Erdos1015.onset_three
