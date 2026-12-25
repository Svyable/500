/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CubicPrune

namespace Erdos934Subcubic

open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A shortest representative in every nonempty tip fiber. -/
theorem shortest_repr (a b : V) :
    ∃ repr : V → List V, ∀ x ∈ tipSet G a b,
      repr x ∈ words G 3 a b ∧ (tipPair a b (repr x)).2=x ∧
      ∀ p∈words G 3 a b, (tipPair a b p).2=x → (repr x).length≤p.length := by
  classical
  have hr : ∀ x : V, ∃ q : List V, x∈tipSet G a b →
      q∈words G 3 a b ∧ (tipPair a b q).2=x ∧
      ∀ p∈words G 3 a b, (tipPair a b p).2=x → q.length≤p.length := by
    intro x
    by_cases hx : x∈tipSet G a b
    · let S := (words G 3 a b).filter fun p => (tipPair a b p).2=x
      obtain ⟨p,hp,hpx⟩ := mem_image.mp hx
      have hs : S.Nonempty := ⟨p,mem_filter.mpr ⟨hp,hpx⟩⟩
      obtain ⟨q,hq,hmin⟩ := S.exists_min_image List.length hs
      exact ⟨q,fun _ => ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2,
        fun p hp hpx => hmin p (mem_filter.mpr ⟨hp,hpx⟩)⟩⟩
    · exact ⟨[],fun h => False.elim (hx h)⟩
  choose repr hrepr using hr
  exact ⟨repr,hrepr⟩

omit [Fintype V] [DecidableEq V] in
private theorem append_singleton_inj {l m : List V} {x y : V}
    (h : l++[x]=m++[y]) : l=m ∧ x=y := by
  have hh := congrArg List.reverse h
  simp at hh
  exact ⟨by simpa using hh.2,hh.1⟩

/-- Root-specific deletion inequality, counting the two excess extensions of
each duplicate tip word plus unchanged opposite-side collisions. -/
theorem root_fiber_deficit (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    {a b c d : V} (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
    G.edgeFinset.card + 2*(15-(tipSet G a b).card) +
      (tipSet G a b∩tipSet G a c).card + (tipSet G a b∩tipSet G a d).card ≤ 61 := by
  classical
  obtain ⟨repr,hr⟩ := shortest_repr G a b
  let W := words G 3 a b
  let X := tipSet G a b
  let tp := fun l : List V => (tipPair a b l).2
  let N := W.filter fun p => repr (tp p) ≠ p
  let C := W.filter fun p => repr (tp p) = p
  let Ext := fun p : List V => ((G.neighborFinset (tp p)).erase (tipPair a b p).1).image fun v => p++[v]
  let L := N.biUnion Ext
  have hrepr (p : List V) (hp : p∈W) := hr (tp p) (mem_image.mpr ⟨p,hp,rfl⟩)
  have hCeq : C = X.image repr := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      exact mem_image.mpr ⟨tp p,mem_image.mpr ⟨p,hp,rfl⟩,hp'⟩
    · intro hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      obtain ⟨hq,ht,hmin⟩ := hr x hx
      exact mem_filter.mpr ⟨hq,by change repr (tipPair a b (repr x)).2=repr x; rw [ht]⟩
  have hC : C.card=X.card := by
    rw [hCeq]
    apply card_image_iff.mpr
    intro x hx y hy hxy
    have hx' := (hr x hx).2.1
    have hy' := (hr y hy).2.1
    rw [hxy,hy'] at hx'
    exact hx'.symm
  have hW : W.card=15 := by change (words G 3 a b).card=15; rw [words_card_eq G hc 3 a b hab]; decide
  have hNC : N = W\C := by ext p; simp [N,C]; tauto
  have hN : N.card=15-X.card := by
    rw [hNC,card_sdiff_of_subset (filter_subset _ _),hW,hC]
  have hLcard : L.card=2*N.card := by
    have hdis : (N:Set (List V)).PairwiseDisjoint Ext := by
      intro p hp q hq hpq
      change Disjoint (Ext p) (Ext q)
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨x,hx,he⟩ := mem_image.mp hz
      obtain ⟨y,hy,he'⟩ := mem_image.mp hz'
      exact hpq (append_singleton_inj (he.trans he'.symm)).1
    dsimp [L]
    rw [card_biUnion hdis]
    have hext : ∀ p∈N,(Ext p).card=2 := by
      intro p hp
      have hp' := (mem_filter.mp hp).1
      have hadj := tip_adj G hab hp'
      dsimp [Ext]
      rw [card_image_of_injective _ (fun x y h => (append_singleton_inj h).2),
        card_erase_of_mem (by simpa using hadj.symm),hc _ _ hadj]
    rw [sum_congr rfl hext,sum_const]
    simp [mul_comm]
  have hLsub : L⊆words G 4 a b := by
    intro p hp
    obtain ⟨q,hq,hp'⟩ := mem_biUnion.mp hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp'
    exact append_mem_words G (mem_filter.mp hq).1
      (by simpa using (mem_erase.mp hx).2) (mem_erase.mp hx).1
  have hretain : ∀ p ∈ words G 4 a b,
      ∃ q ∈ words G 4 a b \ L, terminal a b p=terminal a b q := by
    suffices H : ∀ n : ℕ, ∀ p ∈ words G 4 a b, p.length=n →
      ∃ q ∈ words G 4 a b \ L, terminal a b p=terminal a b q by
      exact fun p hp => H p.length p hp rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p hp hn
      by_cases hpL : p∈L
      · obtain ⟨r,hr',hp'⟩ := mem_biUnion.mp hpL
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hp'
        have hrW : r∈W := (mem_filter.mp hr').1
        obtain ⟨hq,hqt,hql⟩ := hrepr r hrW
        let q := repr (tp r)
        have hqW : q∈W := hq
        have hqtip : tp q=tp r := hqt
        have hqle : q.length≤r.length := hql r hrW rfl
        have hqadj := tip_adj G hab hqW
        by_cases hvq : v=(tipPair a b q).1
        · have hlen : q.length<n := by simp at hn; omega
          obtain ⟨z,hz,hze⟩ := ih q.length hlen q (words_mono G 3 a b hqW) rfl
          refine ⟨z,hz,?_⟩
          rw [terminal_append]
          change s(tp r,v)=terminal a b z
          rw [← hqtip,hvq]
          exact Sym2.eq_swap.trans hze
        · have hadj' : G.Adj (tipPair a b q).2 v := by
            change G.Adj (tp q) v
            rw [hqtip]
            simpa using (mem_erase.mp hv).2
          have hqappend := append_mem_words G hqW hadj' hvq
          have hnL : q++[v]∉L := by
            intro hh
            obtain ⟨s,hs,hmem⟩ := mem_biUnion.mp hh
            obtain ⟨w,hw,he⟩ := mem_image.mp hmem
            have hsq := (append_singleton_inj he).1
            subst s
            exact (mem_filter.mp hs).2 (by change repr (tp q)=q; rw [hqtip])
          exact ⟨q++[v],mem_sdiff.mpr ⟨hqappend,hnL⟩,by
            rw [terminal_append,terminal_append]; change s(tp r,v)=s(tp q,v); rw [hqtip]⟩
      · exact ⟨p,mem_sdiff.mpr ⟨hp,hpL⟩,rfl⟩
  let F := fun v : V => (words G 3 a v).filter fun p => (tipPair a v p).2∈X
  let R := (F c).image (List.cons c) ∪ (F d).image (List.cons d)
  have hRdis : Disjoint ((F c).image (List.cons c)) ((F d).image (List.cons d)) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨p,hp,he⟩ := mem_image.mp hz
    obtain ⟨q,hq,he'⟩ := mem_image.mp hz'
    exact hcd (List.cons.inj (he.trans he'.symm)).1
  have hRsub : R⊆(words G 4 b a).erase [] := by
    intro r hr
    rcases mem_union.mp hr with hr | hr
    · obtain ⟨m,hm,rfl⟩ := mem_image.mp hr
      exact mem_erase.mpr ⟨List.cons_ne_nil _ _, (cons_mem_words G).mpr
        ⟨Ne.symm hbc,hac,(mem_filter.mp hm).1⟩⟩
    · obtain ⟨m,hm,rfl⟩ := mem_image.mp hr
      exact mem_erase.mpr ⟨List.cons_ne_nil _ _, (cons_mem_words G).mpr
        ⟨Ne.symm hbd,had,(mem_filter.mp hm).1⟩⟩
  have hFc : ∀ v, (X∩tipSet G a v).card ≤ (F v).card := by
    intro v
    have him : (F v).image (fun l => (tipPair a v l).2)=X∩tipSet G a v := by
      ext x
      constructor
      · intro hx
        obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
        exact mem_inter.mpr ⟨(mem_filter.mp hl).2,mem_image.mpr ⟨l,(mem_filter.mp hl).1,rfl⟩⟩
      · intro hx
        obtain ⟨l,hl,rfl⟩ := mem_image.mp (mem_inter.mp hx).2
        exact mem_image.mpr ⟨l,mem_filter.mpr ⟨hl,(mem_inter.mp hx).1⟩,rfl⟩
    rw [← him]
    exact card_image_le
  have hRcard : (X∩tipSet G a c).card+(X∩tipSet G a d).card≤R.card := by
    unfold R
    rw [card_union_of_disjoint hRdis,card_image_of_injective _ (fun x y h => (List.cons.inj h).2),
      card_image_of_injective _ (fun x y h => (List.cons.inj h).2)]
    exact Nat.add_le_add (hFc c) (hFc d)
  let D : Finset (Sum (List V) (List V)) := L.image Sum.inl ∪ R.image Sum.inr
  let T := tokens G a b
  let f := tokenEdge a b
  have hDsub : D⊆T := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
      exact token_left G (hLsub hl)
    · obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
      exact token_right G (mem_erase.mp (hRsub hr)).2 (mem_erase.mp (hRsub hr)).1
  have hDcard : D.card=L.card+R.card := by
    have hd : Disjoint (L.image Sum.inl : Finset (Sum (List V) (List V))) (R.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
      obtain ⟨r,hr,he⟩ := mem_image.mp hy
      cases he
    unfold D
    rw [card_union_of_disjoint hd,card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ Sum.inr_injective]
  have hleftret (p : List V) (hp : p∈words G 4 a b) :
      ∃ z ∈ T\D, tokenEdge a b (.inl p)=f z := by
    obtain ⟨q,hq,he⟩ := hretain p hp
    refine ⟨Sum.inl q,mem_sdiff.mpr ⟨token_left G (mem_sdiff.mp hq).1,?_⟩,he⟩
    intro hh
    rcases mem_union.mp hh with hh | hh
    · obtain ⟨l,hl,h⟩ := mem_image.mp hh
      exact (mem_sdiff.mp hq).2 ((Sum.inl.inj h) ▸ hl)
    · obtain ⟨r,hr,h⟩ := mem_image.mp hh
      cases h
  have hrightret (r : List V) (hr' : r∈R) :
      ∃ z∈T\D, tokenEdge a b (.inr r)=f z := by
    rcases mem_union.mp hr' with hr' | hr'
    · obtain ⟨m,hm,rfl⟩ := mem_image.mp hr'
      obtain ⟨l,hl,he⟩ := mem_image.mp (mem_filter.mp hm).2
      obtain ⟨p,hp,hp'⟩ := overlap_collision G hbc hab hac hl (mem_filter.mp hm).1 he
      obtain ⟨z,hz,hze⟩ := hleftret p hp
      exact ⟨z,hz,hp'.symm.trans hze⟩
    · obtain ⟨m,hm,rfl⟩ := mem_image.mp hr'
      obtain ⟨l,hl,he⟩ := mem_image.mp (mem_filter.mp hm).2
      obtain ⟨p,hp,hp'⟩ := overlap_collision G hbd hab had hl (mem_filter.mp hm).1 he
      obtain ⟨z,hz,hze⟩ := hleftret p hp
      exact ⟨z,hz,hp'.symm.trans hze⟩
  have him : (T\D).image f = T.image f := by
    apply le_antisymm (image_subset_image sdiff_subset)
    intro e he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    by_cases hn : z∈D
    · rcases mem_union.mp hn with hn | hn
      · obtain ⟨l,hl,rfl⟩ := mem_image.mp hn
        obtain ⟨u,hu,hu'⟩ := hleftret l (hLsub hl)
        exact mem_image.mpr ⟨u,hu,hu'.symm⟩
      · obtain ⟨r,hr',rfl⟩ := mem_image.mp hn
        obtain ⟨u,hu,hu'⟩ := hrightret r hr'
        exact mem_image.mpr ⟨u,hu,hu'.symm⟩
    · exact mem_image.mpr ⟨z,mem_sdiff.mpr ⟨hz,hn⟩,rfl⟩
  have hTcard : T.card=61 := tokens_card_eq G hc hab
  have hDle := card_le_card hDsub
  rw [hTcard,hDcard,hLcard,hN] at hDle
  have hcard : ((T\D).image f).card ≤ (T\D).card := card_image_le
  rw [him,show T.image f=ball G 4 a b from tokens_image_ball G a b,
    card_sdiff_of_subset hDsub,hTcard,hDcard,hLcard,hN] at hcard
  have he := card_le_card (edge_subset_ball_four G hfar a b hab)
  change G.edgeFinset.card + 2*(15-X.card)+(X∩tipSet G a c).card+(X∩tipSet G a d).card≤61
  omega

theorem edge_card_four_le_54 (hdeg : ∀ v, (G.neighborFinset v).card ≤ 3)
    (hfar : ¬HasFarEdges G 4) (a b : V) (hab : G.Adj a b) :
    G.edgeFinset.card≤54 := by
  by_contra! hm
  have hc : CubicOnSupport G := by
    intro x y hxy
    have h := hdeg y
    by_contra hne
    have hlow : (G.neighborFinset y).card≤2 := by omega
    have hbad := edge_card_four_low_le G hdeg hfar x y hxy hlow
    omega
  have hdegA := hc b a hab.symm
  obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := card_eq_three.mp hdegA
  have hax : G.Adj a x := by
    apply (G.mem_neighborFinset _ _).mp
    rw [he]; simp
  have hay : G.Adj a y := by
    apply (G.mem_neighborFinset _ _).mp
    rw [he]; simp
  have haz : G.Adj a z := by
    apply (G.mem_neighborFinset _ _).mp
    rw [he]; simp
  let A := tipSet G a x
  let B := tipSet G a y
  let C := tipSet G a z
  have hA := root_fiber_deficit G hc hfar hax hay haz hxy hxz hyz
  have hB := root_fiber_deficit G hc hfar hay hax haz hxy.symm hyz hxz
  have hC := root_fiber_deficit G hc hfar haz hax hay hxz.symm hyz.symm hxy
  change G.edgeFinset.card+2*(15-A.card)+(A∩B).card+(A∩C).card≤61 at hA
  change G.edgeFinset.card+2*(15-B.card)+(B∩A).card+(B∩C).card≤61 at hB
  change G.edgeFinset.card+2*(15-C.card)+(C∩A).card+(C∩B).card≤61 at hC
  rw [inter_comm B A] at hB
  rw [inter_comm C A,inter_comm C B] at hC
  have hA15 : A.card≤15 := by
    unfold A tipSet
    exact card_image_le.trans (by rw [words_card_eq G hc 3 a x hax]; decide)
  have hB15 : B.card≤15 := by
    unfold B tipSet
    exact card_image_le.trans (by rw [words_card_eq G hc 3 a y hay]; decide)
  have hC15 : C.card≤15 := by
    unfold C tipSet
    exact card_image_le.trans (by rw [words_card_eq G hc 3 a z haz]; decide)
  have h1 := card_union_add_card_inter A B
  have h2 := card_union_add_card_inter (A∪B) C
  have hsub : (A∪B)∩C ⊆ (A∩C)∪(B∩C) := by
    intro p hp
    simp only [mem_inter,mem_union] at hp ⊢
    tauto
  have h3 := (card_le_card hsub).trans (card_union_le (A∩C) (B∩C))
  have hcard : (A∪B∪C).card≤(active G).card :=
    card_le_card (union_subset (union_subset (tipSet_subset_active G hax) (tipSet_subset_active G hay))
      (tipSet_subset_active G haz))
  have hcount := active_degree_sum G hc
  omega

/-- The exact threshold-style consequence in endpoint-distance form:
55 edges suffice to force a far pair in any finite subcubic graph. -/
theorem far_edges_of_55 (hdeg : ∀ v, (G.neighborFinset v).card≤3)
    (hm : 55≤G.edgeFinset.card) : HasFarEdges G 4 := by
  by_contra hfar
  obtain ⟨e,he⟩ := card_pos.mp (show 0<G.edgeFinset.card by omega)
  induction e using Sym2.inductionOn with
  | hf a b =>
    have hab : G.Adj a b := by simpa using he
    have h := edge_card_four_le_54 G hdeg hfar a b hab
    omega

end Erdos934Subcubic
