/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CubicPrune
import Mathlib.Tactic.FinCases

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
            exact (mem_filter.mp hs).2 (by rw [hqtip])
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


/-- The third neighbor of a cubic vertex, after removing two distinct ones. -/
theorem third_neighbor (hc : CubicOnSupport G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : a ≠ c) :
    ∃ d, G.Adj b d ∧ d ≠ a ∧ d ≠ c ∧ G.neighborFinset b = {a,c,d} := by
  classical
  let S := ((G.neighborFinset b).erase a).erase c
  have ha : a ∈ G.neighborFinset b := by simpa using hab.symm
  have hcm : c ∈ (G.neighborFinset b).erase a := mem_erase.mpr ⟨hac.symm,by simpa using hbc⟩
  have hS : S.card=1 := by
    dsimp [S]
    rw [card_erase_of_mem hcm,card_erase_of_mem ha,hc a b hab]
  obtain ⟨d,hd⟩ := card_eq_one.mp hS
  have hm : d∈S := by rw [hd]; simp
  obtain ⟨hdc,hd'⟩ := mem_erase.mp hm
  obtain ⟨hda,hdm⟩ := mem_erase.mp hd'
  refine ⟨d,by simpa using hdm,hda,hdc,?_⟩
  ext x
  have hh : x∈S ↔ x=d := by rw [hd]; simp
  change x ∈ G.neighborFinset b ↔ x∈({a,c,d}:Finset V)
  simp only [S,mem_erase] at hh
  simp only [mem_insert,mem_singleton]
  by_cases hxa : x=a
  · subst x; simp [ha]
  by_cases hxc : x=c
  · subst x; simp [(mem_erase.mp hcm).2]
  · simpa [hxa,hxc] using hh

/-- Exact cone splitting at a supplied cubic neighbor list. -/
theorem cone_split (a b c d : V) (h : G.neighborFinset b = {a,c,d})
    (hac : a≠c) (had : a≠d) (k : ℕ) :
    cone G (k+1) a b = insert s(a,b) (cone G k b c ∪ cone G k b d) := by
  classical
  have hh : ({a,c,d}:Finset V).erase a = {c,d} := by
    ext x
    simp only [mem_erase,mem_insert,mem_singleton]
    by_cases hh : x=a
    · subst x; simp [hac,had]
    · simp [hh]
  simp only [cone,h,hh]
  ext e
  simp

theorem cone_zero (a b : V) : cone G 0 a b = {s(a,b)} := rfl

theorem cone_mono {k l : ℕ} (h : k≤l) (a b : V) :
    cone G k a b ⊆ cone G l a b :=
  monotone_nat_of_le_succ (fun m => cone_mono_succ G m a b) h

set_option maxHeartbeats 2000000 in
theorem cycle_3_ball_bound (hc : CubicOnSupport G)
    (v : Fin 3 → V) (hv : Function.Injective v)
    (h0 : G.Adj (v 0) (v 1))
    (h1 : G.Adj (v 1) (v 2))
    (h2 : G.Adj (v 2) (v 0)) :
    (ball G 4 (v 0) (v 1)).card ≤ 40 := by
  classical
  have hdeg (x : V) : (G.neighborFinset x).card ≤ 3 := by
    by_cases h : (G.neighborFinset x).Nonempty
    · obtain ⟨y,hy⟩ := h
      have ha : G.Adj y x := (G.mem_neighborFinset x y).mp hy |>.symm
      rw [hc y x ha]
    · have hz : (G.neighborFinset x).card=0 := by
        by_contra hn
        exact h (card_pos.mp (Nat.pos_of_ne_zero hn))
      omega
  obtain ⟨o0,ho0,hp0,hq0,hn0⟩ := third_neighbor G hc h2 h0
    (fun he => (by decide : (2:Fin 3)≠1) (hv he))
  have hn0' : G.neighborFinset (v 0) = {v 1,v 2,o0} := by rw [hn0]; ext x; simp only [mem_insert,mem_singleton]; tauto
  have hf0 := cone_split G (v 2) (v 0) (v 1) o0 hn0
    (fun he => (by decide : (2:Fin 3)≠1) (hv he)) hp0.symm
  have hr0 := cone_split G (v 1) (v 0) (v 2) o0 hn0'
    (fun he => (by decide : (1:Fin 3)≠2) (hv he)) hq0.symm
  obtain ⟨o1,ho1,hp1,hq1,hn1⟩ := third_neighbor G hc h0 h1
    (fun he => (by decide : (0:Fin 3)≠2) (hv he))
  have hn1' : G.neighborFinset (v 1) = {v 2,v 0,o1} := by rw [hn1]; ext x; simp only [mem_insert,mem_singleton]; tauto
  have hf1 := cone_split G (v 0) (v 1) (v 2) o1 hn1
    (fun he => (by decide : (0:Fin 3)≠2) (hv he)) hp1.symm
  have hr1 := cone_split G (v 2) (v 1) (v 0) o1 hn1'
    (fun he => (by decide : (2:Fin 3)≠0) (hv he)) hq1.symm
  obtain ⟨o2,ho2,hp2,hq2,hn2⟩ := third_neighbor G hc h1 h2
    (fun he => (by decide : (1:Fin 3)≠0) (hv he))
  have hn2' : G.neighborFinset (v 2) = {v 0,v 1,o2} := by rw [hn2]; ext x; simp only [mem_insert,mem_singleton]; tauto
  have hf2 := cone_split G (v 1) (v 2) (v 0) o2 hn2
    (fun he => (by decide : (1:Fin 3)≠0) (hv he)) hp2.symm
  have hr2 := cone_split G (v 0) (v 2) (v 1) o2 hn2'
    (fun he => (by decide : (0:Fin 3)≠1) (hv he)) hq2.symm
  let S := (univ : Finset (Fin 3)).image (fun i => s(v i,v (i+1)))
  let Cover := S ∪ cone G 3 (v 0) o0 ∪ cone G 3 (v 1) o1 ∪ cone G 2 (v 2) o2
  have hSc : S.card ≤ 3 := card_image_le.trans (by simp)
  have hSsub : S ⊆ Cover := by intro e he; exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (he))))))
  have he0 : s(v 0,v 1) ∈ Cover :=
    hSsub (mem_image.mpr ⟨0,mem_univ _,rfl⟩)
  have he0' : s(v 1,v 0) ∈ Cover := by rw [Sym2.eq_swap]; exact he0
  have hsub0 : cone G 3 (v 0) o0 ⊆ Cover := by intro e he; exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr he)))))
  have hC0 := cone_card_le G hdeg 3 (v 0) o0 ho0
  norm_num [binaryBound] at hC0
  have he1 : s(v 1,v 2) ∈ Cover :=
    hSsub (mem_image.mpr ⟨1,mem_univ _,rfl⟩)
  have he1' : s(v 2,v 1) ∈ Cover := by rw [Sym2.eq_swap]; exact he1
  have hsub1 : cone G 3 (v 1) o1 ⊆ Cover := by intro e he; exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr he)))
  have hC1 := cone_card_le G hdeg 3 (v 1) o1 ho1
  norm_num [binaryBound] at hC1
  have he2 : s(v 2,v 0) ∈ Cover :=
    hSsub (mem_image.mpr ⟨2,mem_univ _,rfl⟩)
  have he2' : s(v 0,v 2) ∈ Cover := by rw [Sym2.eq_swap]; exact he2
  have hsub2 : cone G 2 (v 2) o2 ⊆ Cover := by intro e he; exact mem_union.mpr (Or.inr he)
  have hC2 := cone_card_le G hdeg 2 (v 2) o2 ho2
  norm_num [binaryBound] at hC2
  have hsub : ball G 4 (v 0) (v 1) ⊆ Cover := by
    intro e he
    simp only [ball,hf0,hr0,hf1,hr1,hf2,hr2,cone_zero,mem_union,mem_insert,mem_singleton,or_assoc] at he
    rcases he with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17
    · exact h0.symm ▸ he0
    · exact h1.symm ▸ he1
    · exact h2.symm ▸ he2
    · exact h3.symm ▸ he0
    · exact h4.symm ▸ he1
    · exact h5.symm ▸ hsub1 (root_mem_cone G 3 _ _)
    · exact hsub0 (cone_mono G (by decide : 1 ≤ 3) _ _ h6)
    · exact hsub2 (cone_mono G (by decide : 2 ≤ 2) _ _ h7)
    · exact hsub1 (cone_mono G (by decide : 3 ≤ 3) _ _ h8)
    · exact h9.symm ▸ he0'
    · exact h10.symm ▸ he2'
    · exact h11.symm ▸ he1'
    · exact h12.symm ▸ he0'
    · exact h13.symm ▸ he2'
    · exact h14.symm ▸ hsub0 (root_mem_cone G 3 _ _)
    · exact hsub1 (cone_mono G (by decide : 1 ≤ 3) _ _ h15)
    · exact hsub2 (cone_mono G (by decide : 2 ≤ 2) _ _ h16)
    · exact hsub0 (cone_mono G (by decide : 3 ≤ 3) _ _ h17)
  have h := card_le_card hsub
  have hU0 := card_union_le (S) (cone G 3 (v 0) o0)
  have hU1 := card_union_le (S ∪ cone G 3 (v 0) o0) (cone G 3 (v 1) o1)
  have hU2 := card_union_le (S ∪ cone G 3 (v 0) o0 ∪ cone G 3 (v 1) o1) (cone G 2 (v 2) o2)
  dsimp [Cover] at h
  omega

set_option maxHeartbeats 2000000 in
theorem cycle_4_ball_bound (hc : CubicOnSupport G)
    (v : Fin 4 → V) (hv : Function.Injective v)
    (h0 : G.Adj (v 0) (v 1))
    (h1 : G.Adj (v 1) (v 2))
    (h2 : G.Adj (v 2) (v 3))
    (h3 : G.Adj (v 3) (v 0)) :
    (ball G 4 (v 0) (v 1)).card ≤ 48 := by
  classical
  have hdeg (x : V) : (G.neighborFinset x).card ≤ 3 := by
    by_cases h : (G.neighborFinset x).Nonempty
    · obtain ⟨y,hy⟩ := h
      have ha : G.Adj y x := (G.mem_neighborFinset x y).mp hy |>.symm
      rw [hc y x ha]
    · have hz : (G.neighborFinset x).card=0 := by
        by_contra hn
        exact h (card_pos.mp (Nat.pos_of_ne_zero hn))
      omega
  obtain ⟨o0,ho0,hp0,hq0,hn0⟩ := third_neighbor G hc h3 h0
    (fun he => (by decide : (3:Fin 4)≠1) (hv he))
  have hn0' : G.neighborFinset (v 0) = {v 1,v 3,o0} := by rw [hn0]; ext x; simp only [mem_insert,mem_singleton]; tauto
  have hf0 := cone_split G (v 3) (v 0) (v 1) o0 hn0
    (fun he => (by decide : (3:Fin 4)≠1) (hv he)) hp0.symm
  have hr0 := cone_split G (v 1) (v 0) (v 3) o0 hn0'
    (fun he => (by decide : (1:Fin 4)≠3) (hv he)) hq0.symm
  obtain ⟨o1,ho1,hp1,hq1,hn1⟩ := third_neighbor G hc h0 h1
    (fun he => (by decide : (0:Fin 4)≠2) (hv he))
  have hn1' : G.neighborFinset (v 1) = {v 2,v 0,o1} := by rw [hn1]; ext x; simp only [mem_insert,mem_singleton]; tauto
  have hf1 := cone_split G (v 0) (v 1) (v 2) o1 hn1
    (fun he => (by decide : (0:Fin 4)≠2) (hv he)) hp1.symm
  have hr1 := cone_split G (v 2) (v 1) (v 0) o1 hn1'
    (fun he => (by decide : (2:Fin 4)≠0) (hv he)) hq1.symm
  obtain ⟨o2,ho2,hp2,hq2,hn2⟩ := third_neighbor G hc h1 h2
    (fun he => (by decide : (1:Fin 4)≠3) (hv he))
  have hn2' : G.neighborFinset (v 2) = {v 3,v 1,o2} := by rw [hn2]; ext x; simp only [mem_insert,mem_singleton]; tauto
  have hf2 := cone_split G (v 1) (v 2) (v 3) o2 hn2
    (fun he => (by decide : (1:Fin 4)≠3) (hv he)) hp2.symm
  have hr2 := cone_split G (v 3) (v 2) (v 1) o2 hn2'
    (fun he => (by decide : (3:Fin 4)≠1) (hv he)) hq2.symm
  obtain ⟨o3,ho3,hp3,hq3,hn3⟩ := third_neighbor G hc h2 h3
    (fun he => (by decide : (2:Fin 4)≠0) (hv he))
  have hn3' : G.neighborFinset (v 3) = {v 0,v 2,o3} := by rw [hn3]; ext x; simp only [mem_insert,mem_singleton]; tauto
  have hf3 := cone_split G (v 2) (v 3) (v 0) o3 hn3
    (fun he => (by decide : (2:Fin 4)≠0) (hv he)) hp3.symm
  have hr3 := cone_split G (v 0) (v 3) (v 2) o3 hn3'
    (fun he => (by decide : (0:Fin 4)≠2) (hv he)) hq3.symm
  let S := (univ : Finset (Fin 4)).image (fun i => s(v i,v (i+1)))
  let Cover := S ∪ cone G 3 (v 0) o0 ∪ cone G 3 (v 1) o1 ∪ cone G 2 (v 2) o2 ∪ cone G 2 (v 3) o3
  have hSc : S.card ≤ 4 := card_image_le.trans (by simp)
  have hSsub : S ⊆ Cover := by intro e he; exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (he))))))))
  have he0 : s(v 0,v 1) ∈ Cover :=
    hSsub (mem_image.mpr ⟨0,mem_univ _,rfl⟩)
  have he0' : s(v 1,v 0) ∈ Cover := by rw [Sym2.eq_swap]; exact he0
  have hsub0 : cone G 3 (v 0) o0 ⊆ Cover := by intro e he; exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr he)))))))
  have hC0 := cone_card_le G hdeg 3 (v 0) o0 ho0
  norm_num [binaryBound] at hC0
  have he1 : s(v 1,v 2) ∈ Cover :=
    hSsub (mem_image.mpr ⟨1,mem_univ _,rfl⟩)
  have he1' : s(v 2,v 1) ∈ Cover := by rw [Sym2.eq_swap]; exact he1
  have hsub1 : cone G 3 (v 1) o1 ⊆ Cover := by intro e he; exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr he)))))
  have hC1 := cone_card_le G hdeg 3 (v 1) o1 ho1
  norm_num [binaryBound] at hC1
  have he2 : s(v 2,v 3) ∈ Cover :=
    hSsub (mem_image.mpr ⟨2,mem_univ _,rfl⟩)
  have he2' : s(v 3,v 2) ∈ Cover := by rw [Sym2.eq_swap]; exact he2
  have hsub2 : cone G 2 (v 2) o2 ⊆ Cover := by intro e he; exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr he)))
  have hC2 := cone_card_le G hdeg 2 (v 2) o2 ho2
  norm_num [binaryBound] at hC2
  have he3 : s(v 3,v 0) ∈ Cover :=
    hSsub (mem_image.mpr ⟨3,mem_univ _,rfl⟩)
  have he3' : s(v 0,v 3) ∈ Cover := by rw [Sym2.eq_swap]; exact he3
  have hsub3 : cone G 2 (v 3) o3 ⊆ Cover := by intro e he; exact mem_union.mpr (Or.inr he)
  have hC3 := cone_card_le G hdeg 2 (v 3) o3 ho3
  norm_num [binaryBound] at hC3
  have hsub : ball G 4 (v 0) (v 1) ⊆ Cover := by
    intro e he
    simp only [ball,hf0,hr0,hf1,hr1,hf2,hr2,hf3,hr3,cone_zero,mem_union,mem_insert,mem_singleton,or_assoc] at he
    rcases he with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17
    · exact h0.symm ▸ he0
    · exact h1.symm ▸ he1
    · exact h2.symm ▸ he2
    · exact h3.symm ▸ he3
    · exact h4.symm ▸ he0
    · exact h5.symm ▸ hsub0 (root_mem_cone G 3 _ _)
    · exact hsub3 (cone_mono G (by decide : 1 ≤ 2) _ _ h6)
    · exact hsub2 (cone_mono G (by decide : 2 ≤ 2) _ _ h7)
    · exact hsub1 (cone_mono G (by decide : 3 ≤ 3) _ _ h8)
    · exact h9.symm ▸ he0'
    · exact h10.symm ▸ he3'
    · exact h11.symm ▸ he2'
    · exact h12.symm ▸ he1'
    · exact h13.symm ▸ he0'
    · exact h14.symm ▸ hsub1 (root_mem_cone G 3 _ _)
    · exact hsub2 (cone_mono G (by decide : 1 ≤ 2) _ _ h15)
    · exact hsub3 (cone_mono G (by decide : 2 ≤ 2) _ _ h16)
    · exact hsub0 (cone_mono G (by decide : 3 ≤ 3) _ _ h17)
  have h := card_le_card hsub
  have hU0 := card_union_le (S) (cone G 3 (v 0) o0)
  have hU1 := card_union_le (S ∪ cone G 3 (v 0) o0) (cone G 3 (v 1) o1)
  have hU2 := card_union_le (S ∪ cone G 3 (v 0) o0 ∪ cone G 3 (v 1) o1) (cone G 2 (v 2) o2)
  have hU3 := card_union_le (S ∪ cone G 3 (v 0) o0 ∪ cone G 3 (v 1) o1 ∪ cone G 2 (v 2) o2) (cone G 2 (v 3) o3)
  dsimp [Cover] at h
  omega

set_option maxHeartbeats 2000000 in
theorem cycle_5_ball_bound (hc : CubicOnSupport G)
    (v : Fin 5 → V) (hv : Function.Injective v)
    (h0 : G.Adj (v 0) (v 1))
    (h1 : G.Adj (v 1) (v 2))
    (h2 : G.Adj (v 2) (v 3))
    (h3 : G.Adj (v 3) (v 4))
    (h4 : G.Adj (v 4) (v 0)) :
    (ball G 4 (v 0) (v 1)).card ≤ 52 := by
  classical
  have hdeg (x : V) : (G.neighborFinset x).card ≤ 3 := by
    by_cases h : (G.neighborFinset x).Nonempty
    · obtain ⟨y,hy⟩ := h
      have ha : G.Adj y x := (G.mem_neighborFinset x y).mp hy |>.symm
      rw [hc y x ha]
    · have hz : (G.neighborFinset x).card=0 := by
        by_contra hn
        exact h (card_pos.mp (Nat.pos_of_ne_zero hn))
      omega
  obtain ⟨o0,ho0,hp0,hq0,hn0⟩ := third_neighbor G hc h4 h0
    (fun he => (by decide : (4:Fin 5)≠1) (hv he))
  have hn0' : G.neighborFinset (v 0) = {v 1,v 4,o0} := by rw [hn0]; ext x; simp only [mem_insert,mem_singleton]; tauto
  have hf0 := cone_split G (v 4) (v 0) (v 1) o0 hn0
    (fun he => (by decide : (4:Fin 5)≠1) (hv he)) hp0.symm
  have hr0 := cone_split G (v 1) (v 0) (v 4) o0 hn0'
    (fun he => (by decide : (1:Fin 5)≠4) (hv he)) hq0.symm
  obtain ⟨o1,ho1,hp1,hq1,hn1⟩ := third_neighbor G hc h0 h1
    (fun he => (by decide : (0:Fin 5)≠2) (hv he))
  have hn1' : G.neighborFinset (v 1) = {v 2,v 0,o1} := by rw [hn1]; ext x; simp only [mem_insert,mem_singleton]; tauto
  have hf1 := cone_split G (v 0) (v 1) (v 2) o1 hn1
    (fun he => (by decide : (0:Fin 5)≠2) (hv he)) hp1.symm
  have hr1 := cone_split G (v 2) (v 1) (v 0) o1 hn1'
    (fun he => (by decide : (2:Fin 5)≠0) (hv he)) hq1.symm
  obtain ⟨o2,ho2,hp2,hq2,hn2⟩ := third_neighbor G hc h1 h2
    (fun he => (by decide : (1:Fin 5)≠3) (hv he))
  have hn2' : G.neighborFinset (v 2) = {v 3,v 1,o2} := by rw [hn2]; ext x; simp only [mem_insert,mem_singleton]; tauto
  have hf2 := cone_split G (v 1) (v 2) (v 3) o2 hn2
    (fun he => (by decide : (1:Fin 5)≠3) (hv he)) hp2.symm
  have hr2 := cone_split G (v 3) (v 2) (v 1) o2 hn2'
    (fun he => (by decide : (3:Fin 5)≠1) (hv he)) hq2.symm
  obtain ⟨o3,ho3,hp3,hq3,hn3⟩ := third_neighbor G hc h2 h3
    (fun he => (by decide : (2:Fin 5)≠4) (hv he))
  have hn3' : G.neighborFinset (v 3) = {v 4,v 2,o3} := by rw [hn3]; ext x; simp only [mem_insert,mem_singleton]; tauto
  have hf3 := cone_split G (v 2) (v 3) (v 4) o3 hn3
    (fun he => (by decide : (2:Fin 5)≠4) (hv he)) hp3.symm
  have hr3 := cone_split G (v 4) (v 3) (v 2) o3 hn3'
    (fun he => (by decide : (4:Fin 5)≠2) (hv he)) hq3.symm
  obtain ⟨o4,ho4,hp4,hq4,hn4⟩ := third_neighbor G hc h3 h4
    (fun he => (by decide : (3:Fin 5)≠0) (hv he))
  have hn4' : G.neighborFinset (v 4) = {v 0,v 3,o4} := by rw [hn4]; ext x; simp only [mem_insert,mem_singleton]; tauto
  have hf4 := cone_split G (v 3) (v 4) (v 0) o4 hn4
    (fun he => (by decide : (3:Fin 5)≠0) (hv he)) hp4.symm
  have hr4 := cone_split G (v 0) (v 4) (v 3) o4 hn4'
    (fun he => (by decide : (0:Fin 5)≠3) (hv he)) hq4.symm
  let S := (univ : Finset (Fin 5)).image (fun i => s(v i,v (i+1)))
  let Cover := S ∪ cone G 3 (v 0) o0 ∪ cone G 3 (v 1) o1 ∪ cone G 2 (v 2) o2 ∪ cone G 1 (v 3) o3 ∪ cone G 2 (v 4) o4
  have hSc : S.card ≤ 5 := card_image_le.trans (by simp)
  have hSsub : S ⊆ Cover := by intro e he; exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (he))))))))))
  have he0 : s(v 0,v 1) ∈ Cover :=
    hSsub (mem_image.mpr ⟨0,mem_univ _,rfl⟩)
  have he0' : s(v 1,v 0) ∈ Cover := by rw [Sym2.eq_swap]; exact he0
  have hsub0 : cone G 3 (v 0) o0 ⊆ Cover := by intro e he; exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr he)))))))))
  have hC0 := cone_card_le G hdeg 3 (v 0) o0 ho0
  norm_num [binaryBound] at hC0
  have he1 : s(v 1,v 2) ∈ Cover :=
    hSsub (mem_image.mpr ⟨1,mem_univ _,rfl⟩)
  have he1' : s(v 2,v 1) ∈ Cover := by rw [Sym2.eq_swap]; exact he1
  have hsub1 : cone G 3 (v 1) o1 ⊆ Cover := by intro e he; exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr he)))))))
  have hC1 := cone_card_le G hdeg 3 (v 1) o1 ho1
  norm_num [binaryBound] at hC1
  have he2 : s(v 2,v 3) ∈ Cover :=
    hSsub (mem_image.mpr ⟨2,mem_univ _,rfl⟩)
  have he2' : s(v 3,v 2) ∈ Cover := by rw [Sym2.eq_swap]; exact he2
  have hsub2 : cone G 2 (v 2) o2 ⊆ Cover := by intro e he; exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr he)))))
  have hC2 := cone_card_le G hdeg 2 (v 2) o2 ho2
  norm_num [binaryBound] at hC2
  have he3 : s(v 3,v 4) ∈ Cover :=
    hSsub (mem_image.mpr ⟨3,mem_univ _,rfl⟩)
  have he3' : s(v 4,v 3) ∈ Cover := by rw [Sym2.eq_swap]; exact he3
  have hsub3 : cone G 1 (v 3) o3 ⊆ Cover := by intro e he; exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr he)))
  have hC3 := cone_card_le G hdeg 1 (v 3) o3 ho3
  norm_num [binaryBound] at hC3
  have he4 : s(v 4,v 0) ∈ Cover :=
    hSsub (mem_image.mpr ⟨4,mem_univ _,rfl⟩)
  have he4' : s(v 0,v 4) ∈ Cover := by rw [Sym2.eq_swap]; exact he4
  have hsub4 : cone G 2 (v 4) o4 ⊆ Cover := by intro e he; exact mem_union.mpr (Or.inr he)
  have hC4 := cone_card_le G hdeg 2 (v 4) o4 ho4
  norm_num [binaryBound] at hC4
  have hsub : ball G 4 (v 0) (v 1) ⊆ Cover := by
    intro e he
    simp only [ball,hr0,hf1,hf2,hr2,hf3,hr3,hf4,hr4,cone_zero,mem_union,mem_insert,mem_singleton,or_assoc] at he
    rcases he with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17
    · exact h0.symm ▸ he0
    · exact h1.symm ▸ he1
    · exact h2.symm ▸ he2
    · exact h3.symm ▸ he3
    · exact h4.symm ▸ he4
    · exact h5.symm ▸ hsub4 (root_mem_cone G 2 _ _)
    · exact hsub3 (cone_mono G (by decide : 1 ≤ 1) _ _ h6)
    · exact hsub2 (cone_mono G (by decide : 2 ≤ 2) _ _ h7)
    · exact hsub1 (cone_mono G (by decide : 3 ≤ 3) _ _ h8)
    · exact h9.symm ▸ he0'
    · exact h10.symm ▸ he4'
    · exact h11.symm ▸ he3'
    · exact h12.symm ▸ he2'
    · exact h13.symm ▸ he1'
    · exact h14.symm ▸ hsub2 (root_mem_cone G 2 _ _)
    · exact hsub3 (cone_mono G (by decide : 1 ≤ 1) _ _ h15)
    · exact hsub4 (cone_mono G (by decide : 2 ≤ 2) _ _ h16)
    · exact hsub0 (cone_mono G (by decide : 3 ≤ 3) _ _ h17)
  have h := card_le_card hsub
  have hU0 := card_union_le (S) (cone G 3 (v 0) o0)
  have hU1 := card_union_le (S ∪ cone G 3 (v 0) o0) (cone G 3 (v 1) o1)
  have hU2 := card_union_le (S ∪ cone G 3 (v 0) o0 ∪ cone G 3 (v 1) o1) (cone G 2 (v 2) o2)
  have hU3 := card_union_le (S ∪ cone G 3 (v 0) o0 ∪ cone G 3 (v 1) o1 ∪ cone G 2 (v 2) o2) (cone G 1 (v 3) o3)
  have hU4 := card_union_le (S ∪ cone G 3 (v 0) o0 ∪ cone G 3 (v 1) o1 ∪ cone G 2 (v 2) o2 ∪ cone G 1 (v 3) o3) (cone G 2 (v 4) o4)
  dsimp [Cover] at h
  omega



theorem no_cycle3_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
     : False := by
  classical
  let v : Fin 3 → V := fun i => if i=0 then a else if i=1 then b else c
  have hab' := hab.ne
  have hab'' := hab'.symm
  have hac' := hca.ne.symm
  have hac'' := hac'.symm
  have hbc' := hbc.ne
  have hbc'' := hbc'.symm
  have hv : Function.Injective v := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [v]
  have hball := cycle_3_ball_bound G hc v hv
    (by simpa [v] using hab)
    (by simpa [v] using hbc)
    (by simpa [v] using hca)
  have hcard := card_le_card (edge_subset_ball_four G hfar (v 0) (v 1)
    (by simpa [v] using hab))
  omega

theorem no_cycle4_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a≠c) (hbd : b≠d) : False := by
  classical
  let v : Fin 4 → V := fun i => if i=0 then a else if i=1 then b else if i=2 then c else d
  have hab' := hab.ne
  have hab'' := hab'.symm
  have hac' := hac
  have hac'' := hac'.symm
  have had' := hda.ne.symm
  have had'' := had'.symm
  have hbc' := hbc.ne
  have hbc'' := hbc'.symm
  have hbd' := hbd
  have hbd'' := hbd'.symm
  have hcd' := hcd.ne
  have hcd'' := hcd'.symm
  have hv : Function.Injective v := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [v]
  have hball := cycle_4_ball_bound G hc v hv
    (by simpa [v] using hab)
    (by simpa [v] using hbc)
    (by simpa [v] using hcd)
    (by simpa [v] using hda)
  have hcard := card_le_card (edge_subset_ball_four G hfar (v 0) (v 1)
    (by simpa [v] using hab))
  omega

theorem no_cycle5_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a b c d e : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hea : G.Adj e a)
    (hac : a≠c) (had : a≠d) (hbd : b≠d) (hbe : b≠e) (hce : c≠e) : False := by
  classical
  let v : Fin 5 → V := fun i => if i=0 then a else if i=1 then b else if i=2 then c else if i=3 then d else e
  have hab' := hab.ne
  have hab'' := hab'.symm
  have hac' := hac
  have hac'' := hac'.symm
  have had' := had
  have had'' := had'.symm
  have hae' := hea.ne.symm
  have hae'' := hae'.symm
  have hbc' := hbc.ne
  have hbc'' := hbc'.symm
  have hbd' := hbd
  have hbd'' := hbd'.symm
  have hbe' := hbe
  have hbe'' := hbe'.symm
  have hcd' := hcd.ne
  have hcd'' := hcd'.symm
  have hce' := hce
  have hce'' := hce'.symm
  have hde' := hde.ne
  have hde'' := hde'.symm
  have hv : Function.Injective v := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [v]
  have hball := cycle_5_ball_bound G hc v hv
    (by simpa [v] using hab)
    (by simpa [v] using hbc)
    (by simpa [v] using hcd)
    (by simpa [v] using hde)
    (by simpa [v] using hea)
  have hcard := card_le_card (edge_subset_ball_four G hfar (v 0) (v 1)
    (by simpa [v] using hab))
  omega

/-- There is no return to the root in a first-neighbor word of length at most
four, in a hypothetical 54-edge diameter-four cubic graph. -/
theorem root_not_tip_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a b : V} (hab : G.Adj a b) :
    a∉tipSet G a b := by
  intro h
  obtain ⟨l,hl,he⟩ := mem_image.mp h
  cases l with
  | nil => exact hab.ne he.symm
  | cons c l =>
    obtain ⟨hca,hbc,hl⟩ := (cons_mem_words G).mp hl
    cases l with
    | nil => exact hca he
    | cons d l =>
      obtain ⟨hdb,hcd,hl⟩ := (cons_mem_words G).mp hl
      cases l with
      | nil =>
        change d=a at he
        subst d
        exact no_cycle3_of_54 G hc hfar hm hab hbc hcd
      | cons e l =>
        obtain ⟨hec,hde,hl⟩ := (cons_mem_words G).mp hl
        have hnil : l=[] := by simpa [words] using hl
        subst l
        change e=a at he
        subst e
        exact no_cycle4_of_54 G hc hfar hm hab hbc hcd hde hca.symm hdb.symm



/-- Equality in the 54-edge fiber ledger: every active vertex other than
the root is reached in at most four steps and no tip has all three labels. -/
theorem root_tip_cover_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a b c d : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (had : G.Adj a d) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d) :
    tipSet G a b ∪ tipSet G a c ∪ tipSet G a d = (active G).erase a ∧
    tipSet G a b ∩ tipSet G a c ∩ tipSet G a d = ∅ := by
  classical
  let A := tipSet G a b
  let B := tipSet G a c
  let C := tipSet G a d
  have hA := root_fiber_deficit G hc hfar hab hac had hbc hbd hcd
  have hB := root_fiber_deficit G hc hfar hac hab had hbc.symm hcd hbd
  have hC := root_fiber_deficit G hc hfar had hab hac hbd.symm hcd.symm hbc
  change G.edgeFinset.card+2*(15-A.card)+(A∩B).card+(A∩C).card≤61 at hA
  change G.edgeFinset.card+2*(15-B.card)+(B∩A).card+(B∩C).card≤61 at hB
  change G.edgeFinset.card+2*(15-C.card)+(C∩A).card+(C∩B).card≤61 at hC
  rw [inter_comm B A] at hB
  rw [inter_comm C A,inter_comm C B] at hC
  have hA15 : A.card≤15 := by
    unfold A tipSet
    exact card_image_le.trans (by rw [words_card_eq G hc 3 a b hab]; decide)
  have hB15 : B.card≤15 := by
    unfold B tipSet
    exact card_image_le.trans (by rw [words_card_eq G hc 3 a c hac]; decide)
  have hC15 : C.card≤15 := by
    unfold C tipSet
    exact card_image_le.trans (by rw [words_card_eq G hc 3 a d had]; decide)
  have h1 := card_union_add_card_inter A B
  have h2 := card_union_add_card_inter (A∪B) C
  have h3 := card_union_add_card_inter (A∩C) (B∩C)
  have he1 : (A∪B)∩C=(A∩C)∪(B∩C) := by
    ext x
    simp only [mem_inter,mem_union]
    tauto
  have he2 : (A∩C)∩(B∩C)=A∩B∩C := by
    ext x
    simp only [mem_inter]
    tauto
  rw [he1] at h2
  rw [he2] at h3
  have hAs : A⊆(active G).erase a := by
    intro x hx
    have hne : x≠a := by
      intro he
      subst x
      exact root_not_tip_of_54 G hc hfar hm hab hx
    exact mem_erase.mpr ⟨hne,tipSet_subset_active G hab hx⟩
  have hBs : B⊆(active G).erase a := by
    intro x hx
    have hne : x≠a := by
      intro he
      subst x
      exact root_not_tip_of_54 G hc hfar hm hac hx
    exact mem_erase.mpr ⟨hne,tipSet_subset_active G hac hx⟩
  have hCs : C⊆(active G).erase a := by
    intro x hx
    have hne : x≠a := by
      intro he
      subst x
      exact root_not_tip_of_54 G hc hfar hm had hx
    exact mem_erase.mpr ⟨hne,tipSet_subset_active G had hx⟩
  have hsub := union_subset (union_subset hAs hBs) hCs
  have hle := card_le_card hsub
  have ha : a ∈ active G := mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨b,by simpa using hab⟩⟩
  rw [card_erase_of_mem ha] at hle
  have hcount := active_degree_sum G hc
  have hfull : (A∪B∪C).card = ((active G).erase a).card := by
    rw [card_erase_of_mem ha]
    omega
  have hno : (A∩B∩C).card=0 := by omega
  exact ⟨eq_of_subset_of_card_le hsub hfull.ge,card_eq_zero.mp hno⟩

theorem word_walk {k : ℕ} {a b : V} {l : List V}
    (hab : G.Adj a b) (hl : l ∈ words G k a b) :
    ∃ p : G.Walk a (tipPair a b l).2, p.length≤k+1 := by
  induction k generalizing a b l with
  | zero =>
    have he : l=[] := by simpa [words] using hl
    subst l
    change ∃ p : G.Walk a b, p.length ≤ 0+1
    exact ⟨hab.toWalk,by change 1≤1; omega⟩
  | succ k ih =>
    cases l with
    | nil =>
      change ∃ p : G.Walk a b, p.length ≤ k+1+1
      exact ⟨hab.toWalk,by change 1≤k+1+1; omega⟩
    | cons c cs =>
      obtain ⟨_,hbc,hcs⟩ := (cons_mem_words G).mp hl
      obtain ⟨p,hp⟩ := ih hbc hcs
      change ∃ q : G.Walk a (tipPair b c cs).2, q.length≤k+1+1
      exact ⟨Walk.cons hab p,by change p.length+1≤k+1+1; omega⟩

/-- The hypothetical 54-edge cubic obstruction has active vertex diameter
at most four. This is forced, not an additional diameter hypothesis. -/
theorem active_edist_four_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a x : V} (ha : a∈active G) (hx : x∈active G) :
    G.edist a x≤4 := by
  by_cases hax : x=a
  · subst x; simp
  obtain ⟨u,hu⟩ := card_pos.mp (mem_filter.mp ha).2
  have hua : G.Adj u a := ((G.mem_neighborFinset a u).mp hu).symm
  obtain ⟨b,c,d,hbc,hbd,hcd,he⟩ := card_eq_three.mp (hc u a hua)
  have hab : G.Adj a b := by apply (G.mem_neighborFinset _ _).mp; rw [he]; simp
  have hac : G.Adj a c := by apply (G.mem_neighborFinset _ _).mp; rw [he]; simp
  have had : G.Adj a d := by apply (G.mem_neighborFinset _ _).mp; rw [he]; simp
  have hmem : x ∈ tipSet G a b ∪ tipSet G a c ∪ tipSet G a d := by
    rw [(root_tip_cover_of_54 G hc hfar hm hab hac had hbc hbd hcd).1]
    exact mem_erase.mpr ⟨hax,hx⟩
  have hbnd (y : V) (hay : G.Adj a y) (h : x∈tipSet G a y) : G.edist a x≤4 := by
    obtain ⟨l,hl,rfl⟩ := mem_image.mp h
    obtain ⟨p,hp⟩ := word_walk G hay hl
    exact p.edist_le.trans (by exact_mod_cast hp)
  simp only [mem_union] at hmem
  rcases hmem with (h|h)|h
  · exact hbnd b hab h
  · exact hbnd c hac h
  · exact hbnd d had h



/-- Every actual cycle in a hypothetical obstruction has length at least six. -/
theorem cycle_len_ge_six_of_53 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : 53≤G.edgeFinset.card) {a : V} (w : G.Walk a a) (hw : w.IsCycle) :
    6≤w.length := by
  by_contra! h
  have hmin := hw.three_le_length
  have he : w.length=3 ∨ w.length=4 ∨ w.length=5 := by omega
  rcases he with hlen | hlen | hlen
  · let v : Fin 3 → V := fun i => w.getVert i.val
    have hv : Function.Injective v := by
      intro i j he
      apply Fin.ext
      exact hw.getVert_injOn' (by change i.val≤w.length-1; omega)
        (by change j.val≤w.length-1; omega) he
    have ha0 : G.Adj (v 0) (v 1) := by
      change G.Adj (w.getVert 0) (w.getVert 1)
      exact w.adj_getVert_succ (by omega : 0<w.length)
    have ha1 : G.Adj (v 1) (v 2) := by
      change G.Adj (w.getVert 1) (w.getVert 2)
      exact w.adj_getVert_succ (by omega : 1<w.length)
    have ha2 : G.Adj (v 2) (v 0) := by
      change G.Adj (w.getVert 2) (w.getVert 0)
      have ha : w.getVert 3=a := w.getVert_of_length_le (by omega)
      simpa only [ha,Walk.getVert_zero] using w.adj_getVert_succ (by omega : 2<w.length)
    have hball := cycle_3_ball_bound G hc v hv ha0 ha1 ha2
    have hcard := card_le_card (edge_subset_ball_four G hfar (v 0) (v 1) ha0)
    omega
  · let v : Fin 4 → V := fun i => w.getVert i.val
    have hv : Function.Injective v := by
      intro i j he
      apply Fin.ext
      exact hw.getVert_injOn' (by change i.val≤w.length-1; omega)
        (by change j.val≤w.length-1; omega) he
    have ha0 : G.Adj (v 0) (v 1) := by
      change G.Adj (w.getVert 0) (w.getVert 1)
      exact w.adj_getVert_succ (by omega : 0<w.length)
    have ha1 : G.Adj (v 1) (v 2) := by
      change G.Adj (w.getVert 1) (w.getVert 2)
      exact w.adj_getVert_succ (by omega : 1<w.length)
    have ha2 : G.Adj (v 2) (v 3) := by
      change G.Adj (w.getVert 2) (w.getVert 3)
      exact w.adj_getVert_succ (by omega : 2<w.length)
    have ha3 : G.Adj (v 3) (v 0) := by
      change G.Adj (w.getVert 3) (w.getVert 0)
      have ha : w.getVert 4=a := w.getVert_of_length_le (by omega)
      simpa only [ha,Walk.getVert_zero] using w.adj_getVert_succ (by omega : 3<w.length)
    have hball := cycle_4_ball_bound G hc v hv ha0 ha1 ha2 ha3
    have hcard := card_le_card (edge_subset_ball_four G hfar (v 0) (v 1) ha0)
    omega
  · let v : Fin 5 → V := fun i => w.getVert i.val
    have hv : Function.Injective v := by
      intro i j he
      apply Fin.ext
      exact hw.getVert_injOn' (by change i.val≤w.length-1; omega)
        (by change j.val≤w.length-1; omega) he
    have ha0 : G.Adj (v 0) (v 1) := by
      change G.Adj (w.getVert 0) (w.getVert 1)
      exact w.adj_getVert_succ (by omega : 0<w.length)
    have ha1 : G.Adj (v 1) (v 2) := by
      change G.Adj (w.getVert 1) (w.getVert 2)
      exact w.adj_getVert_succ (by omega : 1<w.length)
    have ha2 : G.Adj (v 2) (v 3) := by
      change G.Adj (w.getVert 2) (w.getVert 3)
      exact w.adj_getVert_succ (by omega : 2<w.length)
    have ha3 : G.Adj (v 3) (v 4) := by
      change G.Adj (w.getVert 3) (w.getVert 4)
      exact w.adj_getVert_succ (by omega : 3<w.length)
    have ha4 : G.Adj (v 4) (v 0) := by
      change G.Adj (w.getVert 4) (w.getVert 0)
      have ha : w.getVert 5=a := w.getVert_of_length_le (by omega)
      simpa only [ha,Walk.getVert_zero] using w.adj_getVert_succ (by omega : 4<w.length)
    have hball := cycle_5_ball_bound G hc v hv ha0 ha1 ha2 ha3 ha4
    have hcard := card_le_card (edge_subset_ball_four G hfar (v 0) (v 1) ha0)
    omega

theorem cycle_len_ge_six_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a : V} (w : G.Walk a a) (hw : w.IsCycle) :
    6≤w.length := cycle_len_ge_six_of_53 G hc hfar (by omega) w hw

/-- In the short-cycle class, 52 edges already force a far pair. The
remaining 54-edge obstruction must be cubic and have girth at least six. -/
theorem far_edges_of_52_short_cycle
    (hdeg : ∀ v, (G.neighborFinset v).card≤3)
    (hm : 52≤G.edgeFinset.card) {a : V} (w : G.Walk a a)
    (hw : w.IsCycle) (hlen : w.length≤5) : HasFarEdges G 4 := by
  by_contra hfar
  have hc : CubicOnSupport G := by
    intro x y hxy
    have hh := hdeg y
    by_contra hne
    have hlo : (G.neighborFinset y).card≤2 := by omega
    have hbad := edge_card_four_low_le G hdeg hfar x y hxy hlo
    omega
  have hcount := active_degree_sum G hc
  have hm53 : 53≤G.edgeFinset.card := by omega
  have hcycle := cycle_len_ge_six_of_53 G hc hfar hm53 w hw
  omega

/-- Short path uniqueness, now stated for the actual graph instead of a
separate geometric premise. -/
theorem short_paths_unique_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a b : V} {p q : G.Walk a b}
    (hp : p.IsPath) (hq : q.IsPath) (hlen : p.length+q.length≤5) : p=q := by
  by_contra h
  obtain ⟨v,_,_,w,hw,hwlen⟩ := hp.exists_isCycle_length_le_add_of_ne hq h
  have hh := cycle_len_ge_six_of_54 G hc hfar hm w hw
  omega



/-- A walk tail encoded as a nonbacktracking word has exactly its recorded
length. This version keeps the first-neighbor endpoint rather than the root. -/
theorem word_tail_walk {k : ℕ} {a b : V} {l : List V}
    (hl : l ∈ words G k a b) :
    ∃ p : G.Walk b (tipPair a b l).2, p.length=l.length ∧ p.length≤k := by
  induction k generalizing a b l with
  | zero =>
    have he : l=[] := by simpa [words] using hl
    subst l
    change ∃ p : G.Walk b b, p.length=0 ∧ p.length≤0
    exact ⟨Walk.nil,rfl,by change 0≤0; omega⟩
  | succ k ih =>
    cases l with
    | nil =>
      change ∃ p : G.Walk b b, p.length=0 ∧ p.length≤k+1
      exact ⟨Walk.nil,rfl,by change 0≤k+1; omega⟩
    | cons c cs =>
      obtain ⟨_,hbc,hcs⟩ := (cons_mem_words G).mp hl
      obtain ⟨p,he,hp⟩ := ih (a:=b) (b:=c) (l:=cs) hcs
      change ∃ q : G.Walk b (tipPair b c cs).2, q.length=(c::cs).length ∧ q.length≤k+1
      exact ⟨Walk.cons hbc p,by change p.length+1=cs.length+1; omega,
        by change p.length+1≤k+1; omega⟩

/-- A simple path through a first neighbor supplies the corresponding word. -/
theorem path_word {a b x : V} (hab : G.Adj a b) (p : G.Walk b x)
    (hp : (Walk.cons hab p).IsPath) {k : ℕ} (hlen : p.length≤k) :
    p.support.tail∈words G k a b ∧ (tipPair a b p.support.tail).2=x := by
  induction p generalizing a k with
  | nil => exact ⟨nil_mem_words G k a _,rfl⟩
  | @cons b c x hbc q ih =>
    have hpa := (Walk.cons_isPath_iff hab (Walk.cons hbc q)).mp hp
    have hca : c≠a := by
      intro he
      subst c
      exact hpa.2 (by simp [Walk.support_cons])
    cases k with
    | zero => simp [Walk.length_cons] at hlen
    | succ k =>
      have hq : q.length≤k := by
        change q.length+1≤k+1 at hlen
        omega
      obtain ⟨hm,he⟩ := ih hbc hpa.1 hq
      change q.support∈words G (k+1) a b ∧ (tipPair a b q.support).2=x
      rw [← q.cons_tail_support]
      exact ⟨(cons_mem_words G).mpr ⟨hca,hbc,hm⟩,he⟩

/-- At distance four from the root, a tip label is exactly being within
three of the labeled first neighbor. This makes the metric semantics of
the ledger explicit and does not assume girth. -/
theorem layer_four_label_iff {a b x : V} (hab : G.Adj a b)
    (hx : G.edist a x=4) :
    x∈tipSet G a b ↔ G.edist b x≤3 := by
  constructor
  · intro h
    obtain ⟨l,hl,rfl⟩ := mem_image.mp h
    obtain ⟨p,_,hp⟩ := word_tail_walk G hl
    exact p.edist_le.trans (by exact_mod_cast hp)
  · intro h
    have htop : G.edist b x≠⊤ := by intro he; rw [he] at h; simp at h
    obtain ⟨p,hp⟩ := G.exists_walk_of_edist_ne_top htop
    have hplen : p.length≤3 := by rw [← hp] at h; exact_mod_cast h
    let q := Walk.cons hab p
    have hqge := q.edist_le
    rw [hx] at hqge
    have hqle : q.length≤4 := by change p.length+1≤4; omega
    have hq4 : q.length=4 := by
      have hh : 4≤q.length := by exact_mod_cast hqge
      omega
    have hdist := q.reachable.coe_dist_eq_edist
    rw [hx] at hdist
    have hdist4 : G.dist a x=4 := by exact_mod_cast hdist
    have hpath : q.IsPath := q.isPath_of_length_eq_dist (hq4.trans hdist4.symm)
    obtain ⟨hm,he⟩ := path_word G hab p hpath hplen
    exact mem_image.mpr ⟨p.support.tail,hm,he⟩

/-- Every edge at the fourth layer is covered by every first-neighbor
label, at one of its two endpoints. This is the actual edge-diameter
hypothesis in the new ledger, not a graph coloring abstraction. -/
theorem layer_four_edge_cover (hfar : ¬HasFarEdges G 4)
    {a b x y : V} (hab : G.Adj a b) (hxy : G.Adj x y)
    (hx : G.edist a x=4) (hy : G.edist a y=4) :
    x∈tipSet G a b ∨ y∈tipSet G a b := by
  by_contra! h
  have hbX : (4:ℕ∞) ≤ G.edist b x := by
    by_contra! hl
    have ht : G.edist b x≠⊤ := by intro he; rw [he] at hl; simp at hl
    obtain ⟨p,hp⟩ := G.exists_walk_of_edist_ne_top ht
    have hn : p.length<4 := by rw [← hp] at hl; exact_mod_cast hl
    have hle : p.length≤3 := by omega
    apply h.1
    exact (layer_four_label_iff G hab hx).2 (p.edist_le.trans (by exact_mod_cast hle))
  have hbY : (4:ℕ∞) ≤ G.edist b y := by
    by_contra! hl
    have ht : G.edist b y≠⊤ := by intro he; rw [he] at hl; simp at hl
    obtain ⟨p,hp⟩ := G.exists_walk_of_edist_ne_top ht
    have hn : p.length<4 := by rw [← hp] at hl; exact_mod_cast hl
    have hle : p.length≤3 := by omega
    apply h.2
    exact (layer_four_label_iff G hab hy).2 (p.edist_le.trans (by exact_mod_cast hle))
  apply hfar
  refine ⟨a,b,x,y,hab,hxy,?_⟩
  intro u hu v hv
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact hx.ge
  · exact hy.ge
  · exact hbX
  · exact hbY


end Erdos934Subcubic
