/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tokens

namespace Erdos934Subcubic

open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def CubicOnSupport : Prop :=
  ∀ a b, G.Adj a b → (G.neighborFinset b).card = 3

theorem root_deficit_one (hc : CubicOnSupport G) (hfar : ¬ HasFarEdges G 4)
    (hm : G.edgeFinset.card = 60) {a b : V} (hab : G.Adj a b) :
    (tokens G a b).card ≤ ((tokens G a b).image (tokenEdge a b)).card+1 := by
  rw [tokens_card_eq G hc hab, tokens_image_ball]
  have h := card_le_card (edge_subset_ball_four G hfar a b hab)
  omega

/-- Within a first-edge class all 15 possible walk words have distinct tips
if a cubic 60-edge graph had line diameter at most four. -/
theorem first_class_injective (hc : CubicOnSupport G) (hfar : ¬ HasFarEdges G 4)
    (hm : G.edgeFinset.card = 60) {a b : V} (hab : G.Adj a b) :
    Set.InjOn (fun l => (tipPair a b l).2) (words G 3 a b : Set (List V)) := by
  intro l hl m hm'
  intro htip
  change (tipPair a b l).2 = (tipPair a b m).2 at htip
  by_contra hne
  have hl4 := words_mono G 3 a b hl
  have hm4 := words_mono G 3 a b hm'
  have ha := tip_adj G hab hl
  have hb := tip_adj G hab hm'
  have hdef := root_deficit_one G hc hfar hm hab
  let f := tokenEdge a b
  let S := tokens G a b
  have huniq := @unique_collision_pair _ _ _ _ S f hdef
  by_cases hprev : (tipPair a b l).1 = (tipPair a b m).1
  · have hterminal : terminal a b l = terminal a b m := by
      simp only [terminal]
      change s((tipPair a b l).1,(tipPair a b l).2)=s((tipPair a b m).1,(tipPair a b m).2)
      rw [hprev,htip]
    have hdeg := hc _ _ ha
    have hnonempty : ((G.neighborFinset (tipPair a b l).2).erase (tipPair a b l).1).Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem (by simpa using ha.symm),hdeg]
      decide
    obtain ⟨c,hc'⟩ := hnonempty
    obtain ⟨hne',hadj'⟩ := mem_erase.mp hc'
    have hadj : G.Adj (tipPair a b l).2 c := by simpa using hadj'
    have hml : G.Adj (tipPair a b m).2 c := htip ▸ hadj
    have hmn : c ≠ (tipPair a b m).1 := hprev ▸ hne'
    have hla := append_mem_words G hl hadj hne'
    have hma := append_mem_words G hm' hml hmn
    have hneapp : l++[c] ≠ m++[c] := by
      intro h
      exact hne (List.append_cancel_right h)
    have htapp : terminal a b (l++[c]) = terminal a b (m++[c]) := by
      rw [terminal_append,terminal_append,htip]
    have hpair := huniq (token_left G hl4) (token_left G hm4)
      (token_left G hla) (token_left G hma)
      (fun h => hne (Sum.inl.inj h)) (fun h => hneapp (Sum.inl.inj h)) hterminal htapp
    rcases hpair with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have hh := congrArg List.length (Sum.inl.inj h1)
      simp at hh
    · have hh1 := congrArg List.length (Sum.inl.inj h1)
      have hh2 := congrArg List.length (Sum.inl.inj h2)
      simp at hh1 hh2
      omega
  · have hterminal : terminal a b l ≠ terminal a b m := by
      intro h
      unfold terminal at h
      rcases Sym2.eq_iff.mp h with ⟨h,_⟩ | ⟨h,_⟩
      · exact hprev h
      · exact ha.ne (h.trans htip.symm)
    have hla := append_mem_words G hl (c:=(tipPair a b m).1)
      (by rw [htip]; exact hb.symm) (Ne.symm hprev)
    have hma := append_mem_words G hm' (c:=(tipPair a b l).1)
      (by rw [← htip]; exact ha.symm) hprev
    have he1 : terminal a b (l++[(tipPair a b m).1]) = terminal a b m := by
      rw [terminal_append,htip]
      exact Sym2.eq_swap
    have he2 : terminal a b (m++[(tipPair a b l).1]) = terminal a b l := by
      rw [terminal_append,← htip]
      exact Sym2.eq_swap
    have hne1 : l++[(tipPair a b m).1] ≠ m := by
      intro he
      have hh := congrArg (fun z => (tipPair a b z).2) he
      rw [tipPair_append] at hh
      exact hb.ne hh
    have hne2 : m++[(tipPair a b l).1] ≠ l := by
      intro he
      have hh := congrArg (fun z => (tipPair a b z).2) he
      rw [tipPair_append] at hh
      exact ha.ne hh
    have hpair := huniq (token_left G hla) (token_left G hm4)
      (token_left G hma) (token_left G hl4)
      (fun h => hne1 (Sum.inl.inj h)) (fun h => hne2 (Sum.inl.inj h))
      he1 he2
    rcases hpair with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact hne (Sum.inl.inj h2)
    · exact hterminal ((congrArg f h2).trans he1)

/-- For two distinct first neighbors and two words with the same tip, the
opposite-side word is unchanged; only the own-side word may need one final
backward-across-the-other-edge step. This preserves the collision's label. -/
theorem overlap_collision {a b c : V} (_hbc : b ≠ c)
    (_hab : G.Adj a b) (hac : G.Adj a c)
    {l m : List V} (hl : l ∈ words G 3 a b) (hm : m ∈ words G 3 a c)
    (htip : (tipPair a b l).2 = (tipPair a c m).2) :
    ∃ p ∈ words G 4 a b, terminal a b p = terminal a c m := by
  by_cases hp : (tipPair a b l).1 = (tipPair a c m).1
  · exact ⟨l,words_mono G 3 a b hl,by change s((tipPair a b l).1,(tipPair a b l).2)=s((tipPair a c m).1,(tipPair a c m).2); rw [hp,htip]⟩
  · have ha := tip_adj G hac hm
    refine ⟨l++[(tipPair a c m).1],append_mem_words G hl ?_ (Ne.symm hp),?_⟩
    · rw [htip]; exact ha.symm
    · rw [terminal_append,htip]; exact Sym2.eq_swap

def tipSet (a b : V) : Finset V :=
  (words G 3 a b).image fun l => (tipPair a b l).2

theorem tipSet_card (hc : CubicOnSupport G) (hfar : ¬ HasFarEdges G 4)
    (hm : G.edgeFinset.card = 60) {a b : V} (hab : G.Adj a b) :
    (tipSet G a b).card = 15 := by
  unfold tipSet
  rw [card_image_iff.mpr (first_class_injective G hc hfar hm hab),words_card_eq G hc 3 a b hab]
  decide

theorem tipSet_inter_card (hc : CubicOnSupport G) (hfar : ¬ HasFarEdges G 4)
    (hm : G.edgeFinset.card = 60) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : b ≠ c) :
    (tipSet G a b ∩ tipSet G a c).card ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  obtain ⟨xl,xlh,xle⟩ := mem_image.mp (mem_inter.mp hx).1
  obtain ⟨xm,xmh,xme⟩ := mem_image.mp (mem_inter.mp hx).2
  obtain ⟨yl,ylh,yle⟩ := mem_image.mp (mem_inter.mp hy).1
  obtain ⟨ym,ymh,yme⟩ := mem_image.mp (mem_inter.mp hy).2
  obtain ⟨p,hp,he⟩ := overlap_collision G hbc hab hac xlh xmh (xle.trans xme.symm)
  obtain ⟨q,hq,he'⟩ := overlap_collision G hbc hab hac ylh ymh (yle.trans yme.symm)
  have hxword : c::xm ∈ words G 4 b a := (cons_mem_words G).mpr ⟨Ne.symm hbc,hac,xmh⟩
  have hyword : c::ym ∈ words G 4 b a := (cons_mem_words G).mpr ⟨Ne.symm hbc,hac,ymh⟩
  have hpair := unique_collision_pair (tokens G a b) (tokenEdge a b)
    (root_deficit_one G hc hfar hm hab)
    (token_left G hp) (token_right G hxword (List.cons_ne_nil _ _))
    (token_left G hq) (token_right G hyword (List.cons_ne_nil _ _))
    (by simp) (by simp) he he'
  rcases hpair with ⟨_,h⟩ | ⟨h,_⟩
  · have h' := (List.cons.inj (Sum.inr.inj h)).2
    rw [h'] at yme
    exact xme.symm.trans yme
  · cases h

/-- The set union arithmetic used by the cubic obstruction. -/
omit [Fintype V] in
theorem three_sets_lower {A B C : Finset V} (ha : A.card=15) (hb : B.card=15)
    (hc : C.card=15) (hab : (A∩B).card≤1) (hac : (A∩C).card≤1)
    (hbc : (B∩C).card≤1) : 42 ≤ (A∪B∪C).card := by
  have h1 := card_union_add_card_inter A B
  have h2 := card_union_add_card_inter (A∪B) C
  have hsub : (A∪B)∩C ⊆ (A∩C)∪(B∩C) := by
    intro x hx
    simp only [mem_inter,mem_union] at hx ⊢
    tauto
  have h3 := (card_le_card hsub).trans (card_union_le (A∩C) (B∩C))
  omega

def active : Finset V := univ.filter fun v => 0 < (G.neighborFinset v).card

theorem tipSet_subset_active {a b : V} (hab : G.Adj a b) :
    tipSet G a b ⊆ active G := by
  intro x hx
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
  have hadj := tip_adj G hab hl
  exact mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨_,by simpa using hadj.symm⟩⟩

theorem active_degree_sum (hc : CubicOnSupport G) :
    3*(active G).card = 2*G.edgeFinset.card := by
  have h := G.sum_degrees_eq_twice_card_edges
  have he : ∀ v, G.degree v = if v ∈ active G then 3 else 0 := by
    intro v
    by_cases hv : v∈active G
    · simp only [ite_eq_left hv]
      have hp := (mem_filter.mp hv).2
      obtain ⟨u,hu⟩ := card_pos.mp hp
      have hvu : G.Adj v u := by simpa using hu
      exact hc u v hvu.symm
    · simp only [ite_eq_right hv]
      have h0 : (G.neighborFinset v).card=0 := by
        by_contra h'
        exact hv (mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero h'⟩)
      exact h0
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul] at h
  have hset : (univ : Finset V).filter (fun v => v∈active G) = active G := by ext v; simp
  rw [hset] at h
  simpa [mul_comm] using h

/-- No cubic-on-support graph of 60 edges can have line diameter four.
Three sets of 15 walk tips would have pairwise overlap at most one, hence
at least 42 active vertices, but handshaking gives exactly 40. -/
theorem cubic_sixty_impossible (hc : CubicOnSupport G) (hfar : ¬ HasFarEdges G 4)
    (hm : G.edgeFinset.card = 60) {a b : V} (hab : G.Adj a b) : False := by
  have hdeg := hc b a hab.symm
  obtain ⟨x,y,z,hxy,hxz,hyz,he⟩ := card_eq_three.mp hdeg
  have hax : G.Adj a x := by
    apply (G.mem_neighborFinset _ _).mp
    rw [he]; simp
  have hay : G.Adj a y := by
    apply (G.mem_neighborFinset _ _).mp
    rw [he]; simp
  have haz : G.Adj a z := by
    apply (G.mem_neighborFinset _ _).mp
    rw [he]; simp
  have hlow := three_sets_lower (tipSet_card G hc hfar hm hax)
    (tipSet_card G hc hfar hm hay) (tipSet_card G hc hfar hm haz)
    (tipSet_inter_card G hc hfar hm hax hay hxy)
    (tipSet_inter_card G hc hfar hm hax haz hxz)
    (tipSet_inter_card G hc hfar hm hay haz hyz)
  have hsub : tipSet G a x ∪ tipSet G a y ∪ tipSet G a z ⊆ active G :=
    union_subset (union_subset (tipSet_subset_active G hax) (tipSet_subset_active G hay))
      (tipSet_subset_active G haz)
  have hcard := card_le_card hsub
  have hcount := active_degree_sum G hc
  omega

/-- Improved unrestricted subcubic edge-diameter-four bound, 57 edges. -/
theorem edge_card_four_le_57 (hdeg : ∀ v, (G.neighborFinset v).card ≤ 3)
    (hfar : ¬ HasFarEdges G 4) (a b : V) (hab : G.Adj a b) :
    G.edgeFinset.card ≤ 57 := by
  by_contra! hm
  have hc : CubicOnSupport G := by
    intro x y hxy
    have h := hdeg y
    by_contra hne
    have hlow : (G.neighborFinset y).card ≤ 2 := by omega
    have hbad := edge_card_four_low_le G hdeg hfar x y hxy hlow
    omega
  have hmax := edge_card_four_le G hdeg hfar a b hab
  have hcount := active_degree_sum G hc
  have he : G.edgeFinset.card = 60 := by omega
  exact cubic_sixty_impossible G hc hfar he hab

end Erdos934Subcubic
