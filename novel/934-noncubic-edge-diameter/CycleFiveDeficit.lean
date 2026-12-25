/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleFiveTokens

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def GirthFive : Prop := ∀ {a : V} (w : G.Walk a a),w.IsCycle → 5≤w.length

theorem short_paths_unique_g5 (hg : GirthFive G) {a b : V} {p q : G.Walk a b}
    (hp : p.IsPath) (hq : q.IsPath) (hlen : p.length+q.length≤4) : p=q := by
  by_contra h
  obtain ⟨v,_,_,w,hw,hwlen⟩ := hp.exists_isCycle_length_le_add_of_ne hq h
  have hh := hg w hw
  omega

namespace Cycle5Frame
variable {G} (T : Cycle5Frame G)
abbrev Tag (V : Type*) := Sum (Fin 5) (Fin 5×List V)

/-- Removing witnessed duplicate tags cannot shrink actual edge coverage. -/
theorem removable_card_le_four (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (r : Fin 5) (D : Finset (Tag V))
    (hsub : D⊆T.rootTags r)
    (hkeep : ∀ d∈D,∃ t∈T.rootTags r,t∉D ∧ T.edge t=T.edge d) : D.card≤4 := by
  have hsource := (edge_subset_ball_four G hf _ _ (T.adj r)).trans (T.root_ball_cover hc r)
  have hcover : G.edgeFinset⊆(T.rootTags r \ D).image T.edge := by
    intro e he
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (hsource he)
    by_cases h : t∈D
    · obtain ⟨u,hu,hn,heq⟩ := hkeep t h
      exact mem_image.mpr ⟨u,mem_sdiff.mpr ⟨hu,hn⟩,heq⟩
    · exact mem_image.mpr ⟨t,mem_sdiff.mpr ⟨ht,h⟩,rfl⟩
  have hle := (card_le_card hcover).trans (card_image_le (s:=T.rootTags r \ D) (f:=T.edge))
  rw [hm,card_sdiff_of_subset hsub,T.rootTags_card hc r] at hle
  omega

def chargeCost {I : Type*} (P : Fin 5→I→Prop) [∀ r a,Decidable (P r a)] (a : I) : ℕ :=
  ((univ : Finset (Fin 5)).filter fun r=>P r a).card

theorem chargeCost_sum_eq {I : Type*} [DecidableEq I] (S : Finset I)
    (P : Fin 5→I→Prop) [∀ r a,Decidable (P r a)] :
    (∑ a∈S,chargeCost P a)=(∑ r : Fin 5,(S.filter (P r)).card) := by
  have hs : ∀ r : Fin 5,(S.filter (P r)).card=∑ a∈S,if P r a then (1:ℕ) else 0 := by
    intro r
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hc : ∀ a∈S,chargeCost P a=(∑ r : Fin 5,if P r a then (1:ℕ) else 0) := by
    intro a _
    unfold chargeCost
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [sum_congr rfl hc,sum_comm]
  exact (sum_congr rfl fun r _=>hs r).symm

/-- The exact total deficit over the five cycle roots is at most twenty. -/
theorem global_charge_cap (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) {I : Type*} [DecidableEq I] (S : Finset I)
    (P : Fin 5→I→Prop) [∀ r a,Decidable (P r a)]
    (tag : I→Tag V) (hinj : Set.InjOn tag (S:Set I))
    (hin : ∀ r : Fin 5,∀ a∈S,P r a→tag a∈T.rootTags r)
    (hkeep : ∀ r : Fin 5,∀ a∈S,P r a→∃ t∈T.rootTags r,
      (∀ b∈S,P r b→tag b≠t) ∧ T.edge t=T.edge (tag a)) :
    (∑ a∈S,chargeCost P a)≤20 := by
  have hA : ∀ r : Fin 5,(S.filter (P r)).card≤4 := by
    intro r
    let D := (S.filter (P r)).image tag
    have hsub : D⊆T.rootTags r := by
      intro d hd
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
      exact hin r a (mem_filter.mp ha).1 (mem_filter.mp ha).2
    have hret : ∀ d∈D,∃ t∈T.rootTags r,t∉D ∧ T.edge t=T.edge d := by
      intro d hd
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
      obtain ⟨t,ht,hnot,heq⟩ := hkeep r a (mem_filter.mp ha).1 (mem_filter.mp ha).2
      refine ⟨t,ht,?_,heq⟩
      intro hd
      obtain ⟨b,hb,he⟩ := mem_image.mp hd
      exact hnot b (mem_filter.mp hb).1 (mem_filter.mp hb).2 he
    have hcap := T.removable_card_le_four hc hf hm r D hsub hret
    have hInj : Set.InjOn tag ((S.filter (P r)):Set I) :=
      fun _ ha _ hb he=>hinj (mem_filter.mp ha).1 (mem_filter.mp hb).1 he
    change ((S.filter (P r)).image tag).card≤4 at hcap
    rwa [card_image_iff.mpr hInj] at hcap
  rw [chargeCost_sum_eq S P]
  calc
    _ ≤ ∑ _r : Fin 5,(4:ℕ) := sum_le_sum fun r _=>hA r
    _ =20 := by decide

theorem global_charge_cap_two (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48)
    {I J : Type*} [DecidableEq I] [DecidableEq J]
    (S : Finset I) (U : Finset J)
    (P : Fin 5→I→Prop) [∀ r a,Decidable (P r a)]
    (Q : Fin 5→J→Prop) [∀ r b,Decidable (Q r b)]
    (tag : I→Tag V) (tag' : J→Tag V)
    (hi : Set.InjOn tag (S:Set I)) (hi' : Set.InjOn tag' (U:Set J))
    (hdis : ∀ a∈S,∀ b∈U,tag a≠tag' b)
    (hin : ∀ r : Fin 5,∀ a∈S,P r a→tag a∈T.rootTags r)
    (hin' : ∀ r : Fin 5,∀ b∈U,Q r b→tag' b∈T.rootTags r)
    (hkeep : ∀ r : Fin 5,∀ a∈S,P r a→∃ t∈T.rootTags r,
      (∀ b∈S,P r b→tag b≠t) ∧ (∀ b∈U,Q r b→tag' b≠t) ∧ T.edge t=T.edge (tag a))
    (hkeep' : ∀ r : Fin 5,∀ b∈U,Q r b→∃ t∈T.rootTags r,
      (∀ a∈S,P r a→tag a≠t) ∧ (∀ a∈U,Q r a→tag' a≠t) ∧ T.edge t=T.edge (tag' b)) :
    (∑ a∈S,chargeCost P a)+(∑ a∈U,chargeCost Q a)≤20 := by
  have hh : ∀ r : Fin 5,(S.filter (P r)).card+(U.filter (Q r)).card≤4 := by
    intro r
    let A := (S.filter (P r)).image tag
    let B := (U.filter (Q r)).image tag'
    have hab : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,he⟩ := mem_image.mp hx'
      exact hdis a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 he.symm
    have hsub : A∪B⊆T.rootTags r := by
      intro x hx
      rcases mem_union.mp hx with hx|hx
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
        exact hin r a (mem_filter.mp ha).1 (mem_filter.mp ha).2
      · obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
        exact hin' r b (mem_filter.mp hb).1 (mem_filter.mp hb).2
    have keep : ∀ d∈A∪B,∃ t∈T.rootTags r,t∉A∪B ∧ T.edge t=T.edge d := by
      intro d hd
      have H : ∀ t : Tag V,(∀ a∈S,P r a→tag a≠t) →
          (∀ b∈U,Q r b→tag' b≠t) → t∉A∪B := by
        intro t ha hb ht
        rcases mem_union.mp ht with ht|ht
        · obtain ⟨a,ha',he⟩ := mem_image.mp ht
          exact ha a (mem_filter.mp ha').1 (mem_filter.mp ha').2 he
        · obtain ⟨b,hb',he⟩ := mem_image.mp ht
          exact hb b (mem_filter.mp hb').1 (mem_filter.mp hb').2 he
      rcases mem_union.mp hd with hd|hd
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
        obtain ⟨t,ht,hA,hB,he⟩ := hkeep r a (mem_filter.mp ha).1 (mem_filter.mp ha).2
        exact ⟨t,ht,H t hA hB,he⟩
      · obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
        obtain ⟨t,ht,hA,hB,he⟩ := hkeep' r b (mem_filter.mp hb).1 (mem_filter.mp hb).2
        exact ⟨t,ht,H t hA hB,he⟩
    have hc4 := T.removable_card_le_four hc hf hm r (A∪B) hsub keep
    have hia : Set.InjOn tag ((S.filter (P r)):Set I) :=
      fun _ ha _ hb he=>hi (mem_filter.mp ha).1 (mem_filter.mp hb).1 he
    have hib : Set.InjOn tag' ((U.filter (Q r)):Set J) :=
      fun _ ha _ hb he=>hi' (mem_filter.mp ha).1 (mem_filter.mp hb).1 he
    rw [card_union_of_disjoint hab] at hc4
    change ((S.filter (P r)).image tag).card+((U.filter (Q r)).image tag').card≤4 at hc4
    rwa [card_image_iff.mpr hia,card_image_iff.mpr hib] at hc4
  rw [chargeCost_sum_eq S P,chargeCost_sum_eq U Q,←sum_add_distrib]
  calc
    _ ≤ ∑ r : Fin 5,(4:ℕ) := sum_le_sum fun r _=>hh r
    _ =20 := by decide

theorem cyc_prev (i : Fin 5) : G.Adj (T.C i) (T.C (i-1)) := by
  have he := (by decide : ∀ i : Fin 5,i-1+1=i) i
  simpa only [he] using (T.adj (i-1)).symm

theorem cyc_next_two (i : Fin 5) : G.Adj (T.C (i+1)) (T.C (i+2)) := by
  have he := (by decide : ∀ i : Fin 5,i+1+1=i+2) i
  simpa only [he] using T.adj (i+1)

theorem cyc_prev_two (i : Fin 5) : G.Adj (T.C (i-1)) (T.C (i-2)) := by
  have he := (by decide : ∀ i : Fin 5,i-1-1=i-2) i
  simpa only [he] using T.cyc_prev (i-1)

theorem cycle_route {i j : Fin 5} (hne : i≠j) :
    ∃ p : G.Walk (T.C i) (T.C j),p.IsPath ∧ p.length≤2 ∧
      ∃ k : Fin 5,p.getVert 1=T.C k := by
  have hk := (by decide +kernel : ∀ i j : Fin 5,i≠j →
    j=i+1 ∨ j=i-1 ∨ j=i+2 ∨ j=i-2) i j hne
  rcases hk with h|h|h|h
  · subst j
    let p := Walk.cons (T.adj i) Walk.nil
    exact ⟨p,by simp [p,Walk.isPath_def,(T.adj i).ne],by simp [p],i+1,rfl⟩
  · subst j
    let p := Walk.cons (T.cyc_prev i) Walk.nil
    exact ⟨p,by simp [p,Walk.isPath_def,(T.cyc_prev i).ne],by simp [p],i-1,rfl⟩
  · subst j
    have ha := T.cyc_next_two i
    have hneC : T.C i≠T.C (i+2) := fun e=>hne (T.C.injective e)
    let p := Walk.cons (T.adj i) (Walk.cons ha Walk.nil)
    exact ⟨p,by simp [p,Walk.isPath_def,(T.adj i).ne,ha.ne,hneC],by simp [p],i+1,rfl⟩
  · subst j
    have ha := T.cyc_prev_two i
    have hneC : T.C i≠T.C (i-2) := fun e=>hne (T.C.injective e)
    let p := Walk.cons (T.cyc_prev i) (Walk.cons ha Walk.nil)
    exact ⟨p,by simp [p,Walk.isPath_def,(T.cyc_prev i).ne,ha.ne,hneC],by simp [p],i-1,rfl⟩

theorem spoke_not_cycle (hc : CubicOnSupport G) (hg : GirthFive G) (i j : Fin 5) :
    T.X i≠T.C j := by
  have hn : T.C (i-1)≠T.C (i+1) :=
    fun h=>(by decide : ∀ i : Fin 5,i-1≠i+1) i (T.C.injective h)
  have hc3 := hc _ _ (T.CX i).symm
  rw [T.nbr i] at hc3
  have hprev : T.X i≠T.C (i-1) := by intro h; simp [h,hn,hn.symm] at hc3
  have hnext : T.X i≠T.C (i+1) := by intro h; simp [h,hn,hn.symm] at hc3
  intro h
  have hj := (by decide +kernel : ∀ i j : Fin 5,j=i ∨ j=i-1 ∨ j=i+1 ∨ j=i+2 ∨ j=i-2) i j
  rcases hj with hj|hj|hj|hj|hj
  · subst j
    exact (T.CX i).ne h.symm
  · subst j
    exact hprev h
  · subst j
    exact hnext h
  · subst j
    have ha := T.cyc_next_two i
    have hchord : G.Adj (T.C i) (T.C (i+2)) := h ▸ T.CX i
    let p := Walk.cons (T.adj i) (Walk.cons ha Walk.nil)
    let q := Walk.cons hchord Walk.nil
    have hp : p.IsPath := by simp [p,Walk.isPath_def,(T.adj i).ne,ha.ne,hchord.ne]
    have hq : q.IsPath := by simp [q,Walk.isPath_def,hchord.ne]
    have hh := congrArg Walk.length (short_paths_unique_g5 G hg hp hq (by simp [p,q]))
    simp [p,q] at hh
  · subst j
    have ha := T.cyc_prev_two i
    have hchord : G.Adj (T.C i) (T.C (i-2)) := h ▸ T.CX i
    let p := Walk.cons (T.cyc_prev i) (Walk.cons ha Walk.nil)
    let q := Walk.cons hchord Walk.nil
    have hp : p.IsPath := by simp [p,Walk.isPath_def,(T.cyc_prev i).ne,ha.ne,hchord.ne]
    have hq : q.IsPath := by simp [q,Walk.isPath_def,hchord.ne]
    have hh := congrArg Walk.length (short_paths_unique_g5 G hg hp hq (by simp [p,q]))
    simp [p,q] at hh

theorem spokes_inj5 (hc : CubicOnSupport G) (hg : GirthFive G) : Function.Injective T.X := by
  intro i j he
  by_contra hne
  obtain ⟨p,hp,hlen,k,hk⟩ := T.cycle_route hne
  have hX : G.Adj (T.X i) (T.C j) := by rw [he]; exact (T.CX j).symm
  let q := Walk.cons (T.CX i) (Walk.cons hX Walk.nil)
  have hneC : T.C i≠T.C j := fun h=>hne (T.C.injective h)
  have hq : q.IsPath := by simp [q,Walk.isPath_def,(T.CX i).ne,hX.ne,hneC]
  have hlen' : p.length+q.length≤4 := by change p.length+2≤4; omega
  have h := congrArg (fun w : G.Walk (T.C i) (T.C j)=>w.getVert 1)
    (short_paths_unique_g5 G hg hp hq hlen')
  have hq1 : q.getVert 1=T.X i := rfl
  exact T.spoke_not_cycle hc hg i k (hq1.symm.trans (h.symm.trans hk))

theorem valid_one {i : Fin 5} {x : V} (h1 : G.Adj (T.X i) x) (hn : x≠T.C i) :
    T.valid 1 (i,[x]) :=
  (cons_mem_words G).mpr ⟨hn,h1,nil_mem_words G 0 _ _⟩
theorem valid_two {i : Fin 5} {x y : V} (h1 : G.Adj (T.X i) x) (hn : x≠T.C i)
    (h2 : G.Adj x y) (hn2 : y≠T.X i) : T.valid 2 (i,[x,y]) :=
  (cons_mem_words G).mpr ⟨hn,h1,(cons_mem_words G).mpr ⟨hn2,h2,nil_mem_words G 0 _ _⟩⟩
theorem valid_three {i : Fin 5} {x y z : V}
    (h1 : G.Adj (T.X i) x) (hn : x≠T.C i)
    (h2 : G.Adj x y) (hn2 : y≠T.X i)
    (h3 : G.Adj y z) (hn3 : z≠x) : T.valid 3 (i,[x,y,z]) :=
  (cons_mem_words G).mpr ⟨hn,h1,(cons_mem_words G).mpr ⟨hn2,h2,
    (cons_mem_words G).mpr ⟨hn3,h3,nil_mem_words G 0 _ _⟩⟩⟩

def spokeChargeTag (i j : Fin 5) (k : Fin 7) : Tag V :=
  match k.val with
  | 0 => .inr (i,[T.X j])
  | 1 => .inr (i,[T.X j,T.C j])
  | 2 => .inr (i,[T.X j,T.C j,T.C (j-1)])
  | 3 => .inr (i,[T.X j,T.C j,T.C (j+1)])
  | 4 => .inr (j,[T.X i,T.C i])
  | 5 => .inr (j,[T.X i,T.C i,T.C (i-1)])
  | _ => .inr (j,[T.X i,T.C i,T.C (i+1)])
def spokeChargeBranch (i j : Fin 5) (k : Fin 7) : Fin 5 := if k.val<4 then i else j
def spokeChargeDepth (k : Fin 7) : ℕ := if k.val=0 then 1 else if k.val=1 ∨ k.val=4 then 2 else 3
theorem spokeCharge_cost : ∀ i j : Fin 5,
    (∑ k : Fin 7,chargeCost (fun r k=>spokeChargeDepth k≤cap r (spokeChargeBranch i j k)) k)=21 := by
  decide +kernel

/-- One edge between two spokes spends twenty-one distinct return
tags on the original five root representations, exceeding twenty. -/
theorem no_spoke_edges_48 (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) (i j : Fin 5) :
    ¬G.Adj (T.X i) (T.X j) := by
  intro h
  have hne : i≠j := fun he=>h.ne (congrArg T.X he)
  have hiC := T.spoke_not_cycle hc hg i
  have hjC := T.spoke_not_cycle hc hg j
  have hiD : T.C (i-1)≠T.C (i+1) := fun he=>(by decide : ∀ i : Fin 5,i-1≠i+1) i (T.C.injective he)
  have hjD : T.C (j-1)≠T.C (j+1) := fun he=>(by decide : ∀ i : Fin 5,i-1≠i+1) j (T.C.injective he)
  let P := fun r k=>spokeChargeDepth k≤cap r (spokeChargeBranch i j k)
  letI : ∀ r k,Decidable (P r k) := fun r k=>inferInstanceAs (Decidable (spokeChargeDepth k≤cap r (spokeChargeBranch i j k)))
  have hinj : Set.InjOn (T.spokeChargeTag i j) ((univ : Finset (Fin 7)):Set (Fin 7)) := by
    intro a _ b _ he
    fin_cases a <;> fin_cases b <;> simp [spokeChargeTag,hne,hne.symm,hiD,hiD.symm,hjD,hjD.symm] at he ⊢
  have h1 := T.valid_one h (hjC i)
  have h1' := T.valid_one h.symm (hiC j)
  have h2 := T.valid_two h (hjC i) (T.CX j).symm (hiC j).symm
  have h2' := T.valid_two h.symm (hiC j) (T.CX i).symm (hjC i).symm
  have h3 := T.valid_three h (hjC i) (T.CX j).symm (hiC j).symm (T.cyc_prev j) (hjC (j-1)).symm
  have h4 := T.valid_three h (hjC i) (T.CX j).symm (hiC j).symm (T.adj j) (hjC (j+1)).symm
  have h5 := T.valid_three h.symm (hiC j) (T.CX i).symm (hjC i).symm (T.cyc_prev i) (hiC (i-1)).symm
  have h6 := T.valid_three h.symm (hiC j) (T.CX i).symm (hjC i).symm (T.adj i) (hiC (i+1)).symm
  have hin : ∀ r : Fin 5,∀ k∈(univ : Finset (Fin 7)),P r k→T.spokeChargeTag i j k∈T.rootTags r := by
    intro r k _ hk
    fin_cases k
    · exact T.tagIn (words_to_length G h1 (by simpa [P,spokeChargeDepth,spokeChargeBranch] using hk))
    · exact T.tagIn (words_to_length G h2 (by simpa [P,spokeChargeDepth,spokeChargeBranch] using hk))
    · exact T.tagIn (words_to_length G h3 (by simpa [P,spokeChargeDepth,spokeChargeBranch] using hk))
    · exact T.tagIn (words_to_length G h4 (by simpa [P,spokeChargeDepth,spokeChargeBranch] using hk))
    · exact T.tagIn (words_to_length G h2' (by simpa [P,spokeChargeDepth,spokeChargeBranch] using hk))
    · exact T.tagIn (words_to_length G h5 (by simpa [P,spokeChargeDepth,spokeChargeBranch] using hk))
    · exact T.tagIn (words_to_length G h6 (by simpa [P,spokeChargeDepth,spokeChargeBranch] using hk))
  have keep0 : ∀ r : Fin 5,Sum.inr (j,[T.X i])∈T.rootTags r := by
    intro r
    exact T.tagIn (words_to_length G h1' (by
      change 1≤cap r j
      exact (by decide : ∀ r j : Fin 5,1≤cap r j) r j))
  have hkeep : ∀ r : Fin 5,∀ k∈(univ : Finset (Fin 7)),P r k→∃ t∈T.rootTags r,
      (∀ b∈(univ : Finset (Fin 7)),P r b→T.spokeChargeTag i j b≠t) ∧
      T.edge t=T.edge (T.spokeChargeTag i j k) := by
    intro r k _ _
    fin_cases k
    · refine ⟨.inr (j,[T.X i]),keep0 r,?_,?_⟩
      · intro b _ _; fin_cases b <;> simp [spokeChargeTag,hne,hne.symm]
      · exact Sym2.eq_swap
    · refine ⟨.inr (j,[]),T.tagIn (nil_mem_words G _ _ _),?_,?_⟩
      · intro b _ _; fin_cases b <;> simp [spokeChargeTag]
      · exact Sym2.eq_swap
    · refine ⟨.inl (j-1),T.cycleTagIn r _,?_,?_⟩
      · intro b _ _; fin_cases b <;> simp [spokeChargeTag]
      · have he := (by decide : ∀ j : Fin 5,j-1+1=j) j
        change s(T.C (j-1),T.C (j-1+1))=s(T.C j,T.C (j-1))
        rw [he,Sym2.eq_swap]
    · refine ⟨.inl j,T.cycleTagIn r _,?_,rfl⟩
      intro b _ _; fin_cases b <;> simp [spokeChargeTag]
    · refine ⟨.inr (i,[]),T.tagIn (nil_mem_words G _ _ _),?_,?_⟩
      · intro b _ _; fin_cases b <;> simp [spokeChargeTag]
      · exact Sym2.eq_swap
    · refine ⟨.inl (i-1),T.cycleTagIn r _,?_,?_⟩
      · intro b _ _; fin_cases b <;> simp [spokeChargeTag]
      · have he := (by decide : ∀ i : Fin 5,i-1+1=i) i
        change s(T.C (i-1),T.C (i-1+1))=s(T.C i,T.C (i-1))
        rw [he,Sym2.eq_swap]
    · refine ⟨.inl i,T.cycleTagIn r _,?_,rfl⟩
      intro b _ _; fin_cases b <;> simp [spokeChargeTag]
  have hb := T.global_charge_cap hc hf hm (univ : Finset (Fin 7)) P
    (T.spokeChargeTag i j) hinj hin hkeep
  change (∑ k : Fin 7,chargeCost (fun r k=>spokeChargeDepth k≤cap r (spokeChargeBranch i j k)) k)≤20 at hb
  rw [spokeCharge_cost] at hb
  omega

end Cycle5Frame

#print axioms Cycle5Frame.global_charge_cap
#print axioms Cycle5Frame.global_charge_cap_two
#print axioms Cycle5Frame.spoke_not_cycle
#print axioms Cycle5Frame.spokes_inj5
#print axioms Cycle5Frame.no_spoke_edges_48
end Erdos934Subcubic
