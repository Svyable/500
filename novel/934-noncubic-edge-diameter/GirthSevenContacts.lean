/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GirthSevenShell
import GirthSevenWords

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def sideVertex (u v : V) (b : Bool) : V := if b then u else v
noncomputable def SideSet (u v x : V) : Finset Bool := by
  classical
  exact univ.filter fun b=>G.dist (sideVertex u v b) x=3

theorem side_count_eq_parent (hf : ¬HasFarEdges G 4) (hg : GirthSeven G)
    {u v x : V} (huv : G.Adj u v) (hx : x∈edgeLayer G u v 3) :
    (SideSet G u v x).card=(edgeInto G u v x 2).card := by
  classical
  let P := edgeInto G u v x 2
  let r : V→Bool := fun p=>decide (G.dist u p=2)
  have hxD := ((edgeLayer_mem G).mp hx).2
  have hp_side : ∀ p∈P,G.dist (sideVertex u v (r p)) p=2 := by
    intro p hp
    have h := ((edgeLayer_mem G).mp ((edgeInto_mem G).mp hp).2).2
    unfold edgeDepth at h
    by_cases hu : G.dist u p=2
    · simp [r,sideVertex,hu]
    · simp [r,sideVertex,hu]
      omega
  have hPim : P.image r=SideSet G u v x := by
    ext b
    simp only [SideSet,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨p,hp,rfl⟩
      have he := hp_side p hp
      have hp' := (edgeInto_mem G).mp hp
      have hh := hp'.1.diff_dist_adj (u:=sideVertex u v (r p))
      unfold edgeDepth at hxD
      cases hr : r p <;> simp [sideVertex,hr] at he hh ⊢ <;> omega
    · intro hb
      obtain ⟨p,hxp,hp⟩ := predecessor G (by omega : 0<G.dist (sideVertex u v b) x)
      have h : edgeDepth G u v p=2 := by
        have hh := edgeDepth_diff G (u:=u) (v:=v) hxp
        unfold edgeDepth at *
        cases b <;> simp [sideVertex] at hb hp <;> omega
      have hp' : p∈P := (edgeInto_mem G).mpr ⟨hxp,(edgeLayer_mem G).mpr ⟨adj_active G hxp,h⟩⟩
      refine ⟨p,hp',?_⟩
      cases b
      · have hv : G.dist v p=2 := by simp [sideVertex] at hb hp; omega
        have hu : G.dist u p≠2 := fun he=>edge_two_not_both G hf hg huv ((edgeInto_mem G).mp hp').2 he hv
        simp [r,hu]
      · have hu : G.dist u p=2 := by simp [sideVertex] at hb hp; omega
        simp [r,hu]
  have hinj : Set.InjOn r (P:Set V) := by
    intro p hp q hq he
    have hps := hp_side p hp
    have hqs := hp_side q hq
    rw [←he] at hqs
    obtain ⟨hxp,hp2⟩ := (edgeInto_mem G).mp hp
    obtain ⟨hxq,hq2⟩ := (edgeInto_mem G).mp hq
    cases hr : r p
    · simp [sideVertex,hr] at hps hqs
      have hs : ∀ k,edgeLayer G v u k=edgeLayer G u v k := fun k=>edgeLayer_swap G v u k
      exact edge_three_side_parent_unique G hf hg huv.symm (by rwa [hs]) (by rwa [hs]) (by rwa [hs])
        hxp hxq hps hqs
    · simp [sideVertex,hr] at hps hqs
      exact edge_three_side_parent_unique G hf hg huv hx hp2 hq2 hxp hxq hps hqs
  rw [←hPim,card_image_iff.mpr hinj]

def orderedRoots : Finset (V×V) :=
  univ.biUnion fun u=>(G.neighborFinset u).image (fun v=>(u,v))

theorem mem_orderedRoots {u v : V} : (u,v)∈orderedRoots G ↔ G.Adj u v := by
  simp [orderedRoots]

theorem orderedRoots_card (hm : G.edgeFinset.card=51) : (orderedRoots G).card=102 := by
  classical
  have hdis : ((univ : Finset V):Set V).PairwiseDisjoint
      (fun u=>(G.neighborFinset u).image (fun v=>(u,v))) := by
    intro u _ v _ huv
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,he⟩ := mem_image.mp hz'
    exact huv (congrArg Prod.fst he).symm
  have he : ∀ u∈(univ : Finset V),((G.neighborFinset u).image (fun v=>(u,v))).card=G.degree u := by
    intro u _
    rw [card_image_of_injective _ (fun x y h=>congrArg Prod.snd h)]
    exact G.card_neighborFinset_eq_degree u
  rw [orderedRoots,card_biUnion hdis,sum_congr rfl he,G.sum_degrees_eq_twice_card_edges,hm]

def RootDoubles (r : V×V) : Finset V :=
  (edgeLayer G r.1 r.2 3).filter fun x=>degIn G (edgeLayer G r.1 r.2 2) x=2
def RootInternal (r : V×V) : ℕ :=
  ∑ x∈edgeLayer G r.1 r.2 3,degIn G (edgeLayer G r.1 r.2 3) x
def RootExtra (r : V×V) : ℕ :=
  ∑ x∈RootDoubles G r,degIn G (edgeLayer G r.1 r.2 3) x

noncomputable def RootWeighted (r : V×V) : ℕ :=
  ∑ x∈edgeLayer G r.1 r.2 3,
    ∑ y∈G.neighborFinset x∩edgeLayer G r.1 r.2 3,
      (SideSet G r.1 r.2 x).card*(SideSet G r.1 r.2 y).card

/-- Weight each inner-edge endpoint by its number of actual root
routes. Since two double endpoints cannot meet, each extra contact
is charged to exactly its double end. -/
theorem root_weighted_identity (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hg : GirthSeven G) (hm : G.edgeFinset.card=51) {u v : V} (huv : G.Adj u v) :
    RootWeighted G (u,v)=RootInternal G (u,v)+2*RootExtra G (u,v) := by
  classical
  let B := edgeLayer G u v 3
  let D := RootDoubles G (u,v)
  have hval : ∀ x∈B,(SideSet G u v x).card=1+(if x∈D then 1 else 0) := by
    intro x hx
    have he := side_count_eq_parent G hf hg huv hx
    have hp := ((edgeLayer_mem G).mp hx).2
    have hn : 0<(SideSet G u v x).card := by
      unfold edgeDepth at hp
      have h : G.dist u x=3 ∨ G.dist v x=3 := by omega
      rcases h with h|h
      · exact card_pos.mpr ⟨true,by simp [SideSet,sideVertex,h]⟩
      · exact card_pos.mpr ⟨false,by simp [SideSet,sideVertex,h]⟩
    have hle : (SideSet G u v x).card≤2 := by
      have hh := card_le_card (subset_univ (SideSet G u v x))
      simpa using hh
    have hd : x∈D↔(SideSet G u v x).card=2 := by
      change x∈(B.filter fun x=>degIn G (edgeLayer G u v 2) x=2) ↔ _
      rw [mem_filter,←he]
      simp [hx]
    split <;> simp_all [hd] <;> omega
  have hprod : ∀ x∈B,∀ y∈G.neighborFinset x∩B,
      (SideSet G u v x).card*(SideSet G u v y).card =
      1+(if x∈D then 1 else 0)+(if y∈D then 1 else 0) := by
    intro x hx y hy
    have hyB := (mem_inter.mp hy).2
    rw [hval x hx,hval y hyB]
    by_cases hxd : x∈D <;> by_cases hyd : y∈D
    · have hd1 := (mem_filter.mp hxd).2
      have hd2 := (mem_filter.mp hyd).2
      exact (no_double_double_inner G hc hf hg hm huv hx hyB ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1) hd1 hd2).elim
    · simp [hxd,hyd]
    · simp [hxd,hyd]
    · simp [hxd,hyd]
  have he : ∀ x∈B,(∑ y∈G.neighborFinset x∩B,(SideSet G u v x).card*(SideSet G u v y).card)=
      degIn G B x+(if x∈D then degIn G B x else 0)+degIn G D x := by
    intro x hx
    rw [sum_congr rfl (hprod x hx),sum_add_distrib,sum_add_distrib,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,mul_one,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have hf' : (G.neighborFinset x∩B).filter (fun y=>y∈D)=G.neighborFinset x∩D := by
      ext y
      simp only [mem_filter,mem_inter]
      constructor
      · tauto
      · intro hy
        exact ⟨⟨hy.1,(mem_filter.mp hy.2).1⟩,hy.2⟩
    rw [hf']
    by_cases hxd : x∈D <;> simp [hxd,degIn]
  unfold RootWeighted RootInternal RootExtra
  change (∑ x∈B,∑ y∈G.neighborFinset x∩B,_)=(∑ x∈B,degIn G B x)+2*(∑ x∈D,degIn G B x)
  rw [sum_congr rfl he,sum_add_distrib,sum_add_distrib,←sum_filter,
    degIn_symm G B D]
  have hf' : B.filter (fun y=>y∈D)=D := by
    ext y
    simp only [mem_filter]
    constructor
    · tauto
    · intro hy
      exact ⟨(mem_filter.mp hy).1,hy⟩
  rw [hf']
  omega

/-- Actual weighted-contact budget, before the three remaining
cardinality bijections. -/
theorem weighted_contact_budget (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hg : GirthSeven G) (hm : G.edgeFinset.card=51) :
    (∑ r∈orderedRoots G,RootWeighted G r)+6*(∑ r∈orderedRoots G,(RootDoubles G r).card)=
      2040+2*(∑ r∈orderedRoots G,RootExtra G r) := by
  have h : ∀ r∈orderedRoots G,RootWeighted G r+6*(RootDoubles G r).card=20+2*RootExtra G r := by
    intro r hr
    rcases r with ⟨u,v⟩
    have huv := (mem_orderedRoots G).mp hr
    have hh := root_b_internal_g7 G hc hf hg hm huv
    have hW := root_weighted_identity G hc hf hg hm huv
    change _∧_∧_∧RootInternal G (u,v)+6*(RootDoubles G (u,v)).card=20 at hh
    omega
  have hh := sum_congr rfl h
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul,orderedRoots_card G hm] at hh
  omega

/-- Tagged finite union, retaining upstream ownership. -/
def taggedUnion {A B : Type*} [DecidableEq A] [DecidableEq B]
    (S : Finset A) (F : A→Finset B) : Finset (A×B) :=
  S.biUnion fun a=>(F a).image (fun b=>(a,b))

theorem mem_taggedUnion {A B : Type*} [DecidableEq A] [DecidableEq B]
    {S : Finset A} {F : A→Finset B} {a : A} {b : B} :
    (a,b)∈taggedUnion S F ↔ a∈S ∧ b∈F a := by
  simp [taggedUnion]

theorem taggedUnion_card {A B : Type*} [DecidableEq A] [DecidableEq B]
    (S : Finset A) (F : A→Finset B) :
    (taggedUnion S F).card=∑ a∈S,(F a).card := by
  have hd : (S:Set A).PairwiseDisjoint (fun a=>(F a).image (fun b=>(a,b))) := by
    intro a _ a' _ hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨b',hb',he⟩ := mem_image.mp hx'
    exact hne (congrArg Prod.fst he).symm
  rw [taggedUnion,card_biUnion hd]
  apply sum_congr rfl
  intro a ha
  exact card_image_of_injective _ (fun b b' he=>congrArg Prod.snd he)

abbrev ContactTuple (V : Type*) := (V×V)×(V×(V×(Bool×Bool)))
abbrev DoubleTuple (V : Type*) := (V×V)×V
abbrev ExtraTuple (V : Type*) := (V×V)×(V×V)

noncomputable def Contacts : Finset (ContactTuple V) :=
  taggedUnion (orderedRoots G) fun r=>taggedUnion (edgeLayer G r.1 r.2 3) fun x=>
    taggedUnion (G.neighborFinset x∩edgeLayer G r.1 r.2 3) fun y=>
      (SideSet G r.1 r.2 x).product (SideSet G r.1 r.2 y)
noncomputable def SameContacts : Finset (ContactTuple V) :=
  (Contacts G).filter fun c=>c.2.2.2.1=c.2.2.2.2
noncomputable def OppContacts : Finset (ContactTuple V) :=
  (Contacts G).filter fun c=>c.2.2.2.1≠c.2.2.2.2
noncomputable def DoubleEvents : Finset (DoubleTuple V) :=
  taggedUnion (orderedRoots G) fun r=>RootDoubles G r
noncomputable def ExtraEvents : Finset (ExtraTuple V) :=
  taggedUnion (orderedRoots G) fun r=>taggedUnion (RootDoubles G r) fun x=>
    G.neighborFinset x∩edgeLayer G r.1 r.2 3

theorem contacts_card : (Contacts G).card=∑ r∈orderedRoots G,RootWeighted G r := by
  rw [Contacts,taggedUnion_card]
  apply sum_congr rfl
  intro r _
  rw [RootWeighted,taggedUnion_card]
  apply sum_congr rfl
  intro x _
  simp [taggedUnion_card,card_product]

theorem contact_split : (SameContacts G).card+(OppContacts G).card=(Contacts G).card := by
  have hu : SameContacts G∪OppContacts G=Contacts G := by
    ext c
    simp only [SameContacts,OppContacts,mem_union,mem_filter]
    tauto
  have hd : Disjoint (SameContacts G) (OppContacts G) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    exact (mem_filter.mp hc').2 (mem_filter.mp hc).2
  rw [←card_union_of_disjoint hd,hu]

theorem double_events_card :
    (DoubleEvents G).card=∑ r∈orderedRoots G,(RootDoubles G r).card := by rw [DoubleEvents,taggedUnion_card]

theorem extra_events_card :
    (ExtraEvents G).card=∑ r∈orderedRoots G,RootExtra G r := by
  rw [ExtraEvents,taggedUnion_card]
  apply sum_congr rfl
  intro r _
  rw [taggedUnion_card,RootExtra]
  rfl

theorem double_events_even [LinearOrder V] : 2∣(DoubleEvents G).card := by
  classical
  let S := DoubleEvents G
  let A := S.filter fun e=>e.1.1<e.1.2
  let f := fun e : DoubleTuple V=>((e.1.2,e.1.1),e.2)
  have hinv : ∀ e,f (f e)=e := fun e=>by rcases e with ⟨⟨u,v⟩,x⟩; rfl
  have hf : Function.Injective f := by intro e e' he; have hh := congrArg f he; rwa [hinv,hinv] at hh
  have hswap : ∀ e∈S,f e∈S := by
    rintro ⟨⟨u,v⟩,x⟩ he
    have hs : ∀ k,edgeLayer G v u k=edgeLayer G u v k := fun k=>edgeLayer_swap G v u k
    change ((v,u),x)∈DoubleEvents G
    simp only [DoubleEvents,mem_taggedUnion,mem_orderedRoots,RootDoubles,mem_filter] at *
    rw [hs,hs]
    exact ⟨he.1.symm,he.2⟩
  have hu : A∪A.image f=S := by
    ext e
    constructor
    · rintro (he|he)
      · exact (mem_filter.mp he).1
      · obtain ⟨e,he,rfl⟩ := mem_image.mp he
        exact hswap _ (mem_filter.mp he).1
    · intro he
      rcases e with ⟨⟨u,v⟩,x⟩
      have hadj := (mem_orderedRoots G).mp (mem_taggedUnion.mp he).1
      rcases lt_or_gt_of_ne hadj.ne with h|h
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨he,h⟩))
      · exact mem_union.mpr (Or.inr (mem_image.mpr ⟨f ((u,v),x),
          mem_filter.mpr ⟨hswap _ he,h⟩,hinv _⟩))
  have hd : Disjoint A (A.image f) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he'
    exact lt_asymm (mem_filter.mp hp).2 (mem_filter.mp he).2
  have h := congrArg Finset.card hu
  rw [card_union_of_disjoint hd,card_image_of_injective _ hf] at h
  exact ⟨A.card,by change S.card=2*A.card; omega⟩

/-- Every side-three shortest route has a unique internal pair. -/
theorem route_three_exists {r x : V} (hd : G.dist r x=3) :
    ∃ a b : V,G.Adj r a ∧ G.Adj a b ∧ G.Adj b x := by
  obtain ⟨b,hxb,hb⟩ := predecessor G (by omega : 0<G.dist r x)
  obtain ⟨a,hba,ha⟩ := predecessor G (by omega : 0<G.dist r b)
  exact ⟨a,b,G.dist_eq_one_iff_adj.mp (by omega),hba.symm,hxb.symm⟩

theorem route_three_unique (hg : GirthSeven G) {r x a b c d : V} (hd : G.dist r x=3)
    (ha : G.Adj r a) (hab : G.Adj a b) (hbx : G.Adj b x)
    (hc : G.Adj r c) (hcd : G.Adj c d) (hdx : G.Adj d x) : a=c ∧ b=d := by
  let p := Walk.cons ha (Walk.cons hab (Walk.cons hbx Walk.nil))
  let q := Walk.cons hc (Walk.cons hcd (Walk.cons hdx Walk.nil))
  have hp : p.IsPath := p.isPath_of_length_eq_dist (by simpa [p] using hd.symm)
  have hq : q.IsPath := q.isPath_of_length_eq_dist (by simpa [q] using hd.symm)
  have he := short_paths_unique_g7 G hg hp hq (by simp [p,q])
  exact ⟨congrArg (fun w : G.Walk r x=>w.getVert 1) he,
    congrArg (fun w : G.Walk r x=>w.getVert 2) he⟩

/-- The route's intermediate vertices belong to successive edge
layers; this is what makes the later C8 and theta tuple maps injective. -/
theorem route_three_layers {u v x a b : V} {flag : Bool}
    (hx : x∈edgeLayer G u v 3) (hr : G.Adj (sideVertex u v flag) a)
    (hab : G.Adj a b) (hbx : G.Adj b x) :
    a∈edgeLayer G u v 1 ∧ b∈edgeLayer G u v 2 := by
  have hxD := ((edgeLayer_mem G).mp hx).2
  have d0 : edgeDepth G u v (sideVertex u v flag)=0 := by
    cases flag <;> simp [sideVertex,edgeDepth]
  have h1 := edgeDepth_diff G (u:=u) (v:=v) hr
  have h2 := edgeDepth_diff G (u:=u) (v:=v) hab
  have h3 := edgeDepth_diff G (u:=u) (v:=v) hbx
  exact ⟨(edgeLayer_mem G).mpr ⟨adj_active G hr,by omega⟩,
    (edgeLayer_mem G).mpr ⟨adj_active G hab,by omega⟩⟩


/-- Both root side labels occur precisely at a double parent point. -/
theorem double_iff_sides (hf : ¬HasFarEdges G 4) (hg : GirthSeven G)
    {u v x : V} (huv : G.Adj u v) (hx : x∈edgeLayer G u v 3) :
    x∈RootDoubles G (u,v) ↔ G.dist u x=3 ∧ G.dist v x=3 := by
  constructor
  · intro h
    have hd : (edgeInto G u v x 2).card=2 := (mem_filter.mp h).2
    obtain ⟨p,hp,q,hq,hxp,hxq,hup,hvq,hux,hvx⟩ := edge_three_double_sides G hf hg huv hx hd
    exact ⟨hux,hvx⟩
  · intro h
    have hS : SideSet G u v x=univ := by
      ext b
      cases b <;> simp [SideSet,sideVertex,h.1,h.2]
    have hh := side_count_eq_parent G hf hg huv hx
    rw [hS,card_univ,Fintype.card_bool] at hh
    exact mem_filter.mpr ⟨hx,hh.symm⟩

/-- The third neighbor of a double center is unique. -/
theorem double_external_unique (hc : CubicOnSupport G)
    {x y z t t' : V} (hx : G.Adj x y) (hz : z∈RootDoubles G (x,y))
    (ht : G.Adj z t) (ht' : G.Adj z t')
    (hnot : t∉edgeLayer G x y 2) (hnot' : t'∉edgeLayer G x y 2) : t=t' := by
  let P := edgeInto G x y z 2
  let S := G.neighborFinset z \ P
  have hp : P.card=2 := (mem_filter.mp hz).2
  have hz0 := ((edgeLayer_mem G).mp (mem_filter.mp hz).1).1
  have hS : S.card=1 := by
    dsimp [S]
    have hsub : P⊆G.neighborFinset z := fun x hx=>(mem_inter.mp hx).1
    rw [card_sdiff_of_subset hsub,active_degree G hc hz0,hp]
  have htS : t∈S := mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ht,
    fun h=>hnot ((edgeInto_mem G).mp h).2⟩
  have htS' : t'∈S := mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ht',
    fun h=>hnot' ((edgeInto_mem G).mp h).2⟩
  exact card_le_one.mp (by omega : S.card≤1) t htS t' htS'

/-- The third neighbor cannot shorten either of the two root routes. -/
theorem double_external_far (hf : ¬HasFarEdges G 4) (hg : GirthSeven G)
    {x y z t : V} (hxy : G.Adj x y) (hz : z∈RootDoubles G (x,y))
    (hzt : G.Adj z t) (ht : t∉edgeLayer G x y 2) :
    3≤G.dist t x ∧ 3≤G.dist t y := by
  have hz3 := (mem_filter.mp hz).1
  have hzside := (double_iff_sides G hf hg hxy hz3).mp hz
  have harg : ∀ x' : V,x'=x ∨ x'=y → G.dist x' z=3 → 3≤G.dist t x' := by
    intro a ha haz
    by_contra! hn
    have hza : G.dist z a=3 := by rw [G.dist_comm]; exact haz
    have htn : G.dist t a≠0 := by
      intro he
      have hreach : G.Reachable t a := by
        exact active_reachable_any G hf (adj_active G hzt)
          (ha.elim (fun h=>h ▸ adj_active G hxy.symm) (fun h=>h ▸ adj_active G hxy))
      have hh := hreach.dist_eq_zero_iff.mp he
      subst t
      exact (by rw [G.dist_eq_one_iff_adj.mpr hzt] at hza; omega)
    obtain ⟨p,hp⟩ := (Reachable.of_dist_ne_zero htn).exists_walk_length_eq_dist
    let P := Walk.cons hzt p
    have hPbound := G.dist_le P
    change G.dist z a≤p.length+1 at hPbound
    have hP : P.IsPath := P.isPath_of_length_eq_dist (by change p.length+1=G.dist z a; omega)
    obtain ⟨b,hzb,hb⟩ := predecessor G (by omega : 0<G.dist a z)
    have hbD : edgeDepth G x y b=2 := by
      have hd := edgeDepth_diff G (u:=x) (v:=y) hzb
      have hzD := ((edgeLayer_mem G).mp hz3).2
      unfold edgeDepth at *
      rcases ha with h|h <;> rw [h] at hb <;> omega
    have hb2 : b∈edgeLayer G x y 2 := (edgeLayer_mem G).mpr ⟨adj_active G hzb,hbD⟩
    have hab : G.dist b a=2 := by rw [G.dist_comm]; omega
    obtain ⟨q,hq⟩ := (Reachable.of_dist_ne_zero (by omega : G.dist b a≠0)).exists_walk_length_eq_dist
    let Q := Walk.cons hzb q
    have hQ : Q.IsPath := Q.isPath_of_length_eq_dist (by change q.length+1=G.dist z a; omega)
    have he := short_paths_unique_g7 G hg hP hQ (by change p.length+1+(q.length+1)≤6; omega)
    have htb : t=b := congrArg (fun w : G.Walk z a=>w.getVert 1) he
    exact ht (htb.symm ▸ hb2)
  exact ⟨harg x (Or.inl rfl) hzside.1,harg y (Or.inr rfl) hzside.2⟩

theorem exists_double_external (hc : CubicOnSupport G) {x y z : V}
    (hz : z∈RootDoubles G (x,y)) :
    ∃ t,G.Adj z t ∧ t∉edgeLayer G x y 2 := by
  let P := edgeInto G x y z 2
  let S := G.neighborFinset z \ P
  have hp : P.card=2 := (mem_filter.mp hz).2
  have hz0 := ((edgeLayer_mem G).mp (mem_filter.mp hz).1).1
  have hS : S.card=1 := by
    dsimp [S]
    have hsub : P⊆G.neighborFinset z := fun x hx=>(mem_inter.mp hx).1
    rw [card_sdiff_of_subset hsub,active_degree G hc hz0,hp]
  obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0<S.card)
  obtain ⟨ht',hnt⟩ := mem_sdiff.mp ht
  have htadj := (G.mem_neighborFinset _ _).mp ht'
  exact ⟨t,htadj,fun h=>hnt ((edgeInto_mem G).mpr ⟨htadj,h⟩)⟩

theorem mem_same_contact {u v x y : V} {b c : Bool} :
    ((u,v),(x,(y,(b,c))))∈SameContacts G ↔
      G.Adj u v ∧ x∈edgeLayer G u v 3 ∧ y∈edgeLayer G u v 3 ∧ G.Adj x y ∧
      G.dist (sideVertex u v b) x=3 ∧ G.dist (sideVertex u v c) y=3 ∧ b=c := by
  simp only [SameContacts,Contacts,mem_filter,mem_taggedUnion,mem_orderedRoots,
    mem_inter,G.mem_neighborFinset,mem_product,SideSet,mem_univ,true_and]
  tauto

/-- Same-side contacts are exactly ordered-double events, together
with the orientation of the third edge at their double center. -/
theorem same_contacts_card (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hg : GirthSeven G) : (SameContacts G).card=2*(DoubleEvents G).card := by
  classical
  let f := fun c : ContactTuple V=>(( (c.2.1,c.2.2.1),sideVertex c.1.1 c.1.2 c.2.2.2.1),c.2.2.2.1)
  let S := (DoubleEvents G).product (univ : Finset Bool)
  have hmem : ∀ c∈SameContacts G,f c∈S := by
    rintro ⟨⟨u,v⟩,x,y,b,c⟩ hmem
    obtain ⟨huv,hx,hy,hxy,hbx,hcy,hbc⟩ := (mem_same_contact G).mp hmem
    subst c
    have hside : x∈active G ∧ y∈active G := ⟨((edgeLayer_mem G).mp hx).1,((edgeLayer_mem G).mp hy).1⟩
    have hcenter : sideVertex u v b∈active G := by cases b <;> simp [sideVertex,adj_active G huv,adj_active G huv.symm]
    have h1 : G.dist x (sideVertex u v b)=3 := by rw [G.dist_comm]; exact hbx
    have h2 : G.dist y (sideVertex u v b)=3 := by rw [G.dist_comm]; exact hcy
    have hz : sideVertex u v b∈edgeLayer G x y 3 := (edgeLayer_mem G).mpr ⟨hcenter,by simp [edgeDepth,h1,h2]⟩
    exact mem_product.mpr ⟨mem_taggedUnion.mpr ⟨(mem_orderedRoots G).mpr hxy,
      (double_iff_sides G hf hg hxy hz).mpr ⟨h1,h2⟩⟩,mem_univ _⟩
  have him : (SameContacts G).image f=S := by
    ext e
    constructor
    · intro he
      obtain ⟨c,hc,rfl⟩ := mem_image.mp he
      exact hmem c hc
    · rintro he
      rcases e with ⟨⟨⟨x,y⟩,z⟩,b⟩
      obtain ⟨he0,_⟩ := mem_product.mp he
      obtain ⟨hxy,hz⟩ := mem_taggedUnion.mp he0
      have hxy' := (mem_orderedRoots G).mp hxy
      obtain ⟨t,hzt,ht⟩ := exists_double_external G hc hz
      have hside := (double_iff_sides G hf hg hxy' (mem_filter.mp hz).1).mp hz
      have hfar := double_external_far G hf hg hxy' hz hzt ht
      have hzx : G.dist z x=3 := by rw [G.dist_comm]; exact hside.1
      have hzy : G.dist z y=3 := by rw [G.dist_comm]; exact hside.2
      have hx : x∈edgeLayer G z t 3 := (edgeLayer_mem G).mpr ⟨adj_active G hxy'.symm,by unfold edgeDepth; omega⟩
      have hy : y∈edgeLayer G z t 3 := (edgeLayer_mem G).mpr ⟨adj_active G hxy',by unfold edgeDepth; omega⟩
      cases b
      · have hswap : ∀ k,edgeLayer G t z k=edgeLayer G z t k := fun k=>edgeLayer_swap G t z k
        refine mem_image.mpr ⟨((t,z),(x,(y,(false,false)))) ,(mem_same_contact G).mpr
          ⟨hzt.symm,by rwa [hswap],by rwa [hswap],hxy',hzx,hzy,rfl⟩,rfl⟩
      · exact mem_image.mpr ⟨((z,t),(x,(y,(true,true)))),(mem_same_contact G).mpr
          ⟨hzt,hx,hy,hxy',hzx,hzy,rfl⟩,rfl⟩
  have hinj : Set.InjOn f (SameContacts G : Set (ContactTuple V)) := by
    rintro ⟨⟨u,v⟩,x,y,b,c⟩ hp ⟨⟨u',v'⟩,x',y',b',c'⟩ hq he
    obtain ⟨huv,hx,hy,hxy,hbx,hcy,hbc⟩ := (mem_same_contact G).mp hp
    obtain ⟨huv',hx',hy',hxy',hbx',hcy',hbc'⟩ := (mem_same_contact G).mp hq
    subst c
    subst c'
    change (((x,y),sideVertex u v b),b)=(((x',y'),sideVertex u' v' b'),b') at he
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    have he3 := congrArg Prod.fst he1
    have he4 := congrArg Prod.snd he1
    have hxx : x=x' := congrArg Prod.fst he3
    have hyy : y=y' := congrArg Prod.snd he3
    have hbb : b=b' := he2
    subst x'
    subst y'
    subst b'
    have hd : sideVertex u v b∈RootDoubles G (x,y) :=
      (mem_taggedUnion.mp (mem_product.mp (hmem _ hp)).1).2
    cases b
    · change v=v' at he4
      subst v'
      have hn : u∉edgeLayer G x y 2 := by
        intro h
        have hh := ((edgeLayer_mem G).mp h).2
        have hxD := ((edgeLayer_mem G).mp hx).2
        have hyD := ((edgeLayer_mem G).mp hy).2
        unfold edgeDepth at *
        rw [G.dist_comm (u:=x) (v:=u),G.dist_comm (u:=y) (v:=u)] at hh
        omega
      have hn' : u'∉edgeLayer G x y 2 := by
        intro h
        have hh := ((edgeLayer_mem G).mp h).2
        have hxD := ((edgeLayer_mem G).mp hx').2
        have hyD := ((edgeLayer_mem G).mp hy').2
        unfold edgeDepth at *
        rw [G.dist_comm (u:=x) (v:=u'),G.dist_comm (u:=y) (v:=u')] at hh
        omega
      have he := double_external_unique G hc hxy hd huv.symm huv'.symm hn hn'
      rw [he]
    · change u=u' at he4
      subst u'
      have hn : v∉edgeLayer G x y 2 := by
        intro h
        have hh := ((edgeLayer_mem G).mp h).2
        have hxD := ((edgeLayer_mem G).mp hx).2
        have hyD := ((edgeLayer_mem G).mp hy).2
        unfold edgeDepth at *
        rw [G.dist_comm (u:=x) (v:=v),G.dist_comm (u:=y) (v:=v)] at hh
        omega
      have hn' : v'∉edgeLayer G x y 2 := by
        intro h
        have hh := ((edgeLayer_mem G).mp h).2
        have hxD := ((edgeLayer_mem G).mp hx').2
        have hyD := ((edgeLayer_mem G).mp hy').2
        unfold edgeDepth at *
        rw [G.dist_comm (u:=x) (v:=v'),G.dist_comm (u:=y) (v:=v')] at hh
        omega
      have he := double_external_unique G hc hxy hd huv huv' hn hn'
      rw [he]
  rw [←him,card_image_iff.mpr hinj]
  rfl

#print axioms weighted_contact_budget
#print axioms contacts_card
#print axioms double_events_even
#print axioms same_contacts_card
end Erdos934Subcubic
