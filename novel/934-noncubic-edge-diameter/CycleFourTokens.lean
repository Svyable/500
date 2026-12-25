/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FullEndpoint

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

structure Cycle4Frame where
  C : Fin 4 ↪ V
  adj : ∀ i : Fin 4,G.Adj (C i) (C (i+1))
  X : Fin 4→V
  CX : ∀ i,G.Adj (C i) (X i)
  nbr : ∀ i,G.neighborFinset (C i)={C (i-1),C (i+1),X i}

theorem cycle4_frame_exists (hc : CubicOnSupport G) (C : Fin 4 ↪ V)
    (ha : ∀ i : Fin 4,G.Adj (C i) (C (i+1))) : Nonempty (Cycle4Frame G) := by
  have h : ∀ i : Fin 4,∃ x,G.Adj (C i) x ∧
      G.neighborFinset (C i)={C (i-1),C (i+1),x} := by
    intro i
    have hprev : G.Adj (C (i-1)) (C i) := by
      have he := (by decide : ∀ i : Fin 4,i-1+1=i) i
      simpa only [he] using ha (i-1)
    have hne : C (i-1)≠C (i+1) := fun he=>(by decide : ∀ i : Fin 4,i-1≠i+1) i (C.injective he)
    obtain ⟨x,hx,_,_,hn⟩ := third_neighbor G hc hprev (ha i) hne
    exact ⟨x,hx,hn⟩
  choose X hX using h
  exact ⟨⟨C,ha,X,fun i=>(hX i).1,fun i=>(hX i).2⟩⟩

namespace Cycle4Frame
variable {G} (T : Cycle4Frame G)

/-- Branch caps at the root cycle edge (r,r+1). -/
def cap (r i : Fin 4) : ℕ :=
  if i=r ∨ i=r+1 then 3 else 2

def tagBranch (r i : Fin 4) : Finset (Sum (Fin 4) (Fin 4×List V)) :=
  (words G (cap r i) (T.C i) (T.X i)).image (fun l=>Sum.inr (i,l))

def rootTags (r : Fin 4) : Finset (Sum (Fin 4) (Fin 4×List V)) :=
  (univ.image Sum.inl) ∪ (univ.biUnion (T.tagBranch r))

def edge : Sum (Fin 4) (Fin 4×List V)→Sym2 V
  | .inl i=>s(T.C i,T.C (i+1))
  | .inr (i,l)=>terminal (T.C i) (T.X i) l

def tip (p : Fin 4×List V) : V := (tipPair (T.C p.1) (T.X p.1) p.2).2
def prev (p : Fin 4×List V) : V := (tipPair (T.C p.1) (T.X p.1) p.2).1
def ext (_T : Cycle4Frame G) (p : Fin 4×List V) (x : V) : Fin 4×List V := (p.1,p.2++[x])
def valid (k : ℕ) (p : Fin 4×List V) : Prop := p.2∈words G k (T.C p.1) (T.X p.1)

theorem tagIn {r : Fin 4} {p : Fin 4×List V} (hp : T.valid (cap r p.1) p) :
    Sum.inr p∈T.rootTags r := by
  exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨p.1,mem_univ _,mem_image.mpr ⟨p.2,hp,by cases p; rfl⟩⟩))

theorem cycleTagIn (r i : Fin 4) : Sum.inl i∈T.rootTags r :=
  mem_union.mpr (Or.inl (mem_image.mpr ⟨i,mem_univ _,rfl⟩))

theorem rootTags_card (hc : CubicOnSupport G) (r : Fin 4) :
    (T.rootTags r).card=48 := by
  classical
  have hdis : ((univ : Finset (Fin 4)):Set (Fin 4)).PairwiseDisjoint (T.tagBranch r) := by
    intro i hi j hj hij
    change Disjoint (T.tagBranch r i) (T.tagBranch r j)
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
    obtain ⟨m,hm,he⟩ := mem_image.mp hz'
    have hh := Sum.inr.inj he
    exact hij (congrArg Prod.fst hh).symm
  have hd : Disjoint ((univ : Finset (Fin 4)).image Sum.inl)
    ((univ : Finset (Fin 4)).biUnion (T.tagBranch r)) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hz'
    obtain ⟨l,_,he⟩ := mem_image.mp hj
    cases he
  have hh : ∀ i∈(univ : Finset (Fin 4)),(T.tagBranch r i).card=binaryBound (cap r i) := by
    intro i _
    rw [tagBranch,card_image_of_injective _ (fun a b h=>congrArg Prod.snd (Sum.inr.inj h)),
      words_card_eq G hc _ _ _ (T.CX i)]
  rw [rootTags,card_union_of_disjoint hd,card_image_of_injective _ Sum.inl_injective,
    card_biUnion hdis,sum_congr rfl hh]
  exact (by decide +kernel : ∀ r : Fin 4,(univ : Finset (Fin 4)).card+
    (∑ i : Fin 4,binaryBound (cap r i))=48) r

/-- Every edge in a root branch cone is represented by its tagged
nonbacktracking words. -/
theorem branch_cover (r i : Fin 4) :
    cone G (cap r i) (T.C i) (T.X i)⊆(T.rootTags r).image T.edge := by
  intro e he
  rw [←words_image_terminal G] at he
  obtain ⟨l,hl,rfl⟩ := mem_image.mp he
  exact mem_image.mpr ⟨Sum.inr (i,l),T.tagIn hl,rfl⟩

theorem cycle_cover (r i : Fin 4) : s(T.C i,T.C (i+1))∈(T.rootTags r).image T.edge :=
  mem_image.mpr ⟨Sum.inl i,T.cycleTagIn r i,rfl⟩

/-- Exact cover of the FK metric ball by the 48 tokens.
This is the previous certified C4 cone expansion with its individual
branch terms preserved instead of discarding their identities. -/
theorem root_ball_cover (hc : CubicOnSupport G) (r : Fin 4) :
    ball G 4 (T.C r) (T.C (r+1))⊆(T.rootTags r).image T.edge := by
  let v := fun i : Fin 4=>T.C (r+i)
  let o := fun i : Fin 4=>T.X (r+i)
  let Cover := (T.rootTags r).image T.edge
  have hV : Function.Injective v := fun _ _ h =>add_left_cancel (T.C.injective h)
  have hN : ∀ i : Fin 4,G.neighborFinset (v i)={v (i-1),v (i+1),o i} := by
    intro i
    change G.neighborFinset (T.C (r+i))={T.C (r+(i-1)),T.C (r+(i+1)),T.X (r+i)}
    have he1 := (by decide : ∀ r i : Fin 4,r+i-1=r+(i-1)) r i
    have he2 := (by decide : ∀ r i : Fin 4,r+i+1=r+(i+1)) r i
    simpa only [he1,he2] using T.nbr (r+i)
  have hO : ∀ i,G.Adj (v i) (o i) := fun i=>T.CX (r+i)
  have hNe : ∀ i,o i≠v (i-1) ∧ o i≠v (i+1) := by
    intro i
    have h1 : v (i-1)≠v (i+1) := fun h=>(by decide : ∀ i : Fin 4,i-1≠i+1) i (hV h)
    have hcard : (G.neighborFinset (v i)).card=3 := hc _ _ (hO i).symm
    rw [hN] at hcard
    constructor <;> intro h <;> simp [h,h1,h1.symm] at hcard
  -- Root-specific cone terms.
  have hn0 : G.neighborFinset (v 0)={v 3,v 1,o 0} := hN 0
  have hn0' : G.neighborFinset (v 0)={v 1,v 3,o 0} := by
    rw [hn0]; ext z; simp only [mem_insert,mem_singleton]; tauto
  have hf0 := cone_split G (v 3) (v 0) (v 1) (o 0) hn0
    (fun h=>(by decide : (3:Fin 4)≠1) (hV h)) (hNe 0).1.symm
  have hr0 := cone_split G (v 1) (v 0) (v 3) (o 0) hn0'
    (fun h=>(by decide : (1:Fin 4)≠3) (hV h)) (hNe 0).2.symm
  have he0 : s(v 0,v 1)∈Cover := by
    change s(T.C (r+0),T.C (r+1))∈(T.rootTags r).image T.edge
    have he := (by decide : ∀ r : Fin 4,(r+0)+1=r+1) r
    simpa only [he] using T.cycle_cover r (r+0)
  have he0' : s(v 1,v 0)∈Cover := by rw [Sym2.eq_swap]; exact he0
  have hsub0 : cone G 3 (v 0) (o 0)⊆Cover := by
    change cone G 3 (T.C (r+0)) (T.X (r+0))⊆(T.rootTags r).image T.edge
    have he := (by decide : ∀ r : Fin 4,cap r (r+0)=3) r
    simpa only [he] using T.branch_cover r (r+0)
  have hn1 : G.neighborFinset (v 1)={v 0,v 2,o 1} := hN 1
  have hn1' : G.neighborFinset (v 1)={v 2,v 0,o 1} := by
    rw [hn1]; ext z; simp only [mem_insert,mem_singleton]; tauto
  have hf1 := cone_split G (v 0) (v 1) (v 2) (o 1) hn1
    (fun h=>(by decide : (0:Fin 4)≠2) (hV h)) (hNe 1).1.symm
  have hr1 := cone_split G (v 2) (v 1) (v 0) (o 1) hn1'
    (fun h=>(by decide : (2:Fin 4)≠0) (hV h)) (hNe 1).2.symm
  have he1 : s(v 1,v 2)∈Cover := by
    change s(T.C (r+1),T.C (r+2))∈(T.rootTags r).image T.edge
    have he := (by decide : ∀ r : Fin 4,(r+1)+1=r+2) r
    simpa only [he] using T.cycle_cover r (r+1)
  have he1' : s(v 2,v 1)∈Cover := by rw [Sym2.eq_swap]; exact he1
  have hsub1 : cone G 3 (v 1) (o 1)⊆Cover := by
    change cone G 3 (T.C (r+1)) (T.X (r+1))⊆(T.rootTags r).image T.edge
    have he := (by decide : ∀ r : Fin 4,cap r (r+1)=3) r
    simpa only [he] using T.branch_cover r (r+1)
  have hn2 : G.neighborFinset (v 2)={v 1,v 3,o 2} := hN 2
  have hn2' : G.neighborFinset (v 2)={v 3,v 1,o 2} := by
    rw [hn2]; ext z; simp only [mem_insert,mem_singleton]; tauto
  have hf2 := cone_split G (v 1) (v 2) (v 3) (o 2) hn2
    (fun h=>(by decide : (1:Fin 4)≠3) (hV h)) (hNe 2).1.symm
  have hr2 := cone_split G (v 3) (v 2) (v 1) (o 2) hn2'
    (fun h=>(by decide : (3:Fin 4)≠1) (hV h)) (hNe 2).2.symm
  have he2 : s(v 2,v 3)∈Cover := by
    change s(T.C (r+2),T.C (r+3))∈(T.rootTags r).image T.edge
    have he := (by decide : ∀ r : Fin 4,(r+2)+1=r+3) r
    simpa only [he] using T.cycle_cover r (r+2)
  have he2' : s(v 3,v 2)∈Cover := by rw [Sym2.eq_swap]; exact he2
  have hsub2 : cone G 2 (v 2) (o 2)⊆Cover := by
    change cone G 2 (T.C (r+2)) (T.X (r+2))⊆(T.rootTags r).image T.edge
    have he := (by decide : ∀ r : Fin 4,cap r (r+2)=2) r
    simpa only [he] using T.branch_cover r (r+2)
  have hn3 : G.neighborFinset (v 3)={v 2,v 0,o 3} := hN 3
  have hn3' : G.neighborFinset (v 3)={v 0,v 2,o 3} := by
    rw [hn3]; ext z; simp only [mem_insert,mem_singleton]; tauto
  have hf3 := cone_split G (v 2) (v 3) (v 0) (o 3) hn3
    (fun h=>(by decide : (2:Fin 4)≠0) (hV h)) (hNe 3).1.symm
  have hr3 := cone_split G (v 0) (v 3) (v 2) (o 3) hn3'
    (fun h=>(by decide : (0:Fin 4)≠2) (hV h)) (hNe 3).2.symm
  have he3 : s(v 3,v 0)∈Cover := by
    change s(T.C (r+3),T.C (r+0))∈(T.rootTags r).image T.edge
    have he := (by decide : ∀ r : Fin 4,(r+3)+1=r+0) r
    simpa only [he] using T.cycle_cover r (r+3)
  have he3' : s(v 0,v 3)∈Cover := by rw [Sym2.eq_swap]; exact he3
  have hsub3 : cone G 2 (v 3) (o 3)⊆Cover := by
    change cone G 2 (T.C (r+3)) (T.X (r+3))⊆(T.rootTags r).image T.edge
    have he := (by decide : ∀ r : Fin 4,cap r (r+3)=2) r
    simpa only [he] using T.branch_cover r (r+3)
  have hc0 : v 0=T.C r := by simp [v]
  have hc1 : v 1=T.C (r+1) := rfl
  rw [←hc0,←hc1]
  change ball G 4 (v 0) (v 1)⊆Cover
  intro e he
  simp only [ball,hf0,hr0,hf1,hr1,hf2,hr2,hf3,hr3,cone_zero,mem_union,mem_insert,mem_singleton,or_assoc] at he
  rcases he with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17
  · exact h0.symm ▸ he0
  · exact h1.symm ▸ he1
  · exact h2.symm ▸ he2
  · exact h3.symm ▸ he3
  · exact h4.symm ▸ he0
  · exact h5.symm ▸ hsub0 (root_mem_cone G 3 _ _)
  · exact hsub3 (cone_mono G (by decide : 1≤2) _ _ h6)
  · exact hsub2 h7
  · exact hsub1 h8
  · exact h9.symm ▸ he0'
  · exact h10.symm ▸ he3'
  · exact h11.symm ▸ he2'
  · exact h12.symm ▸ he1'
  · exact h13.symm ▸ he0'
  · exact h14.symm ▸ hsub1 (root_mem_cone G 3 _ _)
  · exact hsub2 (cone_mono G (by decide : 1≤2) _ _ h15)
  · exact hsub3 h16
  · exact hsub0 h17


theorem root_inj (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (r : Fin 4) :
    Set.InjOn T.edge (T.rootTags r : Set (Sum (Fin 4) (Fin 4×List V))) := by
  apply card_image_iff.mp
  have hsub := (edge_subset_ball_four G hf _ _ (T.adj r)).trans (T.root_ball_cover hc r)
  have hh := card_le_card hsub
  rw [hm] at hh
  have hle : ((T.rootTags r).image T.edge).card≤(T.rootTags r).card := card_image_le
  rw [T.rootTags_card hc] at hle ⊢
  exact le_antisymm hle hh

theorem branch_edge {p : Fin 4×List V} :
    T.edge (.inr p)=s(T.prev p,T.tip p) := rfl
theorem ext_edge {p : Fin 4×List V} {x : V} :
    T.edge (.inr (T.ext p x))=s(T.tip p,x) := terminal_append _ _ _ _
theorem ext_tip {p : Fin 4×List V} {x : V} : T.tip (T.ext p x)=x := by
  exact congrArg Prod.snd (tipPair_append _ _ _ _)

theorem tip_adjacent {p : Fin 4×List V} {k : ℕ} (hp : T.valid k p) :
    G.Adj (T.prev p) (T.tip p) := tip_adj G (T.CX p.1) hp

theorem extension_valid {p : Fin 4×List V} {k : ℕ} {x : V} (hp : T.valid k p)
    (hx : G.Adj (T.tip p) x) (hn : x≠T.prev p) : T.valid (k+1) (T.ext p x) :=
  append_mem_words G hp hx hn

theorem ext_injective {p q : Fin 4×List V} {x y : V} (h : T.ext p x=T.ext q y) : p=q := by
  apply Prod.ext
  · have hh : (T.ext p x).1=(T.ext q y).1 := congrArg Prod.fst h
    exact hh
  · have hh : p.2++[x]=q.2++[y] := congrArg Prod.snd h
    have hr := congrArg List.reverse hh
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at hr
    have htail := (List.cons.inj hr).2
    simpa using congrArg List.reverse htail

theorem ext_tagIn {r : Fin 4} {p : Fin 4×List V} {x : V} {k : ℕ}
    (hp : T.valid k p) (hcap : p.2.length+1≤cap r p.1)
    (hx : G.Adj (T.tip p) x) (hne : x≠T.prev p) :
    Sum.inr (T.ext p x)∈T.rootTags r := by
  apply T.tagIn (p:=T.ext p x)
  exact words_to_length G (T.extension_valid hp hx hne) (by simpa [ext] using hcap)

def baseTag : Sum (Fin 4) (Fin 4×List V)→Prop
  | .inl _=>True
  | .inr p=>p.2=[]

theorem incident_base_tag (r i : Fin 4) {x : V} (h : G.Adj (T.C i) x) :
    ∃ t∈T.rootTags r,baseTag t ∧ T.edge t=s(T.C i,x) := by
  have hh := (G.mem_neighborFinset _ _).mpr h
  rw [T.nbr,mem_insert,mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl|rfl
  · refine ⟨Sum.inl (i-1),T.cycleTagIn r _,trivial,?_⟩
    change s(T.C (i-1),T.C (i-1+1))=s(T.C i,T.C (i-1))
    rw [(by decide : ∀ i : Fin 4,i-1+1=i) i]
    exact Sym2.eq_swap
  · exact ⟨Sum.inl i,T.cycleTagIn r _,trivial,rfl⟩
  · exact ⟨Sum.inr (i,[]),T.tagIn (nil_mem_words G _ _ _),rfl,rfl⟩


theorem common_tag {p : Fin 4×List V} (hp : T.valid 2 p) (r : Fin 4) :
    Sum.inr p∈T.rootTags r := by
  apply T.tagIn
  exact words_to_length G hp ((words_length_le G hp).trans
    ((by decide : ∀ r i : Fin 4,2≤cap r i) r p.1))

theorem tag_of_edge (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (r : Fin 4) {e : Sym2 V} (he : e∈G.edgeFinset) :
    ∃ t∈T.rootTags r,T.edge t=e :=
  mem_image.mp ((T.root_ball_cover hc r) (edge_subset_ball_four G hf _ _ (T.adj r) he))

theorem tag_cases {r : Fin 4} {t : Sum (Fin 4) (Fin 4×List V)}
    (ht : t∈T.rootTags r) :
    (∃ i,t=Sum.inl i) ∨ ∃ p,t=Sum.inr p ∧ T.valid (cap r p.1) p := by
  rcases mem_union.mp ht with ht|ht
  · obtain ⟨i,_,h⟩ := mem_image.mp ht
    exact Or.inl ⟨i,h.symm⟩
  · obtain ⟨i,_,ht⟩ := mem_biUnion.mp ht
    obtain ⟨l,hl,h⟩ := mem_image.mp ht
    exact Or.inr ⟨(i,l),h.symm,hl⟩

/-- Equality of all four 48-token covers rules out every common
tip collision, even between opposite branches. One extension is enough. -/
theorem tip_unique (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) {p q : Fin 4×List V}
    (hp : T.valid 2 p) (hq : T.valid 2 q) (he : T.tip p=T.tip q) :
    p=q := by
  let r := p.1
  have hinj := T.root_inj hc hf hm r
  have h1 := T.common_tag hp r
  have h2 := T.common_tag hq r
  by_cases hprev : T.prev p=T.prev q
  · have hh : T.edge (.inr p)=T.edge (.inr q) := by rw [T.branch_edge,T.branch_edge,he,hprev]
    exact Sum.inr.inj (hinj h1 h2 hh)
  · exfalso
    have hcap : p.2.length+1≤cap r p.1 := by
      have hl := words_length_le G hp
      have hc' : cap r p.1=3 := by simp [r,cap]
      omega
    have hp' : G.Adj (T.tip p) (T.prev q) := by rw [he]; exact (T.tip_adjacent hq).symm
    have hext := T.ext_tagIn hp hcap hp' (Ne.symm hprev)
    have hh : T.edge (.inr (T.ext p (T.prev q)))=T.edge (.inr q) := by
      rw [T.ext_edge,T.branch_edge,he]
      exact Sym2.eq_swap
    have hpq := Sum.inr.inj (hinj hext h2 hh)
    have hh' := congrArg T.tip hpq
    rw [T.ext_tip] at hh'
    exact (T.tip_adjacent hq).ne hh'

theorem tip_outside_cycle (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) {p : Fin 4×List V} (hp : T.valid 2 p) (i : Fin 4) :
    T.tip p≠T.C i := by
  intro he
  let r := p.1
  have hpt := T.tip_adjacent hp
  let S := (G.neighborFinset (T.tip p)).erase (T.prev p)
  have hmem : T.prev p∈G.neighborFinset (T.tip p) := (G.mem_neighborFinset _ _).mpr hpt.symm
  have hS : S.card=2 := by dsimp [S]; rw [card_erase_of_mem hmem,hc _ _ hpt]
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<S.card)
  obtain ⟨hxprev,hxadj⟩ := mem_erase.mp hx
  have hx' := (G.mem_neighborFinset _ _).mp hxadj
  have hcap : p.2.length+1≤cap r p.1 := by
    have hl := words_length_le G hp
    have hc' : cap r p.1=3 := by simp [r,cap]
    omega
  have ht := T.ext_tagIn hp hcap hx' hxprev
  obtain ⟨q,hq,hqbase,hqe⟩ := T.incident_base_tag r i (x:=x) (by rwa [←he])
  have heq : T.edge (.inr (T.ext p x))=T.edge q := by rw [T.ext_edge,he,hqe]
  have hh := T.root_inj hc hf hm r ht hq heq
  subst q
  change p.2++[x]=[] at hqbase
  simp at hqbase

/-- A genuine length-three branch tag has its unique length-two
prefix as a long tip. -/
theorem prefix_three {p : Fin 4×List V} (hp : T.valid 3 p) (hl : p.2.length=3) :
    ∃ q : Fin 4×List V,∃ x : V,q.1=p.1 ∧ T.valid 2 q ∧ q.2.length=2 ∧ p=T.ext q x := by
  rcases p with ⟨i,l⟩
  cases l with
  | nil => simp at hl
  | cons a l =>
    cases l with
    | nil => simp at hl
    | cons b l =>
      cases l with
      | nil => simp at hl
      | cons c l =>
        cases l with
        | cons d l => simp at hl
        | nil =>
          obtain ⟨h1,h2,hrest⟩ := (cons_mem_words G).mp hp
          obtain ⟨h3,h4,_⟩ := (cons_mem_words G).mp hrest
          have hq : T.valid 2 (i,[a,b]) := (cons_mem_words G).mpr
            ⟨h1,h2,(cons_mem_words G).mpr ⟨h3,h4,nil_mem_words G _ _ _⟩⟩
          exact ⟨(i,[a,b]),c,rfl,hq,rfl,rfl⟩

/-- An outer edge of branch i is represented by the opposite
branch i+2, not by an adjacent branch: adjacent-root injectivity
excludes both common tags and conflicting adjacent outer tags. -/
theorem outer_partner (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) {p : Fin 4×List V}
    (hp : T.valid 3 p) (hl : p.2.length=3) :
    ∃ q,T.valid 3 q ∧ q.2.length=3 ∧ q.1=p.1+2 ∧ T.edge (.inr p)=T.edge (.inr q) := by
  have hE : T.edge (.inr p)∈G.edgeFinset := by
    rw [T.branch_edge]
    simpa using T.tip_adjacent hp
  have hpSelf : Sum.inr p∈T.rootTags p.1 := T.tagIn (by simpa [cap] using hp)
  have hinj := T.root_inj hc hf hm p.1
  obtain ⟨t,ht,hte⟩ := T.tag_of_edge hc hf (p.1+1) hE
  rcases T.tag_cases ht with ⟨i,rfl⟩|⟨q,rfl,hq⟩
  · have hh := hinj hpSelf (T.cycleTagIn p.1 i) hte.symm
    cases hh
  · have hlen := words_length_le G hq
    have hcap : cap (p.1+1) q.1≤3 := (by decide : ∀ r i : Fin 4,cap r i≤3) _ _
    have hlen3 : q.2.length≤3 := hlen.trans hcap
    have hq3 : T.valid 3 q := words_to_length G hq hlen3
    have hlq : q.2.length=3 := by
      by_contra hn
      have hq2 := words_to_length G hq (by omega : q.2.length≤2)
      have hh := Sum.inr.inj (hinj hpSelf (T.common_tag hq2 p.1) hte.symm)
      have hlen' : p.2.length=q.2.length := congrArg List.length (congrArg Prod.snd hh)
      omega
    have hcap3 : cap (p.1+1) q.1=3 := by omega
    have hpos := (by decide : ∀ i j : Fin 4,cap (i+1) j=3 → j=i+1 ∨ j=i+2) p.1 q.1 hcap3
    rcases hpos with h|h
    · have hc' : cap p.1 q.1=3 := by rw [h]; simp [cap]
      have hqSelf : Sum.inr q∈T.rootTags p.1 := T.tagIn (by rw [hc']; exact hq3)
      have hh := Sum.inr.inj (hinj hpSelf hqSelf hte.symm)
      have he : p.1=q.1 := congrArg Prod.fst hh
      exact ((by decide : ∀ i : Fin 4,i≠i+1) p.1 (he.trans h)).elim
    · exact ⟨q,hq3,hlq,h,hte.symm⟩


/-- An actual cycle vertex or an actual branch-tip depth. Injectivity
of the common tags makes the branch and depth unique. -/
def At (v : V) (i : Fin 4) (k : ℕ) : Prop :=
  (k=0 ∧ v=T.C i) ∨ ∃ l : List V,T.valid 2 (i,l) ∧ k=l.length+1 ∧ v=T.tip (i,l)

theorem at_tip {p : Fin 4×List V} (hp : T.valid 2 p) :
    T.At (T.tip p) p.1 (p.2.length+1) := by
  rcases p with ⟨i,l⟩
  exact Or.inr ⟨l,hp,rfl,rfl⟩

theorem at_prev {p : Fin 4×List V} (hp : T.valid 2 p) :
    T.At (T.prev p) p.1 p.2.length := by
  have hl := words_length_le G hp
  rcases p with ⟨i,l⟩
  cases l with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | cons a l =>
    cases l with
    | nil => exact Or.inr ⟨[],nil_mem_words G _ _ _,rfl,rfl⟩
    | cons b l =>
      cases l with
      | cons c l => simp at hl
      | nil =>
        obtain ⟨h1,h2,_⟩ := (cons_mem_words G).mp hp
        have hq : T.valid 2 (i,[a]) := (cons_mem_words G).mpr
          ⟨h1,h2,nil_mem_words G _ _ _⟩
        exact Or.inr ⟨[a],hq,rfl,rfl⟩

theorem at_unique (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) {v : V} {i j : Fin 4} {k l : ℕ}
    (hi : T.At v i k) (hj : T.At v j l) : i=j ∧ k=l := by
  rcases hi with ⟨hk,hi⟩|⟨x,hx,hkx,hi⟩ <;> rcases hj with ⟨hl,hj⟩|⟨y,hy,hly,hj⟩
  · exact ⟨T.C.injective (hi.symm.trans hj),hk.trans hl.symm⟩
  · exact (T.tip_outside_cycle hc hf hm hy i (hj.symm.trans hi)).elim
  · exact (T.tip_outside_cycle hc hf hm hx j (hi.symm.trans hj)).elim
  · have he : (i,x)=(j,y) := T.tip_unique hc hf hm hx hy (hi.symm.trans hj)
    have he1 : i=j := congrArg Prod.fst he
    have he2 : x=y := congrArg Prod.snd he
    exact ⟨he1,by rw [hkx,hly,he2]⟩

theorem outer_endpoints (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) {p : Fin 4×List V}
    (hp : T.valid 3 p) (hl : p.2.length=3) :
    ∃ u v,T.edge (.inr p)=s(u,v) ∧ T.At u p.1 3 ∧ T.At v (p.1+2) 3 := by
  obtain ⟨a,x,ha,hav,hal,hpEq⟩ := T.prefix_three hp hl
  obtain ⟨q,hq,hlq,hbranch,heq⟩ := T.outer_partner hc hf hm hp hl
  obtain ⟨b,y,hb,hbv,hbl,hqEq⟩ := T.prefix_three hq hlq
  have hbranch' : b.1=p.1+2 := hb.trans hbranch
  have hneq : T.tip a≠T.tip b := by
    intro h
    have hh : a=b := T.tip_unique hc hf hm hav hbv h
    have hh' : a.1=b.1 := congrArg Prod.fst hh
    exact (by decide : ∀ i : Fin 4,i≠i+2) p.1
      (ha.symm.trans (hh'.trans hbranch'))
  have hae : T.edge (.inr p)=s(T.tip a,x) := by rw [hpEq,T.ext_edge]
  have hbe : T.edge (.inr q)=s(T.tip b,y) := by rw [hqEq,T.ext_edge]
  have hh := heq
  rw [hae,hbe,Sym2.eq_iff] at hh
  rcases hh with ⟨hh,_⟩|⟨_,hh⟩
  · exact (hneq hh).elim
  · refine ⟨T.tip a,T.tip b,?_,?_,?_⟩
    · rw [hae,hh]
    · have h := T.at_tip hav
      rw [ha,hal] at h
      exact h
    · have h := T.at_tip hbv
      rw [hbranch',hbl] at h
      exact h

/-- Orientation-independent edge classification. A parity-changing
edge must have both endpoints on the root cycle. -/
def EdgeAt (u v : V) : Prop :=
  ∃ i j : Fin 4,∃ k l : ℕ,T.At u i k ∧ T.At v j l ∧
    k≤l+1 ∧ l≤k+1 ∧ (i.val%2=j.val%2 ∨ k=0 ∧ l=0)

theorem orient_edge_at {u v a b : V} {i j : Fin 4} {k l : ℕ}
    (ha : T.At a i k) (hb : T.At b j l) (he : s(a,b)=s(u,v))
    (hkl : k≤l+1) (hlk : l≤k+1) (hp : i.val%2=j.val%2 ∨ k=0 ∧ l=0) :
    T.EdgeAt u v := by
  rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩|⟨h1,h2⟩
  · subst u; subst v
    exact ⟨i,j,k,l,ha,hb,hkl,hlk,hp⟩
  · subst v; subst u
    refine ⟨j,i,l,k,hb,ha,hlk,hkl,?_⟩
    exact hp.elim (fun h=>Or.inl h.symm) (fun h=>Or.inr ⟨h.2,h.1⟩)

theorem edge_at (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) {u v : V} (h : G.Adj u v) :
    T.EdgeAt u v := by
  have he : s(u,v)∈G.edgeFinset := by simpa using h
  obtain ⟨t,ht,hte⟩ := T.tag_of_edge hc hf 0 he
  rcases T.tag_cases ht with ⟨i,rfl⟩|⟨p,rfl,hp⟩
  · exact T.orient_edge_at (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) hte
      (by decide : (0:ℕ)≤0+1) (by decide : (0:ℕ)≤0+1) (Or.inr ⟨rfl,rfl⟩)
  · have hl := (words_length_le G hp).trans ((by decide : ∀ r i : Fin 4,cap r i≤3) 0 p.1)
    by_cases h2 : p.2.length≤2
    · have hp2 := words_to_length G hp h2
      rw [T.branch_edge] at hte
      exact T.orient_edge_at (T.at_prev hp2) (T.at_tip hp2) hte (by omega) (by omega) (Or.inl rfl)
    · have hp3 := words_to_length G hp hl
      have hlen : p.2.length=3 := by omega
      obtain ⟨a,b,he,hA,hB⟩ := T.outer_endpoints hc hf hm hp3 hlen
      have hpar : p.1.val%2=(p.1+2).val%2 :=
        (by decide : ∀ i : Fin 4,i.val%2=(i+2).val%2) p.1
      exact T.orient_edge_at hA hB (he.symm.trans hte) (by decide : (3:ℕ)≤3+1)
        (by decide : (3:ℕ)≤3+1) (Or.inl hpar)

/-- Any walk whose length is at most its initial branch depth
cannot cross a parity-changing edge of the four-cycle. -/
theorem walk_preserves_parity (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) {u v : V} (w : G.Walk u v) :
    ∀ i k,T.At u i k→w.length≤k→∃ j l,T.At v j l ∧ i.val%2=j.val%2 := by
  induction w with
  | nil =>
    intro i k hi _
    exact ⟨i,k,hi,rfl⟩
  | @cons u v z huv w ih =>
    intro i k hu hlen
    obtain ⟨i',j,k',l,hu',hv,hkl,hlk,hpar⟩ := T.edge_at hc hf hm huv
    obtain ⟨hi,hk⟩ := T.at_unique hc hf hm hu hu'
    subst i'
    subst k'
    change w.length+1≤k at hlen
    have hpar' : i.val%2=j.val%2 := by
      rcases hpar with h|h
      · exact h
      · omega
    have hlen' : w.length≤l := by omega
    obtain ⟨j',l',hz,hpar''⟩ := ih j l hv hlen'
    exact ⟨j',l',hz,hpar'.trans hpar''⟩

theorem outer_edge_exists (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (i : Fin 4) :
    ∃ a b,G.Adj a b ∧ T.At a i 3 ∧ T.At b (i+2) 3 := by
  let S := words G 3 (T.C i) (T.X i) \ words G 2 (T.C i) (T.X i)
  have hS : S.card=8 := by
    dsimp [S]
    rw [card_sdiff_of_subset (words_mono G 2 _ _),words_card_eq G hc _ _ _ (T.CX i),
      words_card_eq G hc _ _ _ (T.CX i)]
    decide
  obtain ⟨l,hl⟩ := card_pos.mp (by omega : 0<S.card)
  obtain ⟨hl3,hn⟩ := mem_sdiff.mp hl
  have hlen : l.length=3 := by
    have hle := words_length_le G hl3
    by_contra hn'
    exact hn (words_to_length G hl3 (by omega))
  obtain ⟨a,b,he,hA,hB⟩ := T.outer_endpoints hc hf hm (p:=(i,l)) hl3 hlen
  have hE : T.edge (.inr (i,l))∈G.edgeFinset := by
    rw [T.branch_edge]
    simpa using T.tip_adjacent (p:=(i,l)) hl3
  rw [he] at hE
  exact ⟨a,b,by simpa using hE,hA,hB⟩

/-- A 48-edge no-far cubic graph has no four-cycle. The equality
case of the old 48-token estimate forces two parity-separated
outer edges, contradicting the actual distance predicate. -/
theorem no_four_cycle_48 (T : Cycle4Frame G) (hc : CubicOnSupport G)
    (hf : ¬HasFarEdges G 4) (hm : G.edgeFinset.card=48) : False := by
  obtain ⟨a,b,hab,ha,hb⟩ := T.outer_edge_exists hc hf hm 0
  obtain ⟨c,d,hcd,hc',hd⟩ := T.outer_edge_exists hc hf hm 1
  obtain ⟨x,hx,y,hy,w,hw⟩ := near_edges G hf hab hcd
  have hX : ∃ i : Fin 4,T.At x i 3 ∧ i.val%2=0 := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with h|h
    · subst x; exact ⟨0,ha,by decide⟩
    · subst x; exact ⟨2,hb,by decide⟩
  have hY : ∃ j : Fin 4,T.At y j 3 ∧ j.val%2=1 := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with h|h
    · subst y; exact ⟨1,hc',by decide⟩
    · subst y; exact ⟨3,hd,by decide⟩
  obtain ⟨i,hi,hi'⟩ := hX
  obtain ⟨j,hj,hj'⟩ := hY
  obtain ⟨r,l,hr,hr'⟩ := T.walk_preserves_parity hc hf hm w i 3 hi (by omega)
  obtain ⟨hij,_⟩ := T.at_unique hc hf hm hr hj
  rw [hij,hi',hj'] at hr'
  omega

end Cycle4Frame

#print axioms Cycle4Frame.rootTags_card
#print axioms Cycle4Frame.root_inj
#print axioms Cycle4Frame.tip_unique
#print axioms Cycle4Frame.outer_partner
#print axioms Cycle4Frame.edge_at
#print axioms Cycle4Frame.walk_preserves_parity
#print axioms Cycle4Frame.no_four_cycle_48
end Erdos934Subcubic
