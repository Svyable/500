/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AdjacentRoot

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

structure Cycle5Frame where
  C : Fin 5 ↪ V
  adj : ∀ i : Fin 5,G.Adj (C i) (C (i+1))
  X : Fin 5→V
  CX : ∀ i,G.Adj (C i) (X i)
  nbr : ∀ i,G.neighborFinset (C i)={C (i-1),C (i+1),X i}

theorem cycle5_frame_exists (hc : CubicOnSupport G) (C : Fin 5 ↪ V)
    (ha : ∀ i : Fin 5,G.Adj (C i) (C (i+1))) : Nonempty (Cycle5Frame G) := by
  have h : ∀ i : Fin 5,∃ x,G.Adj (C i) x ∧
      G.neighborFinset (C i)={C (i-1),C (i+1),x} := by
    intro i
    have hprev : G.Adj (C (i-1)) (C i) := by
      have he := (by decide : ∀ i : Fin 5,i-1+1=i) i
      simpa only [he] using ha (i-1)
    have hne : C (i-1)≠C (i+1) := fun he=>(by decide : ∀ i : Fin 5,i-1≠i+1) i (C.injective he)
    obtain ⟨x,hx,_,_,hn⟩ := third_neighbor G hc hprev (ha i) hne
    exact ⟨x,hx,hn⟩
  choose X hX using h
  exact ⟨⟨C,ha,X,fun i=>(hX i).1,fun i=>(hX i).2⟩⟩

theorem words_length_le {k : ℕ} {a b : V} {l : List V} (hl : l∈words G k a b) :
    l.length≤k := by
  induction k generalizing a b l with
  | zero =>
    have he : l=[] := by simpa [words] using hl
    subst l
    simp
  | succ k ih =>
    cases l with
    | nil => simp
    | cons c cs =>
      have hh := ih ((cons_mem_words G).mp hl).2.2
      simpa [List.length_cons] using Nat.succ_le_succ hh

theorem words_to_length {k m : ℕ} {a b : V} {l : List V}
    (hl : l∈words G k a b) (hm : l.length≤m) : l∈words G m a b := by
  induction m generalizing k a b l with
  | zero =>
    have he : l=[] := List.length_eq_zero_iff.mp (by omega)
    subst l
    exact nil_mem_words G 0 _ _
  | succ m ih =>
    cases l with
    | nil => exact nil_mem_words G _ _ _
    | cons c cs =>
      cases k with
      | zero => simp [words] at hl
      | succ k =>
        obtain ⟨hc,hbc,hcs⟩ := (cons_mem_words G).mp hl
        exact (cons_mem_words G).mpr ⟨hc,hbc,ih hcs (by simp at hm; omega)⟩

namespace Cycle5Frame
variable {G} (T : Cycle5Frame G)

/-- Branch caps at the root cycle edge (r,r+1). -/
def cap (r i : Fin 5) : ℕ :=
  if i=r ∨ i=r+1 then 3 else if i=r-1 ∨ i=r+2 then 2 else 1

def tagBranch (r i : Fin 5) : Finset (Sum (Fin 5) (Fin 5×List V)) :=
  (words G (cap r i) (T.C i) (T.X i)).image (fun l=>Sum.inr (i,l))

def rootTags (r : Fin 5) : Finset (Sum (Fin 5) (Fin 5×List V)) :=
  (univ.image Sum.inl) ∪ (univ.biUnion (T.tagBranch r))

def edge : Sum (Fin 5) (Fin 5×List V)→Sym2 V
  | .inl i=>s(T.C i,T.C (i+1))
  | .inr (i,l)=>terminal (T.C i) (T.X i) l

def tip (p : Fin 5×List V) : V := (tipPair (T.C p.1) (T.X p.1) p.2).2
def prev (p : Fin 5×List V) : V := (tipPair (T.C p.1) (T.X p.1) p.2).1
def ext (_T : Cycle5Frame G) (p : Fin 5×List V) (x : V) : Fin 5×List V := (p.1,p.2++[x])
def valid (k : ℕ) (p : Fin 5×List V) : Prop := p.2∈words G k (T.C p.1) (T.X p.1)

theorem tagIn {r : Fin 5} {p : Fin 5×List V} (hp : T.valid (cap r p.1) p) :
    Sum.inr p∈T.rootTags r := by
  exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨p.1,mem_univ _,mem_image.mpr ⟨p.2,hp,by cases p; rfl⟩⟩))

theorem cycleTagIn (r i : Fin 5) : Sum.inl i∈T.rootTags r :=
  mem_union.mpr (Or.inl (mem_image.mpr ⟨i,mem_univ _,rfl⟩))

theorem rootTags_card (hc : CubicOnSupport G) (r : Fin 5) :
    (T.rootTags r).card=52 := by
  classical
  have hdis : ((univ : Finset (Fin 5)):Set (Fin 5)).PairwiseDisjoint (T.tagBranch r) := by
    intro i hi j hj hij
    change Disjoint (T.tagBranch r i) (T.tagBranch r j)
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
    obtain ⟨m,hm,he⟩ := mem_image.mp hz'
    have hh := Sum.inr.inj he
    exact hij (congrArg Prod.fst hh).symm
  have hd : Disjoint ((univ : Finset (Fin 5)).image Sum.inl)
    ((univ : Finset (Fin 5)).biUnion (T.tagBranch r)) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hz'
    obtain ⟨l,_,he⟩ := mem_image.mp hj
    cases he
  have hh : ∀ i∈(univ : Finset (Fin 5)),(T.tagBranch r i).card=binaryBound (cap r i) := by
    intro i _
    rw [tagBranch,card_image_of_injective _ (fun a b h=>congrArg Prod.snd (Sum.inr.inj h)),
      words_card_eq G hc _ _ _ (T.CX i)]
  rw [rootTags,card_union_of_disjoint hd,card_image_of_injective _ Sum.inl_injective,
    card_biUnion hdis,sum_congr rfl hh]
  exact (by decide +kernel : ∀ r : Fin 5,(univ : Finset (Fin 5)).card+
    (∑ i : Fin 5,binaryBound (cap r i))=52) r

/-- Every edge in a root branch cone is represented by its tagged
nonbacktracking words. -/
theorem branch_cover (r i : Fin 5) :
    cone G (cap r i) (T.C i) (T.X i)⊆(T.rootTags r).image T.edge := by
  intro e he
  rw [←words_image_terminal G] at he
  obtain ⟨l,hl,rfl⟩ := mem_image.mp he
  exact mem_image.mpr ⟨Sum.inr (i,l),T.tagIn hl,rfl⟩

theorem cycle_cover (r i : Fin 5) : s(T.C i,T.C (i+1))∈(T.rootTags r).image T.edge :=
  mem_image.mpr ⟨Sum.inl i,T.cycleTagIn r i,rfl⟩

/-- Exact cover of the FK metric ball by the 52 tokens.
This is the previous certified C5 cone expansion with its individual
branch terms preserved instead of discarding their identities. -/
theorem root_ball_cover (hc : CubicOnSupport G) (r : Fin 5) :
    ball G 4 (T.C r) (T.C (r+1))⊆(T.rootTags r).image T.edge := by
  let v := fun i : Fin 5=>T.C (r+i)
  let o := fun i : Fin 5=>T.X (r+i)
  let Cover := (T.rootTags r).image T.edge
  have hV : Function.Injective v := fun _ _ h =>add_left_cancel (T.C.injective h)
  have hAdj : ∀ i : Fin 5,G.Adj (v i) (v (i+1)) := by
    intro i
    change G.Adj (T.C (r+i)) (T.C (r+(i+1)))
    simpa only [add_assoc] using T.adj (r+i)
  have hN : ∀ i : Fin 5,G.neighborFinset (v i)={v (i-1),v (i+1),o i} := by
    intro i
    change G.neighborFinset (T.C (r+i))={T.C (r+(i-1)),T.C (r+(i+1)),T.X (r+i)}
    have he1 := (by decide : ∀ r i : Fin 5,r+i-1=r+(i-1)) r i
    have he2 := (by decide : ∀ r i : Fin 5,r+i+1=r+(i+1)) r i
    simpa only [he1,he2] using T.nbr (r+i)
  have hO : ∀ i,G.Adj (v i) (o i) := fun i=>T.CX (r+i)
  have hNe : ∀ i,o i≠v (i-1) ∧ o i≠v (i+1) := by
    intro i
    have h1 : v (i-1)≠v (i+1) := fun h=>(by decide : ∀ i : Fin 5,i-1≠i+1) i (hV h)
    have hcard : (G.neighborFinset (v i)).card=3 := hc _ _ (hO i).symm
    rw [hN] at hcard
    constructor <;> intro h <;> simp [h,h1,h1.symm] at hcard
  -- Root-specific cone terms.
  have hn0 : G.neighborFinset (v 0)={v 4,v 1,o 0} := hN 0
  have hn0' : G.neighborFinset (v 0)={v 1,v 4,o 0} := by
    rw [hn0]; ext z; simp only [mem_insert,mem_singleton]; tauto
  have hf0 := cone_split G (v 4) (v 0) (v 1) (o 0) hn0
    (fun h=>(by decide : (4:Fin 5)≠1) (hV h)) (hNe 0).1.symm
  have hr0 := cone_split G (v 1) (v 0) (v 4) (o 0) hn0'
    (fun h=>(by decide : (1:Fin 5)≠4) (hV h)) (hNe 0).2.symm
  have he0 : s(v 0,v 1)∈Cover := by
    change s(T.C (r+0),T.C (r+1))∈(T.rootTags r).image T.edge
    have he := (by decide : ∀ r : Fin 5,(r+0)+1=r+1) r
    simpa only [he] using T.cycle_cover r (r+0)
  have he0' : s(v 1,v 0)∈Cover := by rw [Sym2.eq_swap]; exact he0
  have hsub0 : cone G 3 (v 0) (o 0)⊆Cover := by
    change cone G 3 (T.C (r+0)) (T.X (r+0))⊆(T.rootTags r).image T.edge
    have he := (by decide : ∀ r : Fin 5,cap r (r+0)=3) r
    simpa only [he] using T.branch_cover r (r+0)
  have hn1 : G.neighborFinset (v 1)={v 0,v 2,o 1} := hN 1
  have hn1' : G.neighborFinset (v 1)={v 2,v 0,o 1} := by
    rw [hn1]; ext z; simp only [mem_insert,mem_singleton]; tauto
  have hf1 := cone_split G (v 0) (v 1) (v 2) (o 1) hn1
    (fun h=>(by decide : (0:Fin 5)≠2) (hV h)) (hNe 1).1.symm
  have hr1 := cone_split G (v 2) (v 1) (v 0) (o 1) hn1'
    (fun h=>(by decide : (2:Fin 5)≠0) (hV h)) (hNe 1).2.symm
  have he1 : s(v 1,v 2)∈Cover := by
    change s(T.C (r+1),T.C (r+2))∈(T.rootTags r).image T.edge
    have he := (by decide : ∀ r : Fin 5,(r+1)+1=r+2) r
    simpa only [he] using T.cycle_cover r (r+1)
  have he1' : s(v 2,v 1)∈Cover := by rw [Sym2.eq_swap]; exact he1
  have hsub1 : cone G 3 (v 1) (o 1)⊆Cover := by
    change cone G 3 (T.C (r+1)) (T.X (r+1))⊆(T.rootTags r).image T.edge
    have he := (by decide : ∀ r : Fin 5,cap r (r+1)=3) r
    simpa only [he] using T.branch_cover r (r+1)
  have hn2 : G.neighborFinset (v 2)={v 1,v 3,o 2} := hN 2
  have hn2' : G.neighborFinset (v 2)={v 3,v 1,o 2} := by
    rw [hn2]; ext z; simp only [mem_insert,mem_singleton]; tauto
  have hf2 := cone_split G (v 1) (v 2) (v 3) (o 2) hn2
    (fun h=>(by decide : (1:Fin 5)≠3) (hV h)) (hNe 2).1.symm
  have hr2 := cone_split G (v 3) (v 2) (v 1) (o 2) hn2'
    (fun h=>(by decide : (3:Fin 5)≠1) (hV h)) (hNe 2).2.symm
  have he2 : s(v 2,v 3)∈Cover := by
    change s(T.C (r+2),T.C (r+3))∈(T.rootTags r).image T.edge
    have he := (by decide : ∀ r : Fin 5,(r+2)+1=r+3) r
    simpa only [he] using T.cycle_cover r (r+2)
  have he2' : s(v 3,v 2)∈Cover := by rw [Sym2.eq_swap]; exact he2
  have hsub2 : cone G 2 (v 2) (o 2)⊆Cover := by
    change cone G 2 (T.C (r+2)) (T.X (r+2))⊆(T.rootTags r).image T.edge
    have he := (by decide : ∀ r : Fin 5,cap r (r+2)=2) r
    simpa only [he] using T.branch_cover r (r+2)
  have hn3 : G.neighborFinset (v 3)={v 2,v 4,o 3} := hN 3
  have hn3' : G.neighborFinset (v 3)={v 4,v 2,o 3} := by
    rw [hn3]; ext z; simp only [mem_insert,mem_singleton]; tauto
  have hf3 := cone_split G (v 2) (v 3) (v 4) (o 3) hn3
    (fun h=>(by decide : (2:Fin 5)≠4) (hV h)) (hNe 3).1.symm
  have hr3 := cone_split G (v 4) (v 3) (v 2) (o 3) hn3'
    (fun h=>(by decide : (4:Fin 5)≠2) (hV h)) (hNe 3).2.symm
  have he3 : s(v 3,v 4)∈Cover := by
    change s(T.C (r+3),T.C (r+4))∈(T.rootTags r).image T.edge
    have he := (by decide : ∀ r : Fin 5,(r+3)+1=r+4) r
    simpa only [he] using T.cycle_cover r (r+3)
  have he3' : s(v 4,v 3)∈Cover := by rw [Sym2.eq_swap]; exact he3
  have hsub3 : cone G 1 (v 3) (o 3)⊆Cover := by
    change cone G 1 (T.C (r+3)) (T.X (r+3))⊆(T.rootTags r).image T.edge
    have he := (by decide : ∀ r : Fin 5,cap r (r+3)=1) r
    simpa only [he] using T.branch_cover r (r+3)
  have hn4 : G.neighborFinset (v 4)={v 3,v 0,o 4} := hN 4
  have hn4' : G.neighborFinset (v 4)={v 0,v 3,o 4} := by
    rw [hn4]; ext z; simp only [mem_insert,mem_singleton]; tauto
  have hf4 := cone_split G (v 3) (v 4) (v 0) (o 4) hn4
    (fun h=>(by decide : (3:Fin 5)≠0) (hV h)) (hNe 4).1.symm
  have hr4 := cone_split G (v 0) (v 4) (v 3) (o 4) hn4'
    (fun h=>(by decide : (0:Fin 5)≠3) (hV h)) (hNe 4).2.symm
  have he4 : s(v 4,v 0)∈Cover := by
    change s(T.C (r+4),T.C (r+0))∈(T.rootTags r).image T.edge
    have he := (by decide : ∀ r : Fin 5,(r+4)+1=r+0) r
    simpa only [he] using T.cycle_cover r (r+4)
  have he4' : s(v 0,v 4)∈Cover := by rw [Sym2.eq_swap]; exact he4
  have hsub4 : cone G 2 (v 4) (o 4)⊆Cover := by
    change cone G 2 (T.C (r+4)) (T.X (r+4))⊆(T.rootTags r).image T.edge
    have he := (by decide : ∀ r : Fin 5,cap r (r+4)=2) r
    simpa only [he] using T.branch_cover r (r+4)
  have hc0 : v 0=T.C r := by simp [v]
  have hc1 : v 1=T.C (r+1) := rfl
  rw [←hc0,←hc1]
  change ball G 4 (v 0) (v 1)⊆Cover
  intro e he
  simp only [ball,hr0,hf1,hf2,hr2,hf3,hr3,hf4,hr4,cone_zero,mem_union,mem_insert,mem_singleton,or_assoc] at he
  rcases he with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17
  · exact h0.symm ▸ he0
  · exact h1.symm ▸ he1
  · exact h2.symm ▸ he2
  · exact h3.symm ▸ he3
  · exact h4.symm ▸ he4
  · exact h5.symm ▸ hsub4 (root_mem_cone G 2 _ _)
  · exact hsub3 (cone_mono G (by decide : 1≤1) _ _ h6)
  · exact hsub2 (cone_mono G (by decide : 2≤2) _ _ h7)
  · exact hsub1 (cone_mono G (by decide : 3≤3) _ _ h8)
  · exact h9.symm ▸ he0'
  · exact h10.symm ▸ he4'
  · exact h11.symm ▸ he3'
  · exact h12.symm ▸ he2'
  · exact h13.symm ▸ he1'
  · exact h14.symm ▸ hsub2 (root_mem_cone G 2 _ _)
  · exact hsub3 (cone_mono G (by decide : 1≤1) _ _ h15)
  · exact hsub4 (cone_mono G (by decide : 2≤2) _ _ h16)
  · exact hsub0 (cone_mono G (by decide : 3≤3) _ _ h17)

/-- The 52-token cover has only one possible collision pair when
there are 51 actual covered edges. -/
theorem root_collision_unique (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=51) (r : Fin 5)
    {p q s t : Sum (Fin 5) (Fin 5×List V)}
    (hp : p∈T.rootTags r) (hq : q∈T.rootTags r) (hs : s∈T.rootTags r) (ht : t∈T.rootTags r)
    (hpq : p≠q) (hst : s≠t) (h1 : T.edge p=T.edge q) (h2 : T.edge s=T.edge t) :
    (s=p ∧ t=q) ∨ (s=q ∧ t=p) := by
  apply unique_collision_pair (T.rootTags r) T.edge _ hp hq hs ht hpq hst h1 h2
  have hsub := (edge_subset_ball_four G hf _ _ (T.adj r)).trans (T.root_ball_cover hc r)
  have hh := card_le_card hsub
  rw [hm] at hh
  rw [T.rootTags_card hc]
  omega

theorem two_collision_values (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=51) (r : Fin 5)
    {p q s t : Sum (Fin 5) (Fin 5×List V)}
    (hp : p∈T.rootTags r) (hq : q∈T.rootTags r) (hs : s∈T.rootTags r) (ht : t∈T.rootTags r)
    (hpq : p≠q) (hst : s≠t) (h1 : T.edge p=T.edge q) (h2 : T.edge s=T.edge t)
    (hne : T.edge p≠T.edge s) : False := by
  rcases T.root_collision_unique hc hf hm r hp hq hs ht hpq hst h1 h2 with h|h
  · exact hne (congrArg T.edge h.1).symm
  · exact hne (h1.trans (congrArg T.edge h.1).symm)

theorem branch_edge {p : Fin 5×List V} :
    T.edge (.inr p)=s(T.prev p,T.tip p) := rfl
theorem ext_edge {p : Fin 5×List V} {x : V} :
    T.edge (.inr (T.ext p x))=s(T.tip p,x) := terminal_append _ _ _ _
theorem ext_tip {p : Fin 5×List V} {x : V} : T.tip (T.ext p x)=x := by
  exact congrArg Prod.snd (tipPair_append _ _ _ _)

theorem tip_adjacent {p : Fin 5×List V} {k : ℕ} (hp : T.valid k p) :
    G.Adj (T.prev p) (T.tip p) := tip_adj G (T.CX p.1) hp

theorem extension_valid {p : Fin 5×List V} {k : ℕ} {x : V} (hp : T.valid k p)
    (hx : G.Adj (T.tip p) x) (hn : x≠T.prev p) : T.valid (k+1) (T.ext p x) :=
  append_mem_words G hp hx hn

theorem ext_injective {p q : Fin 5×List V} {x y : V} (h : T.ext p x=T.ext q y) : p=q := by
  apply Prod.ext
  · have hh : (T.ext p x).1=(T.ext q y).1 := congrArg Prod.fst h
    exact hh
  · have hh : p.2++[x]=q.2++[y] := congrArg Prod.snd h
    have hr := congrArg List.reverse hh
    simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at hr
    have htail := (List.cons.inj hr).2
    simpa using congrArg List.reverse htail

theorem root_choices : ∀ i j : Fin 5,∃ r : Fin 5,cap r i=3 ∧ 2≤cap r j := by decide +kernel

theorem ext_tagIn {r : Fin 5} {p : Fin 5×List V} {x : V} {k : ℕ}
    (hp : T.valid k p) (hcap : p.2.length+1≤cap r p.1)
    (hx : G.Adj (T.tip p) x) (hne : x≠T.prev p) :
    Sum.inr (T.ext p x)∈T.rootTags r := by
  apply T.tagIn (p:=T.ext p x)
  exact words_to_length G (T.extension_valid hp hx hne) (by simpa [ext] using hcap)

/-- Distinct branch words with a common tip and both extendable in
one root cannot occur: the original/extension or crossed-extension
pairs spend two distinct collision values. -/
theorem equal_tip_no_two_extensions (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=51) (r : Fin 5) {p q : Fin 5×List V} {k l : ℕ}
    (hp : T.valid k p) (hq : T.valid l q) (he : T.tip p=T.tip q)
    (hpq : p≠q) (hpCap : p.2.length+1≤cap r p.1) (hqCap : q.2.length+1≤cap r q.1) : False := by
  have hpt := T.tip_adjacent hp
  have hqt := T.tip_adjacent hq
  have htagp := T.tagIn (r:=r) (p:=p) (words_to_length G hp (by omega))
  have htagq := T.tagIn (r:=r) (p:=q) (words_to_length G hq (by omega))
  by_cases hprev : T.prev p=T.prev q
  · let S := (G.neighborFinset (T.tip p)).erase (T.prev p)
    have hmem : T.prev p∈G.neighborFinset (T.tip p) := (G.mem_neighborFinset _ _).mpr hpt.symm
    have hS : S.card=2 := by dsimp [S]; rw [card_erase_of_mem hmem,hc _ _ hpt]
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<S.card)
    obtain ⟨hxprev,hxadj⟩ := mem_erase.mp hx
    have hx' := (G.mem_neighborFinset _ _).mp hxadj
    have hxq : G.Adj (T.tip q) x := by rw [←he]; exact hx'
    have hxprevq : x≠T.prev q := by rw [←hprev]; exact hxprev
    have ht1 := T.ext_tagIn hp hpCap hx' hxprev
    have ht2 := T.ext_tagIn hq hqCap hxq hxprevq
    have h1 : T.edge (.inr p)=T.edge (.inr q) := by rw [T.branch_edge,T.branch_edge,he,hprev]
    have h2 : T.edge (.inr (T.ext p x))=T.edge (.inr (T.ext q x)) := by rw [T.ext_edge,T.ext_edge,he]
    have hn : T.edge (.inr p)≠T.edge (.inr (T.ext p x)) := by
      intro h
      rw [T.branch_edge,T.ext_edge,Sym2.eq_iff] at h
      rcases h with ⟨h,_⟩|⟨h,_⟩
      · exact hpt.ne h
      · exact hxprev h.symm
    exact T.two_collision_values hc hf hm r htagp htagq ht1 ht2
      (fun h=>hpq (Sum.inr.inj h)) (fun h=>hpq (T.ext_injective (Sum.inr.inj h))) h1 h2 hn
  · have hp' : G.Adj (T.tip p) (T.prev q) := by rw [he]; exact hqt.symm
    have hq' : G.Adj (T.tip q) (T.prev p) := by rw [←he]; exact hpt.symm
    have ht1 := T.ext_tagIn hp hpCap hp' (Ne.symm hprev)
    have ht2 := T.ext_tagIn hq hqCap hq' hprev
    have h1 : T.edge (.inr (T.ext p (T.prev q)))=T.edge (.inr q) := by
      rw [T.ext_edge,T.branch_edge,he]
      exact Sym2.eq_swap
    have h2 : T.edge (.inr (T.ext q (T.prev p)))=T.edge (.inr p) := by
      rw [T.ext_edge,T.branch_edge,←he]
      exact Sym2.eq_swap
    have hne1 : (Sum.inr (T.ext p (T.prev q)):Sum (Fin 5) (Fin 5×List V))≠Sum.inr q := by
      intro h
      have hh := congrArg T.tip (Sum.inr.inj h)
      rw [T.ext_tip] at hh
      exact hqt.ne hh
    have hne2 : (Sum.inr (T.ext q (T.prev p)):Sum (Fin 5) (Fin 5×List V))≠Sum.inr p := by
      intro h
      have hh := congrArg T.tip (Sum.inr.inj h)
      rw [T.ext_tip] at hh
      exact hpt.ne hh
    have hn : T.edge (.inr (T.ext p (T.prev q)))≠T.edge (.inr (T.ext q (T.prev p))) := by
      intro h
      rw [T.ext_edge,T.ext_edge,he,Sym2.eq_iff] at h
      rcases h with ⟨_,h⟩|⟨h,_⟩
      · exact hprev h.symm
      · exact hpt.ne (h.symm.trans he.symm)
    exact T.two_collision_values hc hf hm r ht1 htagq ht2 htagp hne1 hne2 h1 h2 hn

/-- Any branch tip of length at most one is different from the tip
of every other word of length at most two. -/
theorem short_tip_unique (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=51) {p q : Fin 5×List V}
    (hp : T.valid 2 p) (hq : T.valid 1 q) (he : T.tip p=T.tip q) : p=q := by
  by_contra hn
  obtain ⟨r,hpCap,hqCap⟩ := root_choices p.1 q.1
  have hpLen := words_length_le G hp
  have hqLen := words_length_le G hq
  exact T.equal_tip_no_two_extensions hc hf hm r hp hq he hn (by omega) (by omega)

/-- The base tags are precisely cycle edges and branch stems. -/
def baseTag : Sum (Fin 5) (Fin 5×List V)→Prop
  | .inl _=>True
  | .inr p=>p.2=[]

theorem incident_base_tag (r i : Fin 5) {x : V} (h : G.Adj (T.C i) x) :
    ∃ t∈T.rootTags r,baseTag t ∧ T.edge t=s(T.C i,x) := by
  have hh := (G.mem_neighborFinset _ _).mpr h
  rw [T.nbr,mem_insert,mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl|rfl
  · refine ⟨Sum.inl (i-1),T.cycleTagIn r _,trivial,?_⟩
    change s(T.C (i-1),T.C (i-1+1))=s(T.C i,T.C (i-1))
    rw [(by decide : ∀ i : Fin 5,i-1+1=i) i]
    exact Sym2.eq_swap
  · exact ⟨Sum.inl i,T.cycleTagIn r _,trivial,rfl⟩
  · exact ⟨Sum.inr (i,[]),T.tagIn (nil_mem_words G _ _ _),rfl,rfl⟩

/-- No branch tip of length at most two can be a cycle vertex. At
such a vertex the two unused incident edges already have base tags,
so extending the tip by both of those edges spends two collisions. -/
theorem tip_outside_cycle (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=51) {p : Fin 5×List V} (hp : T.valid 2 p)
    (i : Fin 5) : T.tip p≠T.C i := by
  intro he
  have hpt := T.tip_adjacent hp
  let S := (G.neighborFinset (T.tip p)).erase (T.prev p)
  have hmem : T.prev p∈G.neighborFinset (T.tip p) := (G.mem_neighborFinset _ _).mpr hpt.symm
  have hS : S.card=2 := by dsimp [S]; rw [card_erase_of_mem hmem,hc _ _ hpt]
  obtain ⟨x,y,hxy,hS'⟩ := card_eq_two.mp hS
  have hx : x∈S := by rw [hS']; simp
  have hy : y∈S := by rw [hS']; simp
  obtain ⟨hxprev,hxadj⟩ := mem_erase.mp hx
  obtain ⟨hyprev,hyadj⟩ := mem_erase.mp hy
  have hx' := (G.mem_neighborFinset _ _).mp hxadj
  have hy' := (G.mem_neighborFinset _ _).mp hyadj
  let r := p.1
  have hcap : p.2.length+1≤cap r p.1 := by
    have hh := words_length_le G hp
    simp [r,cap]
    omega
  have ht1 := T.ext_tagIn hp hcap hx' hxprev
  have ht2 := T.ext_tagIn hp hcap hy' hyprev
  obtain ⟨q,hq,hqbase,hqe⟩ := T.incident_base_tag r i (x:=x) (by rwa [←he])
  obtain ⟨s,hs,hsbase,hse⟩ := T.incident_base_tag r i (x:=y) (by rwa [←he])
  have hn1 : (Sum.inr (T.ext p x):Sum (Fin 5) (Fin 5×List V))≠q := by
    intro h
    subst q
    change p.2++[x]=[] at hqbase
    simp at hqbase
  have hn2 : (Sum.inr (T.ext p y):Sum (Fin 5) (Fin 5×List V))≠s := by
    intro h
    subst s
    change p.2++[y]=[] at hsbase
    simp at hsbase
  have h1 : T.edge (.inr (T.ext p x))=T.edge q := by rw [T.ext_edge,he,hqe]
  have h2 : T.edge (.inr (T.ext p y))=T.edge s := by rw [T.ext_edge,he,hse]
  have hn : T.edge (.inr (T.ext p x))≠T.edge (.inr (T.ext p y)) := by
    intro h
    rw [T.ext_edge,T.ext_edge,Sym2.eq_iff] at h
    rcases h with ⟨_,h⟩|⟨h,_⟩
    · exact hxy h
    · exact hy'.ne h
  exact T.two_collision_values hc hf hm r ht1 hq ht2 hs hn1 hn2 h1 h2 hn

/-- All branch words of bounded extension length, with branch tags
kept distinct even when an actual graph vertex coincides. -/
def branchSet (k : ℕ) : Finset (Fin 5×List V) :=
  univ.biUnion fun i=>(words G k (T.C i) (T.X i)).image (fun l=>(i,l))
def shortSet := T.branchSet 1
def longSet := T.branchSet 2 \ T.shortSet

theorem mem_branchSet {k : ℕ} {p : Fin 5×List V} : p∈T.branchSet k ↔ T.valid k p := by
  rcases p with ⟨i,l⟩
  simp [branchSet,valid]

theorem branchSet_card (hc : CubicOnSupport G) (k : ℕ) :
    (T.branchSet k).card=5*binaryBound k := by
  classical
  have hdis : ((univ : Finset (Fin 5)):Set (Fin 5)).PairwiseDisjoint
      (fun i=>(words G k (T.C i) (T.X i)).image (fun l=>(i,l))) := by
    intro i _ j _ hij
    change Disjoint ((words G k (T.C i) (T.X i)).image (fun l=>(i,l)))
      ((words G k (T.C j) (T.X j)).image (fun l=>(j,l)))
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hp
    obtain ⟨m,hm,h⟩ := mem_image.mp hp'
    exact hij (congrArg Prod.fst h).symm
  have hh : ∀ i∈(univ : Finset (Fin 5)), ((words G k (T.C i) (T.X i)).image
      (fun l=>(i,l))).card=binaryBound k := by
    intro i _
    rw [card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h),
      words_card_eq G hc k _ _ (T.CX i)]
  rw [branchSet,card_biUnion hdis,sum_congr rfl hh,sum_const,nsmul_eq_mul]
  simp

theorem short_card (hc : CubicOnSupport G) : T.shortSet.card=15 := by
  rw [shortSet,T.branchSet_card hc]
  decide

theorem short_subset : T.shortSet⊆T.branchSet 2 := by
  intro p hp
  exact T.mem_branchSet.mpr (words_mono G 1 _ _ (T.mem_branchSet.mp hp))

theorem long_card (hc : CubicOnSupport G) : T.longSet.card=20 := by
  rw [longSet,card_sdiff_of_subset T.short_subset,T.branchSet_card hc,T.short_card hc]
  decide

theorem long_info {p : Fin 5×List V} (hp : p∈T.longSet) :
    T.valid 2 p ∧ p.2.length=2 := by
  obtain ⟨hp2,hp1⟩ := mem_sdiff.mp hp
  have hv := T.mem_branchSet.mp hp2
  have hle := words_length_le G hv
  refine ⟨hv,?_⟩
  by_contra hn
  exact hp1 (T.mem_branchSet.mpr (words_to_length G hv (by omega)))

theorem short_tip_injective (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=51) : Set.InjOn T.tip (T.shortSet:Set (Fin 5×List V)) := by
  intro p hp q hq he
  exact T.short_tip_unique hc hf hm (T.mem_branchSet.mp (T.short_subset hp)) (T.mem_branchSet.mp hq) he

/-- There are exactly twenty early vertices (cycle and short tips),
all disjoint from the tips of the twenty long words. -/
theorem long_tip_image_card (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=51) :
    (T.longSet.image T.tip).card≤14 := by
  let C := univ.image T.C
  let A := T.shortSet.image T.tip
  let B := T.longSet.image T.tip
  have hC : C.card=5 := by rw [card_image_of_injective _ T.C.injective]; decide
  have hA : A.card=15 := by rw [card_image_iff.mpr (T.short_tip_injective hc hf hm),T.short_card hc]
  have hdis1 : Disjoint C A := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨p,hp,he⟩ := mem_image.mp hv'
    exact T.tip_outside_cycle hc hf hm (T.mem_branchSet.mp (T.short_subset hp)) i he
  have hdis2 : Disjoint (C∪A) B := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv'
    rcases mem_union.mp hv with hv|hv
    · obtain ⟨i,_,he⟩ := mem_image.mp hv
      exact T.tip_outside_cycle hc hf hm (T.long_info hp).1 i he.symm
    · obtain ⟨q,hq,he⟩ := mem_image.mp hv
      have h := T.short_tip_unique hc hf hm (T.long_info hp).1 (T.mem_branchSet.mp hq) he.symm
      exact (mem_sdiff.mp hp).2 (h.symm ▸ hq)
  have hsub : C∪A∪B⊆active G := by
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · rcases mem_union.mp hv with hv|hv
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hv
        exact adj_active G (T.CX i).symm
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
        exact adj_active G (T.tip_adjacent (T.mem_branchSet.mp hp))
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      exact adj_active G (T.tip_adjacent (T.long_info hp).1)
  have hh := card_le_card hsub
  rw [card_union_of_disjoint hdis2,card_union_of_disjoint hdis1,hC,hA] at hh
  have hactive := active_degree_sum G hc
  change B.card≤14
  omega

/-- The predecessors of distinct long words with equal tips must
differ: they are themselves short-word tips, and short tips are
injective. -/
theorem long_previous_ne (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=51) {p q : Fin 5×List V}
    (hp : p∈T.longSet) (hq : q∈T.longSet) (hne : p≠q)
    (he : T.tip p=T.tip q) : T.prev p≠T.prev q := by
  intro hprev
  obtain ⟨hpv,hpl⟩ := T.long_info hp
  obtain ⟨hqv,hql⟩ := T.long_info hq
  rcases p with ⟨i,pl⟩
  rcases q with ⟨j,ql⟩
  cases pl with
  | nil => simp at hpl
  | cons a pl =>
    cases pl with
    | nil => simp at hpl
    | cons b pl =>
      cases pl with
      | cons c cs => simp at hpl
      | nil =>
        cases ql with
        | nil => simp at hql
        | cons a' ql =>
          cases ql with
          | nil => simp at hql
          | cons b' ql =>
            cases ql with
            | cons c' cs' => simp at hql
            | nil =>
              have hp' := (cons_mem_words G).mp hpv
              have hq' := (cons_mem_words G).mp hqv
              have hps : T.valid 1 (i,[a]) := (cons_mem_words G).mpr ⟨hp'.1,hp'.2.1,nil_mem_words G _ _ _⟩
              have hqs : T.valid 1 (j,[a']) := (cons_mem_words G).mpr ⟨hq'.1,hq'.2.1,nil_mem_words G _ _ _⟩
              have hh : T.tip (i,[a])=T.tip (j,[a']) := hprev
              have hps2 : T.valid 2 (i,[a]) := words_to_length G hps (by simp)
              have hh' := T.short_tip_unique hc hf hm hps2 hqs hh
              have hij : i=j := congrArg Prod.fst hh'
              have haa := congrArg Prod.snd hh'
              have hbb : b=b' := he
              have haa' : a=a' := (List.cons.inj haa).1
              exact hne (Prod.ext hij (by simp [haa',hbb]))

/-- Every nonrepresentative long word creates one unique root
collision by cross-extending it to the representative's predecessor. -/
theorem no_five_cycle_51 (T : Cycle5Frame G) (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=51) : False := by
  classical
  let I := T.longSet.image T.tip
  have hI : I.card≤14 := T.long_tip_image_card hc hf hm
  have hex : ∀ v : V,∃ p : Fin 5×List V,v∈I→p∈T.longSet ∧ T.tip p=v := by
    intro v
    by_cases hv : v∈I
    · obtain ⟨p,hp,hpv⟩ := mem_image.mp hv
      exact ⟨p,fun _=>⟨hp,hpv⟩⟩
    · exact ⟨(0,[]),fun hh=>(hv hh).elim⟩
  choose rep hrep using hex
  let R := T.longSet.filter fun p=>rep (T.tip p)=p
  let N := T.longSet \ R
  have hR : R=I.image rep := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp0,he⟩ := mem_filter.mp hp
      exact mem_image.mpr ⟨T.tip p,mem_image.mpr ⟨p,hp0,rfl⟩,he⟩
    · intro hp
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
      obtain ⟨h1,h2⟩ := hrep v hv
      exact mem_filter.mpr ⟨h1,by rw [h2]⟩
  have hRcard : R.card=I.card := by
    rw [hR]
    apply card_image_iff.mpr
    intro v hv w hw h
    exact ((hrep v hv).2.symm.trans (congrArg T.tip h)).trans (hrep w hw).2
  have hN : N.card≥6 := by
    dsimp [N]
    rw [card_sdiff_of_subset (filter_subset _ _),T.long_card hc,hRcard]
    omega
  have hchoose : ∀ p : Fin 5×List V,∃ r : Fin 5,p∈N →
      cap r p.1=3 ∧ 2≤cap r (rep (T.tip p)).1 := by
    intro p
    obtain ⟨r,h1,h2⟩ := root_choices p.1 (rep (T.tip p)).1
    exact ⟨r,fun _=>⟨h1,h2⟩⟩
  choose root hroot using hchoose
  let extension := fun p=>T.ext p (T.prev (rep (T.tip p)))
  have hcollision : ∀ p∈N,
      Sum.inr (extension p)∈T.rootTags (root p) ∧
      Sum.inr (rep (T.tip p))∈T.rootTags (root p) ∧
      (Sum.inr (extension p):Sum (Fin 5) (Fin 5×List V))≠Sum.inr (rep (T.tip p)) ∧
      T.edge (.inr (extension p))=T.edge (.inr (rep (T.tip p))) := by
    intro p hp
    obtain ⟨hp0,hpR⟩ := mem_sdiff.mp hp
    let q := rep (T.tip p)
    have hne : p≠q := by intro h; exact hpR (mem_filter.mpr ⟨hp0,h.symm⟩)
    have hq := hrep (T.tip p) (mem_image.mpr ⟨p,hp0,rfl⟩)
    have hpv := T.long_info hp0
    have hqv := T.long_info hq.1
    have hprev := T.long_previous_ne hc hf hm hp0 hq.1 hne hq.2.symm
    have hadj : G.Adj (T.tip p) (T.prev q) := by rw [←hq.2]; exact (T.tip_adjacent hqv.1).symm
    have h1 := T.ext_tagIn hpv.1 (r:=root p) (by rw [(hroot p hp).1,hpv.2]) hadj (Ne.symm hprev)
    have h2 := T.tagIn (r:=root p) (p:=q) (words_to_length G hqv.1 (by rw [hqv.2]; exact (hroot p hp).2))
    have h3 : (Sum.inr (extension p):Sum (Fin 5) (Fin 5×List V))≠Sum.inr q := by
      intro h
      have hh := congrArg List.length (congrArg Prod.snd (Sum.inr.inj h))
      have hqLen : q.2.length=2 := hqv.2
      simp [extension,ext,hpv.2,hqLen] at hh
    have h4 : T.edge (.inr (extension p))=T.edge (.inr q) := by
      change T.edge (.inr (T.ext p (T.prev q)))=T.edge (.inr q)
      rw [T.ext_edge,T.branch_edge,←hq.2]
      exact Sym2.eq_swap
    exact ⟨h1,h2,h3,h4⟩
  have hinj : Set.InjOn root (N:Set (Fin 5×List V)) := by
    intro p hp q hq he
    have hp' := hcollision p hp
    have hq' := hcollision q hq
    rw [←he] at hq'
    rcases T.root_collision_unique hc hf hm (root p) hp'.1 hp'.2.1 hq'.1 hq'.2.1
      hp'.2.2.1 hq'.2.2.1 hp'.2.2.2 hq'.2.2.2 with h|h
    · exact (T.ext_injective (Sum.inr.inj h.1)).symm
    · have hh := congrArg List.length (congrArg Prod.snd (Sum.inr.inj h.1))
      have hq0 := (T.long_info (mem_sdiff.mp hq).1).2
      have hrep0 := (T.long_info (hrep (T.tip p) (mem_image.mpr ⟨p,(mem_sdiff.mp hp).1,rfl⟩)).1).2
      simp [extension,ext,hq0,hrep0] at hh
  have hh : (N.image root).card≤(univ : Finset (Fin 5)).card := card_le_card (subset_univ _)
  rw [card_image_iff.mpr hinj] at hh
  norm_num at hh
  omega

end Cycle5Frame

#print axioms Cycle5Frame.rootTags_card
#print axioms Cycle5Frame.root_ball_cover
#print axioms Cycle5Frame.equal_tip_no_two_extensions
#print axioms Cycle5Frame.tip_outside_cycle
#print axioms Cycle5Frame.long_tip_image_card
#print axioms Cycle5Frame.no_five_cycle_51
end Erdos934Subcubic
