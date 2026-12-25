/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleFiveDeficit

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Cycle5Frame
variable (T : Cycle5Frame G)

def children (i : Fin 5) : Finset V := (G.neighborFinset (T.X i)).erase (T.C i)

theorem mem_children {i : Fin 5} {z : V} :
    z∈T.children i ↔ z≠T.C i ∧ G.Adj (T.X i) z := by simp [children]

theorem children_card (hc : CubicOnSupport G) (i : Fin 5) :
    (T.children i).card=2 := by
  unfold children
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr (T.CX i).symm),hc _ _ (T.CX i)]

theorem child_off_cycle (hc : CubicOnSupport G) (hg : GirthFive G)
    {i : Fin 5} {z : V} (hz : z∈T.children i) (j : Fin 5) : z≠T.C j := by
  intro h
  obtain ⟨hn,hadj⟩ := T.mem_children.mp hz
  have hne : i≠j := fun he=>hn (h.trans (congrArg T.C he.symm))
  have hX : G.Adj (T.X i) (T.C j) := h ▸ hadj
  obtain ⟨p,hp,hlen,k,hk⟩ := T.cycle_route hne
  let q := Walk.cons (T.CX i) (Walk.cons hX Walk.nil)
  have hneC : T.C i≠T.C j := fun he=>hne (T.C.injective he)
  have hq : q.IsPath := by simp [q,Walk.isPath_def,(T.CX i).ne,hX.ne,hneC]
  have hlen' : p.length+q.length≤4 := by change p.length+2≤4; omega
  have he := congrArg (fun w : G.Walk (T.C i) (T.C j)=>w.getVert 1)
    (short_paths_unique_g5 G hg hp hq hlen')
  have hq1 : q.getVert 1=T.X i := rfl
  exact T.spoke_not_cycle hc hg i k (hq1.symm.trans (he.symm.trans hk))

theorem child_off_spoke (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G)
    {i : Fin 5} {z : V} (hz : z∈T.children i) (j : Fin 5) : z≠T.X j := by
  intro h
  exact T.no_spoke_edges_48 hc hf hm hg i j (h ▸ (T.mem_children.mp hz).2)

abbrev Shared (V : Type*) := Fin 5×Fin 5×V

def SharedPairs : Finset (Shared V) :=
  univ.filter fun p=>p.1≠p.2.1 ∧ p.2.2∈T.children p.1 ∧ p.2.2∈T.children p.2.1

theorem mem_shared {i j : Fin 5} {z : V} :
    (i,j,z)∈T.SharedPairs ↔ i≠j ∧ z∈T.children i ∧ z∈T.children j := by simp [SharedPairs]

/-- Each oriented pair of parents has two distinct nonbacktracking
continuations at its second parent. -/
structure ReturnPack where
  w0 : Shared V→V
  w1 : Shared V→V
  ha0 : ∀ p∈T.SharedPairs,G.Adj (T.X p.2.1) (w0 p) ∧ w0 p≠p.2.2
  ha1 : ∀ p∈T.SharedPairs,G.Adj (T.X p.2.1) (w1 p) ∧ w1 p≠p.2.2
  hne : ∀ p∈T.SharedPairs,w0 p≠w1 p

theorem return_pack_exists (hc : CubicOnSupport G) : Nonempty (T.ReturnPack) := by
  classical
  have h : ∀ p : Shared V,∃ a b : V,p∈T.SharedPairs →
      (G.Adj (T.X p.2.1) a ∧ a≠p.2.2) ∧ (G.Adj (T.X p.2.1) b ∧ b≠p.2.2) ∧ a≠b := by
    intro p
    rcases p with ⟨i,j,z⟩
    by_cases hp : (i,j,z)∈T.SharedPairs
    · have hz := (T.mem_shared.mp hp).2.2
      have hX := (T.mem_children.mp hz).2
      let S := (G.neighborFinset (T.X j)).erase z
      have hS : S.card=2 := by
        unfold S
        rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hX),hc _ _ (T.CX j)]
      obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hS
      have ha : a∈S := by rw [he]; simp
      have hb : b∈S := by rw [he]; simp
      exact ⟨a,b,fun _=>⟨⟨(G.mem_neighborFinset _ _).mp (mem_erase.mp ha).2,(mem_erase.mp ha).1⟩,
        ⟨(G.mem_neighborFinset _ _).mp (mem_erase.mp hb).2,(mem_erase.mp hb).1⟩,hab⟩⟩
    · exact ⟨T.C i,T.C i,fun h=>(hp h).elim⟩
  choose a b hh using h
  exact ⟨⟨a,b,fun p hp=>(hh p hp).1,fun p hp=>(hh p hp).2.1,fun p hp=>(hh p hp).2.2⟩⟩

def tagDepth : Tag V→ℕ
  | .inl _=>0
  | .inr p=>p.2.length

theorem canonical_child_edge (r j : Fin 5) {z : V} (h : G.Adj (T.X j) z) :
    ∃ t∈T.rootTags r,tagDepth t≤1 ∧ T.edge t=s(T.X j,z) := by
  by_cases he : z=T.C j
  · subst z
    exact ⟨.inr (j,[]),T.tagIn (nil_mem_words G _ _ _),by change 0≤1; decide,Sym2.eq_swap⟩
  · have hv := T.valid_one h he
    have hc : 1≤cap r j := (by decide : ∀ r j : Fin 5,1≤cap r j) r j
    exact ⟨.inr (j,[z]),T.tagIn (words_to_length G hv hc),by change 1≤1; decide,rfl⟩

namespace ReturnPack
variable {T} (F : T.ReturnPack)

abbrev ReturnIndex (V : Type*) := Shared V×Fin 3

def ReturnSet (_F : T.ReturnPack) : Finset (ReturnIndex V) := T.SharedPairs.product univ

def tail (p : Shared V) (k : Fin 3) : List V :=
  if k=0 then [] else if k=1 then [F.w0 p] else [F.w1 p]

def tag (a : ReturnIndex V) : Tag V :=
  .inr (a.1.1,a.1.2.2::T.X a.1.2.1::F.tail a.1 a.2)

def depth (k : Fin 3) : ℕ := if k=0 then 2 else 3

def available (r : Fin 5) (a : ReturnIndex V) : Prop := depth a.2≤cap r a.1.1
instance (r : Fin 5) (a : ReturnIndex V) : Decidable (available r a) :=
  inferInstanceAs (Decidable (depth a.2≤cap r a.1.1))

theorem tag_depth (a : ReturnIndex V) : tagDepth (F.tag a)=depth a.2 := by
  rcases a with ⟨p,k⟩
  fin_cases k <;> rfl

theorem tag_inj (hc : CubicOnSupport G) (hg : GirthFive G) :
    Set.InjOn F.tag (F.ReturnSet:Set (ReturnIndex V)) := by
  intro a ha b hb he
  rcases a with ⟨⟨i,j,z⟩,k⟩
  rcases b with ⟨⟨i',j',z'⟩,k'⟩
  have hp : (i,j,z)∈T.SharedPairs := by
    have hh : ((i,j,z),k)∈T.SharedPairs ×ˢ (univ : Finset (Fin 3)) := ha
    exact (mem_product.mp hh).1
  have hh := Sum.inr.inj he
  have hi : i=i' := congrArg Prod.fst hh
  have hl : z::T.X j::F.tail (i,j,z) k=z'::T.X j'::F.tail (i',j',z') k' :=
    congrArg Prod.snd hh
  have hz := (List.cons.inj hl).1
  have htail := (List.cons.inj hl).2
  have hj := T.spokes_inj5 hc hg (List.cons.inj htail).1
  have ht := (List.cons.inj htail).2
  subst i'; subst j'; subst z'
  have hk : k=k' := by
    have hn := F.hne _ hp
    fin_cases k <;> fin_cases k' <;> simp [tail,hn,hn.symm] at ht ⊢
  subst k'
  rfl

theorem tag_mem (hc : CubicOnSupport G) (hg : GirthFive G)
    {r : Fin 5} {a : ReturnIndex V} (ha : a∈F.ReturnSet) (hav : available r a) :
    F.tag a∈T.rootTags r := by
  rcases a with ⟨⟨i,j,z⟩,k⟩
  have hp : (i,j,z)∈T.SharedPairs := by
    have hh : ((i,j,z),k)∈T.SharedPairs ×ˢ (univ : Finset (Fin 3)) := ha
    exact (mem_product.mp hh).1
  obtain ⟨hn,hi,hj⟩ := T.mem_shared.mp hp
  have hX : T.X i≠T.X j := fun he=>hn (T.spokes_inj5 hc hg he)
  obtain ⟨hiC,hiA⟩ := T.mem_children.mp hi
  obtain ⟨hjC,hjA⟩ := T.mem_children.mp hj
  have h0 := F.ha0 _ hp
  have h1 := F.ha1 _ hp
  fin_cases k
  · have hv := T.valid_two hiA hiC hjA.symm hX.symm
    exact T.tagIn (words_to_length G hv (by change 2≤cap r i; exact hav))
  · have hv := T.valid_three hiA hiC hjA.symm hX.symm h0.1 h0.2
    exact T.tagIn (words_to_length G hv (by change 3≤cap r i; exact hav))
  · have hv := T.valid_three hiA hiC hjA.symm hX.symm h1.1 h1.2
    exact T.tagIn (words_to_length G hv (by change 3≤cap r i; exact hav))

theorem short_keep {r : Fin 5} {a : ReturnIndex V} (ha : a∈F.ReturnSet) :
    ∃ t∈T.rootTags r,tagDepth t≤1 ∧ T.edge t=T.edge (F.tag a) := by
  rcases a with ⟨⟨i,j,z⟩,k⟩
  have hp : (i,j,z)∈T.SharedPairs := by
    have hh : ((i,j,z),k)∈T.SharedPairs ×ˢ (univ : Finset (Fin 3)) := ha
    exact (mem_product.mp hh).1
  obtain ⟨hn,hi,hj⟩ := T.mem_shared.mp hp
  fin_cases k
  · obtain ⟨t,ht,hl,he⟩ := T.canonical_child_edge r j (T.mem_children.mp hj).2
    exact ⟨t,ht,hl,he.trans Sym2.eq_swap⟩
  · exact T.canonical_child_edge r j (F.ha0 _ hp).1
  · exact T.canonical_child_edge r j (F.ha1 _ hp).1

theorem returnCost_scalar : ∀ i : Fin 5,
    (∑ k : Fin 3,chargeCost (fun r k=>depth k≤cap r i) k)=8 := by decide +kernel

theorem total_cost : (∑ a∈F.ReturnSet,chargeCost available a)=8*T.SharedPairs.card := by
  rw [ReturnSet,product_eq_sprod,sum_product]
  have hh : ∀ p∈T.SharedPairs,(∑ k : Fin 3,chargeCost available (p,k))=8 := by
    intro p _
    exact returnCost_scalar p.1
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,mul_comm]
  rfl

/-- All oriented parent returns are charged at their actual tagged
occurrences. Three different orientations would already spend 24
of the 20 available slots. -/
theorem shared_pairs_le_two (F : T.ReturnPack) (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) : T.SharedPairs.card≤2 := by
  have hkeep : ∀ r : Fin 5,∀ a∈F.ReturnSet,available r a→∃ t∈T.rootTags r,
      (∀ b∈F.ReturnSet,available r b→F.tag b≠t) ∧ T.edge t=T.edge (F.tag a) := by
    intro r a ha _
    obtain ⟨t,ht,hl,he⟩ := F.short_keep ha
    refine ⟨t,ht,?_,he⟩
    intro b _ _ h
    have hh := F.tag_depth b
    rw [h] at hh
    have hd : 2≤depth b.2 := by unfold depth; split <;> omega
    omega
  have h := T.global_charge_cap hc hf hm F.ReturnSet available F.tag (F.tag_inj hc hg)
    (fun r a ha hav=>F.tag_mem hc hg ha hav) hkeep
  rw [F.total_cost] at h
  omega

/-- Add a distinct family of actual longer-tag deletions to all
return charges; the return witnesses are canonical short tags. -/
theorem returns_with_extra (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G)
    {I : Type*} [DecidableEq I] (S : Finset I)
    (P : Fin 5→I→Prop) [∀ r a,Decidable (P r a)]
    (tag' : I→Tag V) (hi' : Set.InjOn tag' (S:Set I))
    (hdis : ∀ a∈F.ReturnSet,∀ b∈S,F.tag a≠tag' b)
    (long : ∀ b∈S,2≤tagDepth (tag' b))
    (hin' : ∀ r : Fin 5,∀ b∈S,P r b→tag' b∈T.rootTags r)
    (hkeep' : ∀ r : Fin 5,∀ b∈S,P r b→∃ t∈T.rootTags r,
      (∀ a∈F.ReturnSet,available r a→F.tag a≠t) ∧ (∀ a∈S,P r a→tag' a≠t) ∧ T.edge t=T.edge (tag' b)) :
    8*T.SharedPairs.card+(∑ a∈S,chargeCost P a)≤20 := by
  have hkeep : ∀ r : Fin 5,∀ a∈F.ReturnSet,available r a→∃ t∈T.rootTags r,
      (∀ b∈F.ReturnSet,available r b→F.tag b≠t) ∧ (∀ b∈S,P r b→tag' b≠t) ∧ T.edge t=T.edge (F.tag a) := by
    intro r a ha _
    obtain ⟨t,ht,hl,he⟩ := F.short_keep ha
    refine ⟨t,ht,?_,?_,he⟩
    · intro b _ _ h
      have hh := F.tag_depth b
      rw [h] at hh
      have hd : 2≤depth b.2 := by unfold depth; split <;> omega
      omega
    · intro b hb _ h
      have hh := long b hb
      rw [h] at hh
      omega
  have h := T.global_charge_cap_two hc hf hm F.ReturnSet S available P F.tag tag'
    (F.tag_inj hc hg) hi' hdis (fun r a ha hav=>F.tag_mem hc hg ha hav) hin' hkeep hkeep'
  rwa [F.total_cost] at h

end ReturnPack

theorem sole_shared_pair (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G)
    {i j : Fin 5} {z : V} (hne : i≠j) (hi : z∈T.children i) (hj : z∈T.children j) :
    T.SharedPairs={(i,j,z),(j,i,z)} := by
  obtain ⟨F⟩ := T.return_pack_exists hc
  have hcap := F.shared_pairs_le_two hc hf hm hg
  have hsub : ({(i,j,z),(j,i,z)}:Finset (Shared V))⊆T.SharedPairs := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact T.mem_shared.mpr ⟨hne,hi,hj⟩
    · exact T.mem_shared.mpr ⟨hne.symm,hj,hi⟩
  have hc2 : ({(i,j,z),(j,i,z)}:Finset (Shared V)).card=2 := by simp [hne]
  exact (eq_of_subset_of_card_le hsub (by omega)).symm

/-- A putative sole double child. The third neighbor is pinned
from the actual cubic graph and is not another spoke. -/
structure Solo where
  i : Fin 5
  j : Fin 5
  z : V
  w : V
  ne : i≠j
  hi : z∈T.children i
  hj : z∈T.children j
  shared_eq : T.SharedPairs={(i,j,z),(j,i,z)}
  hw : G.Adj z w
  hwi : w≠T.X i
  hwj : w≠T.X j
  nbr : G.neighborFinset z={T.X i,T.X j,w}
  wNoSpoke : ∀ k : Fin 5,w≠T.X k

theorem solo_exists (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G)
    {i j : Fin 5} {z : V} (hne : i≠j) (hi : z∈T.children i) (hj : z∈T.children j) :
    Nonempty (T.Solo) := by
  have he := T.sole_shared_pair hc hf hm hg hne hi hj
  have hXi : T.X i≠T.X j := fun h=>hne (T.spokes_inj5 hc hg h)
  obtain ⟨w,hw,hwi,hwj,hnbr⟩ := third_neighbor G hc (T.mem_children.mp hi).2
    (T.mem_children.mp hj).2.symm hXi
  have hwNo : ∀ k : Fin 5,w≠T.X k := by
    intro k h
    have hki : i≠k := fun he=>hwi (h.trans (congrArg T.X he.symm))
    have hk : z∈T.children k :=
      T.mem_children.mpr ⟨T.child_off_cycle hc hg hi k,(h ▸ hw).symm⟩
    have hs := T.mem_shared.mpr ⟨hki,hi,hk⟩
    rw [he,mem_insert,mem_singleton] at hs
    rcases hs with hs|hs
    · have hkj : k=j := congrArg (fun p : Shared V=>p.2.1) hs
      exact hwj (h.trans (congrArg T.X hkj))
    · exact hne (congrArg Prod.fst hs)
  exact ⟨⟨i,j,z,w,hne,hi,hj,he,hw,hwi,hwj,hnbr,hwNo⟩⟩

namespace Solo
variable {T} (D : T.Solo)

theorem shared_card (D : T.Solo) : T.SharedPairs.card=2 := by rw [D.shared_eq]; simp [D.ne]

theorem pair_eq {i j : Fin 5} {z : V} (hne : i≠j)
    (hi : z∈T.children i) (hj : z∈T.children j) :
    (i=D.i ∧ j=D.j ∧ z=D.z) ∨ (i=D.j ∧ j=D.i ∧ z=D.z) := by
  have h := T.mem_shared.mpr ⟨hne,hi,hj⟩
  rw [D.shared_eq,mem_insert,mem_singleton] at h
  rcases h with h|h
  · exact Or.inl ⟨congrArg Prod.fst h,congrArg (fun p : Shared V=>p.2.1) h,congrArg (fun p : Shared V=>p.2.2) h⟩
  · exact Or.inr ⟨congrArg Prod.fst h,congrArg (fun p : Shared V=>p.2.1) h,congrArg (fun p : Shared V=>p.2.2) h⟩

def commonTag : Tag V := .inr (D.i,[D.z,D.w])
def commonActive (r : Fin 5) : Prop := 2≤cap r D.i ∧ 2≤cap r D.j
instance (r : Fin 5) : Decidable (D.commonActive r) :=
  inferInstanceAs (Decidable (2≤cap r D.i ∧ 2≤cap r D.j))

theorem commonCost_eq : chargeCost (fun r (_ : Unit)=>D.commonActive r) ()=3 := by
  exact (by decide +kernel : ∀ i j : Fin 5,i≠j →
      chargeCost (fun r (_ : Unit)=>2≤cap r i ∧ 2≤cap r j) ()=3) D.i D.j D.ne

theorem common_valid : T.valid 2 (D.i,[D.z,D.w]) :=
  T.valid_two (T.mem_children.mp D.hi).2 (T.mem_children.mp D.hi).1 D.hw D.hwi

theorem common_valid' : T.valid 2 (D.j,[D.z,D.w]) :=
  T.valid_two (T.mem_children.mp D.hj).2 (T.mem_children.mp D.hj).1 D.hw D.hwj

theorem common_mem {r : Fin 5} (h : D.commonActive r) : D.commonTag∈T.rootTags r :=
  T.tagIn (words_to_length G D.common_valid h.1)

theorem common_keep {r : Fin 5} (h : D.commonActive r) :
    Sum.inr (D.j,[D.z,D.w])∈T.rootTags r :=
  T.tagIn (words_to_length G D.common_valid' h.2)

theorem return_tag_ne (_D : T.Solo) (F : T.ReturnPack) (a : ReturnPack.ReturnIndex V)
    {i : Fin 5} {y b : V} {l : List V} (hn : ∀ j : Fin 5,b≠T.X j) :
    F.tag a≠Sum.inr (i,y::b::l) := by
  intro he
  have hl : a.1.2.2::T.X a.1.2.1::F.tail a.1 a.2=y::b::l := congrArg Prod.snd (Sum.inr.inj he)
  exact hn _ (List.cons.inj (List.cons.inj hl).2).1.symm

/-- A two-step tag pointing to a non-spoke edge always has a retained
representative. If it is the one designated common deletion, use
the other parent in precisely the roots where both are available. -/
theorem retained_two {r p : Fin 5} {y b : V} (hy : y∈T.children p)
    (hby : G.Adj y b) (hn : b≠T.X p) (hcap : 2≤cap r p) :
    ∃ q : Fin 5,Sum.inr (q,[y,b])∈T.rootTags r ∧
      (D.commonActive r→Sum.inr (q,[y,b])≠D.commonTag) := by
  classical
  have hv : T.valid 2 (p,[y,b]) := T.valid_two (T.mem_children.mp hy).2 (T.mem_children.mp hy).1 hby hn
  by_cases he : Sum.inr (p,[y,b])=D.commonTag
  · have hh := Sum.inr.inj he
    have hl : [y,b]=[D.z,D.w] := congrArg Prod.snd hh
    have hy' := (List.cons.inj hl).1
    have hb' := (List.cons.inj (List.cons.inj hl).2).1
    subst y; subst b
    by_cases hA : D.commonActive r
    · exact ⟨D.j,D.common_keep hA,fun _ h=>D.ne (congrArg Prod.fst (Sum.inr.inj h)).symm⟩
    · exact ⟨p,T.tagIn (words_to_length G hv hcap),fun h=>(hA h).elim⟩
  · exact ⟨p,T.tagIn (words_to_length G hv hcap),fun _=>he⟩

def commonAugActive {I : Type*} (P : Fin 5→I→Prop) (r : Fin 5) : Unit⊕I→Prop
  | .inl _ => D.commonActive r
  | .inr a => P r a

instance {I : Type*} (P : Fin 5→I→Prop) [∀ r a,Decidable (P r a)] (r : Fin 5) (a : Unit⊕I) :
    Decidable (D.commonAugActive P r a) := by
  cases a with
  | inl a => exact inferInstanceAs (Decidable (D.commonActive r))
  | inr b => exact inferInstanceAs (Decidable (P r b))

/-- After all sixteen return tags and the three common continuations
have been accounted for, only one global deletion slot remains. -/
theorem common_plus_cap (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) (F : T.ReturnPack)
    {I : Type*} [DecidableEq I] (S : Finset I)
    (P : Fin 5→I→Prop) [∀ r a,Decidable (P r a)]
    (tag' : I→Tag V) (hi' : Set.InjOn tag' (S:Set I))
    (hdis : ∀ a∈F.ReturnSet,∀ b∈S,F.tag a≠tag' b)
    (hcommon : ∀ b∈S,tag' b≠D.commonTag ∧ tag' b≠Sum.inr (D.j,[D.z,D.w]))
    (long : ∀ b∈S,2≤tagDepth (tag' b))
    (hin' : ∀ r : Fin 5,∀ b∈S,P r b→tag' b∈T.rootTags r)
    (hkeep' : ∀ r : Fin 5,∀ b∈S,P r b→∃ t∈T.rootTags r,
      (∀ a∈F.ReturnSet,ReturnPack.available r a→F.tag a≠t) ∧
      (D.commonActive r→D.commonTag≠t) ∧
      (∀ a∈S,P r a→tag' a≠t) ∧ T.edge t=T.edge (tag' b)) :
    (∑ a∈S,chargeCost P a)≤1 := by
  classical
  let U : Finset (Unit⊕I) := {Sum.inl ()} ∪ S.image Sum.inr
  let Q := D.commonAugActive P
  let f : Unit⊕I→Tag V := Sum.elim (fun _=>D.commonTag) tag'
  have hmem : ∀ a : Unit⊕I,a∈U ↔ match a with
      | .inl _=>True
      | .inr b=>b∈S := by
    intro a
    cases a with
    | inl a => cases a; simp [U]
    | inr b => simp [U]
  have hinj : Set.InjOn f (U:Set (Unit⊕I)) := by
    intro a ha b hb he
    cases a with
    | inl a =>
      cases b with
      | inl b => cases a; cases b; rfl
      | inr b => exact ((hcommon b ((hmem _).mp hb)).1 he.symm).elim
    | inr a =>
      cases b with
      | inl b => exact ((hcommon a ((hmem _).mp ha)).1 he).elim
      | inr b => exact congrArg Sum.inr (hi' ((hmem _).mp ha) ((hmem _).mp hb) he)
  have hd : ∀ a∈F.ReturnSet,∀ b∈U,F.tag a≠f b := by
    intro a ha b hb
    cases b with
    | inl b => exact D.return_tag_ne F a D.wNoSpoke
    | inr b => exact hdis a ha b ((hmem _).mp hb)
  have hlong : ∀ b∈U,2≤tagDepth (f b) := by
    intro b hb
    cases b with
    | inl b => change 2≤2; decide
    | inr b => exact long b ((hmem _).mp hb)
  have hIn : ∀ r : Fin 5,∀ b∈U,Q r b→f b∈T.rootTags r := by
    intro r b hb hq
    cases b with
    | inl b => exact D.common_mem hq
    | inr b => exact hin' r b ((hmem _).mp hb) hq
  have hKeep : ∀ r : Fin 5,∀ b∈U,Q r b→∃ t∈T.rootTags r,
      (∀ a∈F.ReturnSet,ReturnPack.available r a→F.tag a≠t) ∧
      (∀ a∈U,Q r a→f a≠t) ∧ T.edge t=T.edge (f b) := by
    intro r b hb hq
    cases b with
    | inl b =>
      refine ⟨.inr (D.j,[D.z,D.w]),D.common_keep hq,?_,?_,rfl⟩
      · intro a _ _; exact D.return_tag_ne F a D.wNoSpoke
      · intro a ha _
        cases a with
        | inl a => exact fun he=>D.ne (congrArg Prod.fst (Sum.inr.inj he))
        | inr a => exact (hcommon a ((hmem _).mp ha)).2
    | inr b =>
      obtain ⟨t,ht,hA,hB,hC,he⟩ := hkeep' r b ((hmem _).mp hb) hq
      refine ⟨t,ht,hA,?_,he⟩
      intro a ha hqa
      cases a with
      | inl a => exact hB hqa
      | inr a => exact hC a ((hmem _).mp ha) hqa
  have hb := F.returns_with_extra hc hf hm hg U Q f hinj hd hlong hIn hKeep
  have hU : Disjoint ({Sum.inl ()}:Finset (Unit⊕I)) (S.image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro a ha hb'
    rw [mem_singleton] at ha
    subst a
    obtain ⟨b,_,he⟩ := mem_image.mp hb'
    cases he
  have hs : (∑ a∈U,chargeCost Q a)=3+(∑ a∈S,chargeCost P a) := by
    change (∑ a∈({Sum.inl ()}∪S.image Sum.inr),chargeCost Q a)=_
    rw [sum_union hU,sum_singleton,sum_image (fun a _ b _ h=>Sum.inr.inj h)]
    have h0 : chargeCost Q (.inl ())=3 := by
      calc
        _ = chargeCost (fun r (_ : Unit)=>D.commonActive r) () := by
          unfold chargeCost
          apply congrArg Finset.card
          ext r
          simp [Q,commonAugActive]
        _ = 3 := D.commonCost_eq
    have h1 : ∀ a∈S,chargeCost Q (.inr a)=chargeCost P a := by
      intro a _
      unfold chargeCost
      apply congrArg Finset.card
      ext r
      simp [Q,commonAugActive]
    rw [h0,sum_congr rfl h1]
  rw [D.shared_card,hs] at hb
  omega

/-- Any edge between two actual children would spend at least
three more slots, beyond the sixteen returns and three common tags. -/
theorem no_child_edge_oriented (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) (F : T.ReturnPack)
    {p q : Fin 5} {y b : V} (hy : y∈T.children p) (hb : b∈T.children q)
    (hyz : y≠D.z) : ¬G.Adj y b := by
  intro h
  let P := fun r (_ : Unit)=>2≤cap r p ∧ 2≤cap r q
  let _ : ∀ r a,Decidable (P r a) := fun r _=>inferInstanceAs (Decidable (2≤cap r p ∧ 2≤cap r q))
  let tag : Unit→Tag V := fun _=>.inr (p,[y,b])
  have hnB : ∀ k,b≠T.X k := T.child_off_spoke hc hf hm hg hb
  have hnY : ∀ k,y≠T.X k := T.child_off_spoke hc hf hm hg hy
  have hv := T.valid_two (T.mem_children.mp hy).2 (T.mem_children.mp hy).1 h (hnB p)
  have hinj : Set.InjOn tag (({()}:Finset Unit):Set Unit) := by
    intro a _ b _ _; cases a; cases b; rfl
  have disj : ∀ a∈F.ReturnSet,∀ b∈({()}:Finset Unit),F.tag a≠tag b := by
    intro a _ b _
    exact D.return_tag_ne F a hnB
  have hcommon : ∀ a∈({()}:Finset Unit),tag a≠D.commonTag ∧ tag a≠Sum.inr (D.j,[D.z,D.w]) := by
    intro a _
    constructor <;> intro he <;> exact hyz (List.cons.inj (congrArg Prod.snd (Sum.inr.inj he))).1
  have hlong : ∀ a∈({()}:Finset Unit),2≤tagDepth (tag a) := by intro a _; change 2≤2; decide
  have hin : ∀ r : Fin 5,∀ a∈({()}:Finset Unit),P r a→tag a∈T.rootTags r := by
    intro r a _ ha
    exact T.tagIn (words_to_length G hv ha.1)
  have keep : ∀ r : Fin 5,∀ a∈({()}:Finset Unit),P r a→∃ t∈T.rootTags r,
      (∀ a∈F.ReturnSet,ReturnPack.available r a→F.tag a≠t) ∧
      (D.commonActive r→D.commonTag≠t) ∧
      (∀ a∈({()}:Finset Unit),P r a→tag a≠t) ∧ T.edge t=T.edge (tag a) := by
    intro r a _ ha
    obtain ⟨k,hk,hnot⟩ := D.retained_two hb h.symm (hnY q) ha.2
    refine ⟨.inr (k,[b,y]),hk,?_,?_,?_,Sym2.eq_swap⟩
    · intro a _ _; exact D.return_tag_ne F a hnY
    · exact fun hA=>(hnot hA).symm
    · intro a _ _ he
      exact h.ne (List.cons.inj (congrArg Prod.snd (Sum.inr.inj he))).1
  have hh := D.common_plus_cap hc hf hm hg F ({()}:Finset Unit) P tag hinj disj hcommon hlong hin keep
  rw [sum_singleton] at hh
  have hc3 : 3≤chargeCost P () :=
    (by decide +kernel : ∀ p q : Fin 5,3≤chargeCost (fun r (_ : Unit)=>2≤cap r p ∧ 2≤cap r q) ()) p q
  omega

theorem no_child_edge (D : T.Solo) (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) (F : T.ReturnPack)
    {p q : Fin 5} {y b : V} (hy : y∈T.children p) (hb : b∈T.children q) :
    ¬G.Adj y b := by
  intro h
  by_cases he : y=D.z
  · exact D.no_child_edge_oriented hc hf hm hg F hb hy (fun h'=>h.ne (he.trans h'.symm)) h.symm
  · exact D.no_child_edge_oriented hc hf hm hg F hy hb he h

/-- Two different child parents of a non-spoke common tip spend
two additional length-three return tags. Their length-two targets
are supplied by the retained-tag lemma, even if one parent is the
sole double child. -/
theorem no_outer_double (D : T.Solo) (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) (F : T.ReturnPack)
    {p q : Fin 5} {y y' b : V} (hy : y∈T.children p) (hy' : y'∈T.children q)
    (hne : y≠y') (h1 : G.Adj y b) (h2 : G.Adj y' b)
    (hb : ∀ k : Fin 5,b≠T.X k) : False := by
  let P := fun r (a : Fin 2)=>if a=0 then 3≤cap r p ∧ 2≤cap r q else 3≤cap r q ∧ 2≤cap r p
  let _ : ∀ r a,Decidable (P r a) := fun r a=>inferInstanceAs (Decidable (if a=0 then 3≤cap r p ∧ 2≤cap r q else 3≤cap r q ∧ 2≤cap r p))
  let tag : Fin 2→Tag V := fun a=>if a=0 then .inr (p,[y,b,y']) else .inr (q,[y',b,y])
  have hV0 := T.valid_three (T.mem_children.mp hy).2 (T.mem_children.mp hy).1 h1 (hb p) h2.symm hne.symm
  have hV1 := T.valid_three (T.mem_children.mp hy').2 (T.mem_children.mp hy').1 h2 (hb q) h1.symm hne
  have hinj : Set.InjOn tag ((univ : Finset (Fin 2)):Set (Fin 2)) := by
    intro a _ b' _ he
    fin_cases a <;> fin_cases b' <;> simp [tag,hne,hne.symm] at he ⊢
  have disj : ∀ a∈F.ReturnSet,∀ k∈(univ : Finset (Fin 2)),F.tag a≠tag k := by
    intro a _ k _
    fin_cases k
    · exact D.return_tag_ne F a hb
    · exact D.return_tag_ne F a hb
  have hcommon : ∀ a∈(univ : Finset (Fin 2)),tag a≠D.commonTag ∧ tag a≠Sum.inr (D.j,[D.z,D.w]) := by
    intro a _
    fin_cases a <;> simp [tag,commonTag]
  have hlong : ∀ a∈(univ : Finset (Fin 2)),2≤tagDepth (tag a) := by intro a _; fin_cases a <;> change 2≤3 <;> decide
  have hin : ∀ r : Fin 5,∀ a∈(univ : Finset (Fin 2)),P r a→tag a∈T.rootTags r := by
    intro r a _ ha
    fin_cases a
    · exact T.tagIn (words_to_length G hV0 ha.1)
    · exact T.tagIn (words_to_length G hV1 ha.1)
  have keep : ∀ r : Fin 5,∀ a∈(univ : Finset (Fin 2)),P r a→∃ t∈T.rootTags r,
      (∀ a∈F.ReturnSet,ReturnPack.available r a→F.tag a≠t) ∧
      (D.commonActive r→D.commonTag≠t) ∧
      (∀ a∈(univ : Finset (Fin 2)),P r a→tag a≠t) ∧ T.edge t=T.edge (tag a) := by
    intro r a _ ha
    fin_cases a
    · obtain ⟨k,hk,hnot⟩ := D.retained_two hy' h2 (hb q) ha.2
      refine ⟨.inr (k,[y',b]),hk,?_,?_,?_,Sym2.eq_swap⟩
      · intro a _ _; exact D.return_tag_ne F a hb
      · exact fun hA=>(hnot hA).symm
      · intro a _ _; fin_cases a <;> simp [tag]
    · obtain ⟨k,hk,hnot⟩ := D.retained_two hy h1 (hb p) ha.2
      refine ⟨.inr (k,[y,b]),hk,?_,?_,?_,Sym2.eq_swap⟩
      · intro a _ _; exact D.return_tag_ne F a hb
      · exact fun hA=>(hnot hA).symm
      · intro a _ _; fin_cases a <;> simp [tag]
  have hh := D.common_plus_cap hc hf hm hg F (univ : Finset (Fin 2)) P tag hinj disj hcommon hlong hin keep
  have hc2 : 2≤∑ a : Fin 2,chargeCost P a :=
    (by decide +kernel : ∀ p q : Fin 5,2≤∑ a : Fin 2,
      chargeCost (fun r (a : Fin 2)=>if a=0 then 3≤cap r p ∧ 2≤cap r q else 3≤cap r q ∧ 2≤cap r p) a) p q
  omega

end Solo

/-- Both possible short tag lengths, with the actual child edge
exposed in the second case. -/
theorem short_repr {p : Fin 5×List V} (hp : p∈T.shortSet) :
    (∃ i,p=(i,[])) ∨ ∃ i a,p=(i,[a]) ∧ a∈T.children i := by
  rcases p with ⟨i,l⟩
  have hv : T.valid 1 (i,l) := T.mem_branchSet.mp hp
  have hn := words_length_le G hv
  cases l with
  | nil => exact Or.inl ⟨i,rfl⟩
  | cons a l =>
    cases l with
    | nil =>
      obtain ⟨ha,hA,_⟩ := (cons_mem_words G).mp hv
      exact Or.inr ⟨i,a,rfl,T.mem_children.mpr ⟨ha,hA⟩⟩
    | cons b l => simp at hn

theorem long_repr {p : Fin 5×List V} (hp : p∈T.longSet) :
    ∃ i a b,p=(i,[a,b]) ∧ a∈T.children i ∧ G.Adj a b ∧ b≠T.X i := by
  obtain ⟨hv,hlen⟩ := T.long_info hp
  rcases p with ⟨i,l⟩
  cases l with
  | nil => simp at hlen
  | cons a l =>
    cases l with
    | nil => simp at hlen
    | cons b l =>
      cases l with
      | cons c l => simp at hlen
      | nil =>
        obtain ⟨ha,hA,hv'⟩ := (cons_mem_words G).mp hv
        obtain ⟨hb,hB,_⟩ := (cons_mem_words G).mp hv'
        exact ⟨i,a,b,rfl,T.mem_children.mpr ⟨ha,hA⟩,hB,hb⟩

theorem long_tag_mem {i : Fin 5} {a b : V} (hv : T.valid 2 (i,[a,b])) :
    (i,[a,b])∈T.longSet := by
  refine mem_sdiff.mpr ⟨T.mem_branchSet.mpr hv,?_⟩
  intro h
  have hh := words_length_le G (T.mem_branchSet.mp h)
  simp at hh

namespace Solo
variable {T} (D : T.Solo)

theorem short_except_injective (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) :
    Set.InjOn T.tip ((T.shortSet.erase (D.i,[D.z])):Set (Fin 5×List V)) := by
  intro p hp q hq he
  obtain ⟨hpN,hpS⟩ := mem_erase.mp hp
  obtain ⟨hqN,hqS⟩ := mem_erase.mp hq
  rcases T.short_repr hpS with ⟨i,rfl⟩|⟨i,a,rfl,ha⟩ <;>
    rcases T.short_repr hqS with ⟨j,rfl⟩|⟨j,b,rfl,hb⟩
  · have h : T.X i=T.X j := he
    rw [T.spokes_inj5 hc hg h]
  · exact (T.child_off_spoke hc hf hm hg hb i he.symm).elim
  · exact (T.child_off_spoke hc hf hm hg ha j he).elim
  · change a=b at he
    subst b
    by_cases h : i=j
    · rw [h]
    · rcases D.pair_eq h ha hb with h'|h'
      · exact (hpN (by rw [h'.1,h'.2.2])).elim
      · exact (hqN (by rw [h'.2.1,h'.2.2])).elim

theorem short_outside_cycle (_D : T.Solo) (hc : CubicOnSupport G) (hg : GirthFive G)
    {p : Fin 5×List V} (hp : p∈T.shortSet) (j : Fin 5) : T.tip p≠T.C j := by
  rcases T.short_repr hp with ⟨i,rfl⟩|⟨i,a,rfl,ha⟩
  · exact T.spoke_not_cycle hc hg i j
  · exact T.child_off_cycle hc hg ha j

/-- The exact surviving long tags: two returns and one duplicate are
removed. All remaining tips are outside the 19-vertex short frame. -/
def removedLong : Finset (Fin 5×List V) :=
  {(D.i,[D.z,T.X D.j]),(D.j,[D.z,T.X D.i]),(D.i,[D.z,D.w])}

def remainingLong : Finset (Fin 5×List V) := T.longSet \ D.removedLong

theorem remaining_card (hc : CubicOnSupport G) (hg : GirthFive G) :
    D.remainingLong.card=17 := by
  have hX : T.X D.i≠T.X D.j := fun h=>D.ne (T.spokes_inj5 hc hg h)
  have hv0 := T.valid_two (T.mem_children.mp D.hi).2 (T.mem_children.mp D.hi).1
    (T.mem_children.mp D.hj).2.symm hX.symm
  have hv1 := T.valid_two (T.mem_children.mp D.hj).2 (T.mem_children.mp D.hj).1
    (T.mem_children.mp D.hi).2.symm hX
  have hsub : D.removedLong⊆T.longSet := by
    intro p hp
    simp only [removedLong,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact T.long_tag_mem hv0
    · exact T.long_tag_mem hv1
    · exact T.long_tag_mem D.common_valid
  have hc3 : D.removedLong.card=3 := by unfold removedLong; simp [D.ne,D.ne.symm,D.hwj.symm]
  rw [remainingLong,card_sdiff_of_subset hsub,T.long_card hc,hc3]

theorem remaining_tip_geometry (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) (F : T.ReturnPack)
    {p : Fin 5×List V} (hp : p∈D.remainingLong) :
    (∀ j : Fin 5,T.tip p≠T.C j) ∧ (∀ j : Fin 5,T.tip p≠T.X j) ∧
    ∀ j : Fin 5,T.tip p∉T.children j := by
  obtain ⟨hpL,hpN⟩ := mem_sdiff.mp hp
  obtain ⟨i,a,b,rfl,ha,hb,hbn⟩ := T.long_repr hpL
  change (∀ j,b≠T.C j) ∧ (∀ j,b≠T.X j) ∧ ∀ j,b∉T.children j
  refine ⟨?_,?_,?_⟩
  · intro j he
    subst b
    have haN := (G.mem_neighborFinset _ _).mpr hb.symm
    rw [T.nbr j] at haN
    simp only [mem_insert,mem_singleton] at haN
    rcases haN with h|h|h
    · exact T.child_off_cycle hc hg ha _ h
    · exact T.child_off_cycle hc hg ha _ h
    · exact T.child_off_spoke hc hf hm hg ha _ h
  · intro j he
    subst b
    have hne : i≠j := fun h=>hbn (congrArg T.X h.symm)
    have ha' : a∈T.children j :=
      T.mem_children.mpr ⟨T.child_off_cycle hc hg ha j,hb.symm⟩
    rcases D.pair_eq hne ha ha' with h|h
    · exact hpN (by simp [removedLong,h.1,h.2.1,h.2.2])
    · exact hpN (by simp [removedLong,h.1,h.2.1,h.2.2])
  · intro j hj
    exact D.no_child_edge hc hf hm hg F ha hj hb

theorem remaining_tip_injective (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) (F : T.ReturnPack) :
    Set.InjOn T.tip (D.remainingLong:Set (Fin 5×List V)) := by
  intro p hp q hq he
  have hbN := (D.remaining_tip_geometry hc hf hm hg F hp).2.1
  obtain ⟨hpL,hpN⟩ := mem_sdiff.mp hp
  obtain ⟨hqL,hqN⟩ := mem_sdiff.mp hq
  obtain ⟨i,a,b,rfl,ha,hb,hbn⟩ := T.long_repr hpL
  obtain ⟨j,a',b',rfl,ha',hb',hbn'⟩ := T.long_repr hqL
  change b=b' at he
  subst b'
  change ∀ k : Fin 5,b≠T.X k at hbN
  by_cases h : a=a'
  · subst a'
    by_cases h' : i=j
    · rw [h']
    · rcases D.pair_eq h' ha ha' with hh|hh
      · obtain ⟨hi,hj,hz⟩ := hh
        subst i; subst j; subst a
        have hmem := (G.mem_neighborFinset _ _).mpr hb
        rw [D.nbr] at hmem
        simp only [mem_insert,mem_singleton] at hmem
        rcases hmem with h|h|h
        · exact (hbN _ h).elim
        · exact (hbN _ h).elim
        · subst b
          exact (hpN (by simp [removedLong])).elim
      · obtain ⟨hi,hj,hz⟩ := hh
        subst i; subst j; subst a
        have hmem := (G.mem_neighborFinset _ _).mpr hb
        rw [D.nbr] at hmem
        simp only [mem_insert,mem_singleton] at hmem
        rcases hmem with h|h|h
        · exact (hbN _ h).elim
        · exact (hbN _ h).elim
        · subst b
          exact (hqN (by simp [removedLong])).elim
  · exact (D.no_outer_double hc hf hm hg F ha ha' h hb hb' hbN).elim

/-- A sole double child would leave seventeen distinct long tips
outside the nineteen short-frame vertices, exceeding 32 active
vertices. -/
theorem solo_impossible (D : T.Solo) (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G) : False := by
  classical
  obtain ⟨F⟩ := T.return_pack_exists hc
  let S := T.shortSet.erase (D.i,[D.z])
  let A := (univ : Finset (Fin 5)).image T.C
  let B := S.image T.tip
  let C := D.remainingLong.image T.tip
  have hS : S.card=14 := by
    have hv := T.valid_one (T.mem_children.mp D.hi).2 (T.mem_children.mp D.hi).1
    have hs : (D.i,[D.z])∈T.shortSet := T.mem_branchSet.mpr hv
    unfold S
    rw [card_erase_of_mem hs,T.short_card hc]
  have hA : A.card=5 := by
    unfold A
    rw [card_image_of_injective _ T.C.injective]; decide
  have hB : B.card=14 := by
    unfold B
    rw [card_image_iff.mpr (D.short_except_injective hc hf hm hg),hS]
  have hC : C.card=17 := by
    unfold C
    rw [card_image_iff.mpr (D.remaining_tip_injective hc hf hm hg F),D.remaining_card hc hg]
  have hdAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    obtain ⟨p,hp,he⟩ := mem_image.mp hy
    exact D.short_outside_cycle hc hg (mem_erase.mp hp).2 j he
  have hdC : Disjoint (A∪B) C := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨hcN,hXN,hYN⟩ := D.remaining_tip_geometry hc hf hm hg F hp
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨j,_,he⟩ := mem_image.mp hx
      exact hcN j he.symm
    · obtain ⟨q,hq,he⟩ := mem_image.mp hx
      rcases T.short_repr (mem_erase.mp hq).2 with ⟨j,rfl⟩|⟨j,z,rfl,hz⟩
      · exact hXN j he.symm
      · exact hYN j (he ▸ hz)
  have hsub : A∪B∪C⊆active G := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · rcases mem_union.mp hx with hx|hx
      · obtain ⟨j,_,rfl⟩ := mem_image.mp hx
        exact adj_active G (T.CX j).symm
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
        exact adj_active G (T.tip_adjacent (T.mem_branchSet.mp (mem_erase.mp hp).2))
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact adj_active G (T.tip_adjacent (T.long_info (mem_sdiff.mp hp).1).1)
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdC,card_union_of_disjoint hdAB,hA,hB,hC] at hle
  have hact := active_degree_sum G hc
  omega

end Solo

/-- All ten actual spoke children are distinct across branches in
a putative 48-edge no-far graph of girth five. -/
theorem no_shared_children_48 (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) (hg : GirthFive G)
    {i j : Fin 5} (hne : i≠j) : Disjoint (T.children i) (T.children j) := by
  rw [Finset.disjoint_left]
  intro z hi hj
  obtain ⟨D⟩ := T.solo_exists hc hf hm hg hne hi hj
  exact D.solo_impossible hc hf hm hg

end Cycle5Frame

#print axioms Cycle5Frame.child_off_cycle
#print axioms Cycle5Frame.child_off_spoke
#print axioms Cycle5Frame.ReturnPack.shared_pairs_le_two
#print axioms Cycle5Frame.ReturnPack.returns_with_extra
#print axioms Cycle5Frame.sole_shared_pair
#print axioms Cycle5Frame.Solo.common_plus_cap
#print axioms Cycle5Frame.Solo.no_child_edge
#print axioms Cycle5Frame.Solo.no_outer_double
#print axioms Cycle5Frame.Solo.remaining_tip_injective
#print axioms Cycle5Frame.no_shared_children_48
end Erdos934Subcubic
