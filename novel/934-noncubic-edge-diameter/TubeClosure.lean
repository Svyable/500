/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TubeLabelTransport

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace TubeFrame
variable (T : TubeFrame G)

def idx (t : Fin 3) : Fin 6 := ⟨t.val,by omega⟩
def PairClass (t : Fin 3) := T.OppSet (idx t)

theorem pair_labels {t : Fin 3} {z : V} (hz : z∈T.PairClass t) :
    T.labels z={idx t,idx t+3} := by
  obtain ⟨hz0,hi,hj⟩ := mem_filter.mp hz
  have hcard := (mem_filter.mp hz0).2
  have hsub : ({idx t,idx t+3}:Finset (Fin 6))⊆T.labels z := by
    intro i h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  have hne : idx t≠idx t+3 := (by decide : ∀ t : Fin 3,idx t≠idx t+3) t
  exact (eq_of_subset_of_card_le hsub (by simp [hcard,hne])).symm

theorem pair_label_type {t : Fin 3} {z : V} (hz : z∈T.PairClass t)
    {i : Fin 6} (hi : i∈T.labels z) : branchType i=t := by
  rw [T.pair_labels hz,mem_insert,mem_singleton] at hi
  exact (by decide : ∀ t : Fin 3,∀ i : Fin 6,i=idx t ∨ i=idx t+3 → branchType i=t) t i hi

theorem pair_class_twos (t : Fin 3) : T.PairClass t⊆T.Twos := filter_subset _ _

theorem pair_class_disjoint {t u : Fin 3} (hne : t≠u) :
    Disjoint (T.PairClass t) (T.PairClass u) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  have hi := (mem_filter.mp hz').2.1
  have h := T.pair_label_type hz hi
  have he : branchType (idx u)=u := (by decide : ∀ u : Fin 3,branchType (idx u)=u) u
  exact hne (h.symm.trans he)

theorem pairing_labels_exhaust : ∀ s : Finset (Fin 6),
    IndependentLabels s → s.card=2 → ¬SameParity s →
    ∃ t : Fin 3,idx t∈s ∧ idx t+3∈s := by
  intro s hs h2 hn
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0<s.card)
  have hj : i+3∈s := (qtwo_split s hs h2 i hi).1.resolve_right hn
  refine ⟨branchType i,?_⟩
  rcases (by decide : ∀ i : Fin 6,i=idx (branchType i) ∨ i+3=idx (branchType i)) i with h|h
  · rw [←h]
    exact ⟨hi,hj⟩
  · rw [←h,(by decide : ∀ i : Fin 6,i+3+3=i) i]
    exact ⟨hj,hi⟩

theorem pair_class_cover (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51) {z : V} (hz : z∈T.Twos) :
    ∃ t : Fin 3,z∈T.PairClass t := by
  have hprofile := T.actual_label_ledger hc hfar hg hm
  obtain ⟨hz0,h2⟩ := mem_filter.mp hz
  have hns : ¬SameParity (T.labels z) := by
    intro h
    have hh : z∈T.SameTwos := mem_filter.mpr ⟨hz,h⟩
    rw [hprofile.2.1] at hh
    simp at hh
  obtain ⟨t,hi,hj⟩ := pairing_labels_exhaust _ (T.outside_labels_independent hc hfar hg hm hz0) h2 hns
  exact ⟨t,mem_filter.mpr ⟨hz,hi,hj⟩⟩

theorem pair_same_type_no_edge (hfar : ¬HasFarEdges G 4) {t : Fin 3} {z z' : V}
    (hz : z∈T.PairClass t) (hz' : z'∈T.PairClass t) : ¬G.Adj z z' := by
  intro h
  have hz0 := (mem_filter.mp (T.pair_class_twos t hz)).1
  have hz0' := (mem_filter.mp (T.pair_class_twos t hz')).1
  have hh := cover_card _ (T.outside_edge_cover hfar (T.mem_Zs.mp hz0) (T.mem_Zs.mp hz0') h)
  rw [T.pair_labels hz,T.pair_labels hz',union_self] at hh
  have hne : idx t≠idx t+3 := (by decide : ∀ t : Fin 3,idx t≠idx t+3) t
  simp [hne] at hh

/-- Every two-label node has exactly one outside neighbor, which
also has two labels. -/
theorem mate_exists (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51) :
    ∃ mate : V→V,∀ z∈T.Twos,
      mate z∈T.Twos ∧ G.Adj z (mate z) ∧ ∀ x∈T.Zs,G.Adj z x → x=mate z := by
  classical
  have hprofile := T.actual_outer_profile hc hfar hg hm
  have hex : ∀ z : V,∃ m : V,z∈T.Twos →
     m∈T.Twos ∧ G.Adj z m ∧ ∀ x∈T.Zs,G.Adj z x → x=m := by
    intro z
    by_cases hz : z∈T.Twos
    · obtain ⟨hz0,h2⟩ := mem_filter.mp hz
      have hd := T.outside_degree_budget hc hz0
      rw [←T.label_card_eq hg hz0,h2] at hd
      have hdeg : degIn G T.Zs z=1 := by omega
      obtain ⟨m,hm'⟩ := card_eq_one.mp hdeg
      have hm0 : m∈G.neighborFinset z∩T.Zs := by rw [hm']; simp
      obtain ⟨hzm,hm0⟩ := mem_inter.mp hm0
      have hzm' := (G.mem_neighborFinset _ _).mp hzm
      have hmd := T.outside_degree_budget hc hm0
      rw [←T.label_card_eq hg hm0] at hmd
      have hmpos : 0<degIn G T.Zs m := card_pos.mpr ⟨z,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hzm'.symm,hz0⟩⟩
      have hmp := T.outside_labels_nonempty hc hfar hg hm0
      have hn : (T.labels m).card≠1 := by
        intro h
        have hh : m∈T.Ones := mem_filter.mpr ⟨hm0,h⟩
        rw [hprofile.2.1] at hh
        simp at hh
      refine ⟨m,fun _=>⟨mem_filter.mpr ⟨hm0,by omega⟩,hzm',?_⟩⟩
      intro x hx he
      have hh : x∈G.neighborFinset z∩T.Zs := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he,hx⟩
      rwa [hm',mem_singleton] at hh
    · exact ⟨z,fun hh=>(hz hh).elim⟩
  choose m hm' using hex
  exact ⟨m,hm'⟩

/-- There is an actual matching edge between each two distinct
types. If AB were absent, A and B's four distinct mates would all
belong to C, which has only two vertices. -/
theorem intertype_edge (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51) {a b : Fin 3} (hne : a≠b) :
    ∃ z∈T.PairClass a,∃ w∈T.PairClass b,G.Adj z w := by
  classical
  obtain ⟨mate,hMate⟩ := T.mate_exists hc hfar hg hm
  have hcard := (T.actual_label_ledger hc hfar hg hm).2.2.1
  obtain ⟨c,hca,hcb,hother⟩ := (by decide +kernel : ∀ a b : Fin 3,a≠b →
    ∃ c : Fin 3,c≠a ∧ c≠b ∧ ∀ t : Fin 3,t≠a → t≠b → t=c) a b hne
  by_contra! hn
  have hinv : ∀ z∈T.Twos,mate (mate z)=z := by
    intro z hz
    have h := hMate z hz
    exact ((hMate (mate z) h.1).2.2 z (mem_filter.mp hz).1 h.2.1.symm).symm
  let S := T.PairClass a∪T.PairClass b
  have hS : S⊆T.Twos := union_subset (T.pair_class_twos a) (T.pair_class_twos b)
  have hinj : Set.InjOn mate (S:Set V) := by
    intro z hz w hw he
    have hz' := hinv z (hS hz)
    have hw' := hinv w (hS hw)
    rw [he] at hz'
    exact hz'.symm.trans hw'
  have hsub : S.image mate⊆T.PairClass c := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    have h := hMate z (hS hz)
    obtain ⟨t,ht⟩ := T.pair_class_cover hc hfar hg hm h.1
    have hneA : t≠a := by
      intro he
      subst t
      rcases mem_union.mp hz with hz|hz
      · exact T.pair_same_type_no_edge hfar hz ht h.2.1
      · exact hn _ ht _ hz h.2.1.symm
    have hneB : t≠b := by
      intro he
      subst t
      rcases mem_union.mp hz with hz|hz
      · exact hn _ hz _ ht h.2.1
      · exact T.pair_same_type_no_edge hfar hz ht h.2.1
    rwa [←hother t hneA hneB]
  have hle := card_le_card hsub
  rw [card_image_iff.mpr hinj] at hle
  change (T.PairClass a∪T.PairClass b).card≤_ at hle
  rw [card_union_of_disjoint (T.pair_class_disjoint hne)] at hle
  change (T.OppSet (idx a)).card+(T.OppSet (idx b)).card≤(T.OppSet (idx c)).card at hle
  rw [hcard,hcard,hcard] at hle
  omega

theorem children_independent' (hM : T.Ms=∅) :
    ∀ x∈(T.Ys:Set V),∀ y∈(T.Ys:Set V),¬G.Adj x y := by
  intro x hx y hy hxy
  have hpos : 0<degIn G T.Ys x := card_pos.mpr ⟨y,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxy,hy⟩⟩
  have hh : x∈T.Ms := mem_filter.mpr ⟨hx,hpos⟩
  rw [hM] at hh
  simp at hh

/-- A block is two different two-label vertices touching one child. -/
def Block (i : Fin 6) : Prop :=
  ∃ a : Fin 2,∃ z∈T.Twos,∃ w∈T.Twos,z≠w ∧
    G.Adj z (T.Y i a) ∧ G.Adj w (T.Y i a)

/-- An actual edge between two two-label nodes can exit only through
its own endpoints or a child of the cycle. -/
theorem pair_edge_exits (hc : CubicOnSupport G) (hg : GirthSix G)
    {z w : V} (hz : z∈T.Twos) (hw : w∈T.Twos) (he : G.Adj z w) :
    ∀ x∈({z,w}:Set V),∀ y,G.Adj x y→y∈({z,w}:Set V) ∨ y∈(T.Ys:Set V) := by
  have hz0 := (mem_filter.mp hz).1
  have hw0 := (mem_filter.mp hw).1
  have hz2 := (mem_filter.mp hz).2
  have hw2 := (mem_filter.mp hw).2
  have hd := T.outside_degree_budget hc hz0
  have hd' := T.outside_degree_budget hc hw0
  rw [←T.label_card_eq hg hz0,hz2] at hd
  rw [←T.label_card_eq hg hw0,hw2] at hd'
  have hcard : (G.neighborFinset z∩T.Zs).card=1 := by change degIn G T.Zs z=1; omega
  have hcard' : (G.neighborFinset w∩T.Zs).card=1 := by change degIn G T.Zs w=1; omega
  intro x hx y hxy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with hx|hx
  · subst x
    have hy := (G.mem_neighborFinset _ _).mpr hxy
    rw [T.outside_neighbor_partition hz0,mem_union] at hy
    rcases hy with hy|hy
    · exact Or.inr (mem_inter.mp hy).2
    · have h := card_le_one.mp (by omega : (G.neighborFinset z∩T.Zs).card≤1) y hy w
        (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he,hw0⟩)
      exact Or.inl (by simp [h])
  · subst x
    have hy := (G.mem_neighborFinset _ _).mpr hxy
    rw [T.outside_neighbor_partition hw0,mem_union] at hy
    rcases hy with hy|hy
    · exact Or.inr (mem_inter.mp hy).2
    · have h := card_le_one.mp (by omega : (G.neighborFinset w∩T.Zs).card≤1) y hy z
        (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,hz0⟩)
      exact Or.inl (by simp [h])

theorem pair_edges_disjoint (hc : CubicOnSupport G) (hg : GirthSix G)
    {t u v : Fin 3} (htu : t≠u) (htv : t≠v) (huv : u≠v)
    {z w x y : V} (hz : z∈T.PairClass t) (hw : w∈T.PairClass u)
    (hx : x∈T.PairClass t) (hy : y∈T.PairClass v)
    (hzw : G.Adj z w) (hxy : G.Adj x y) :
    Disjoint ({z,w}:Set V) ({x,y}:Set V) := by
  have hzx : z≠x := by
    intro h
    subst x
    have he := T.pair_edge_exits hc hg (T.pair_class_twos _ hz) (T.pair_class_twos _ hw) hzw
      z (by simp) y hxy
    rcases he with he|he
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at he
      rcases he with rfl|rfl
      · exact (Finset.disjoint_left.mp (T.pair_class_disjoint htv)) hz hy
      · exact (Finset.disjoint_left.mp (T.pair_class_disjoint huv)) hw hy
    · exact (Finset.disjoint_left.mp T.YZ_disjoint) he (mem_filter.mp (T.pair_class_twos _ hy)).1
  have hzy : z≠y := by
    intro h
    exact (Finset.disjoint_left.mp (T.pair_class_disjoint htv)) hz (by rwa [h])
  have hwx : w≠x := by
    intro h
    exact (Finset.disjoint_left.mp (T.pair_class_disjoint htu.symm)) hw (by rwa [h])
  have hwy : w≠y := by
    intro h
    exact (Finset.disjoint_left.mp (T.pair_class_disjoint huv)) hw (by rwa [h])
  rw [Set.disjoint_left]
  intro k hk hk'
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hk hk'
  rcases hk with h|h <;> rcases hk' with h'|h'
  · exact hzx (h.symm.trans h')
  · exact hzy (h.symm.trans h')
  · exact hwx (h.symm.trans h')
  · exact hwy (h.symm.trans h')

/-- Comparing two matching edges incident to one pair type forces
a common child and hence a block of that type. -/
theorem pair_contact_block (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hM : T.Ms=∅)
    {t u v : Fin 3} (htu : t≠u) (htv : t≠v) (huv : u≠v)
    {z w x y : V} (hz : z∈T.PairClass t) (hw : w∈T.PairClass u)
    (hx : x∈T.PairClass t) (hy : y∈T.PairClass v)
    (hzw : G.Adj z w) (hxy : G.Adj x y) :
    ∃ i : Fin 6,branchType i=t ∧ T.Block i := by
  have hdis := T.pair_edges_disjoint hc hg htu htv huv hz hw hx hy hzw hxy
  have hYdis : ∀ {a b : V},a∈T.Twos → b∈T.Twos → Disjoint ({a,b}:Set V) (T.Ys:Set V) := by
    intro a b ha hb
    rw [Set.disjoint_left]
    intro k hk hY
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hk
    rcases hk with rfl|rfl
    · exact (Finset.disjoint_left.mp T.YZ_disjoint) hY (mem_filter.mp ha).1
    · exact (Finset.disjoint_left.mp T.YZ_disjoint) hY (mem_filter.mp hb).1
  have hz2 := T.pair_class_twos _ hz
  have hw2 := T.pair_class_twos _ hw
  have hx2 := T.pair_class_twos _ hx
  have hy2 := T.pair_class_twos _ hy
  obtain ⟨p,hp,q,hq,k,hk,hpk,hqk⟩ := no_far_common_child G hfar hzw hxy (T.Ys:Set V)
    hdis (hYdis hz2 hw2) (hYdis hx2 hy2)
    (T.pair_edge_exits hc hg hz2 hw2 hzw) (T.pair_edge_exits hc hg hx2 hy2 hxy)
    (T.children_independent' hM)
  obtain ⟨i,a,rfl⟩ := T.mem_Ys.mp hk
  have hip : i∈T.labels p := T.mem_labels.mpr ⟨a,hpk.symm⟩
  have hiq : i∈T.labels q := T.mem_labels.mpr ⟨a,hqk.symm⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp hq
  rcases hp with hp|hp <;> subst p <;> rcases hq with hq|hq <;> subst q
  · have ht := T.pair_label_type hz hip
    have hne : z≠x := fun h=>(Set.disjoint_left.mp hdis) (by simp : z∈({z,w}:Set V))
      (by simp [h] : z∈({x,y}:Set V))
    exact ⟨i,ht,a,z,hz2,x,hx2,hne,hpk,hqk⟩
  · exact (htv ((T.pair_label_type hz hip).symm.trans (T.pair_label_type hy hiq))).elim
  · exact (htu ((T.pair_label_type hx hiq).symm.trans (T.pair_label_type hw hip))).elim
  · exact (huv ((T.pair_label_type hw hip).symm.trans (T.pair_label_type hy hiq))).elim

/-- A triple node touching a branch with a block must attach to the
other child, because the block child is already saturated. -/
theorem block_triple_other (hc : CubicOnSupport G) {i : Fin 6} {a : Fin 2}
    {z w r : V} (hz : z∈T.Twos) (hw : w∈T.Twos) (hzw : z≠w)
    (ha : G.Adj z (T.Y i a)) (hb : G.Adj w (T.Y i a))
    (hr : r∈T.Threes) (hir : i∈T.labels r) :
    G.Adj r (T.Y i a.rev) := by
  obtain ⟨b,hbr⟩ := T.mem_labels.mp hir
  have hzX : z≠T.X i := fun h=>(T.mem_Zs.mp (mem_filter.mp hz).1).2.1 (Or.inr ⟨i,h⟩)
  have hwX : w≠T.X i := fun h=>(T.mem_Zs.mp (mem_filter.mp hw).1).2.1 (Or.inr ⟨i,h⟩)
  have hrX : r≠T.X i := fun h=>(T.mem_Zs.mp (mem_filter.mp hr).1).2.1 (Or.inr ⟨i,h⟩)
  have hzr : z≠r := by
    intro he; subst r
    have h1 := (mem_filter.mp hz).2
    have h2 := (mem_filter.mp hr).2
    omega
  have hwr : w≠r := by
    intro he; subst r
    have h1 := (mem_filter.mp hw).2
    have h2 := (mem_filter.mp hr).2
    omega
  have hba : b≠a := by
    intro he
    subst b
    let S : Finset V := {z,w,r,T.X i}
    have hS : S.card=4 := by simp [S,hzw,hzr,hzX,hwr,hwX,hrX]
    have hsub : S⊆G.neighborFinset (T.Y i a) := by
      intro x hx
      simp only [S,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl
      · exact (G.mem_neighborFinset _ _).mpr ha.symm
      · exact (G.mem_neighborFinset _ _).mpr hb.symm
      · exact (G.mem_neighborFinset _ _).mpr hbr
      · exact (G.mem_neighborFinset _ _).mpr (T.XY i a).symm
    have hh := card_le_card hsub
    rw [hS,hc _ _ (T.XY i a)] at hh
    omega
  have he := FinalTube.other_child a b hba
  rwa [he,G.adj_comm] at hbr

/-- Two blocks cannot have the same parity, as two triple vertices
would share the two remaining children in those branches. -/
theorem blocks_distinct_parity (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51) {i j : Fin 6} (hne : i≠j)
    (hi : T.Block i) (hj : T.Block j) : branchParity i≠branchParity j := by
  intro he
  obtain ⟨a,z,hz,w,hw,hzw,hza,hwa⟩ := hi
  obtain ⟨b,x,hx,y,hy,hxy,hxb,hyb⟩ := hj
  have hP := (T.actual_label_ledger hc hfar hg hm).2.2.2 (branchParity i)
  obtain ⟨r,s,hrs,hset⟩ := card_eq_two.mp hP
  have hr : r∈T.ParitySet (branchParity i) := by rw [hset]; simp
  have hs : s∈T.ParitySet (branchParity i) := by rw [hset]; simp
  obtain ⟨hr0,hrP⟩ := mem_filter.mp hr
  obtain ⟨hs0,hsP⟩ := mem_filter.mp hs
  have hri : i∈T.labels r := (qthree_label _ (T.outside_labels_independent hc hfar hg hm
    (mem_filter.mp hr0).1) (mem_filter.mp hr0).2 i).mpr hrP
  have hrj : j∈T.labels r := (qthree_label _ (T.outside_labels_independent hc hfar hg hm
    (mem_filter.mp hr0).1) (mem_filter.mp hr0).2 j).mpr (by rw [←he]; exact hrP)
  have hsi : i∈T.labels s := (qthree_label _ (T.outside_labels_independent hc hfar hg hm
    (mem_filter.mp hs0).1) (mem_filter.mp hs0).2 i).mpr hsP
  have hsj : j∈T.labels s := (qthree_label _ (T.outside_labels_independent hc hfar hg hm
    (mem_filter.mp hs0).1) (mem_filter.mp hs0).2 j).mpr (by rw [←he]; exact hsP)
  have hria := T.block_triple_other hc hz hw hzw hza hwa hr0 hri
  have hrjb := T.block_triple_other hc hx hy hxy hxb hyb hr0 hrj
  have hsia := T.block_triple_other hc hz hw hzw hza hwa hs0 hsi
  have hsjb := T.block_triple_other hc hx hy hxy hxb hyb hs0 hsj
  let p := Walk.cons hria (Walk.cons hsia.symm Walk.nil)
  let q := Walk.cons hrjb (Walk.cons hsjb.symm Walk.nil)
  have hp : p.IsPath := by simp [p,Walk.isPath_def,hria.ne,hsia.ne.symm,hrs]
  have hq : q.IsPath := by simp [q,Walk.isPath_def,hrjb.ne,hsjb.ne.symm,hrs]
  have he' := congrArg (fun w : G.Walk r s=>w.getVert 1)
    (short_paths_unique_g6 G hg hp hq (by simp [p,q]))
  have he'' : (i,a.rev)=(j,b.rev) := T.Yinj he'
  exact hne (congrArg Prod.fst he'')

end TubeFrame

/-- 51-edge cubic no-far graphs of girth at least six cannot contain
any six-cycle. All geometric assumptions have been extracted from
the actual graph, rather than supplied as a synthetic tube. -/
theorem no_six_cycle_51 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51) (C : Cycle6 G) : False := by
  obtain ⟨T⟩ := tube_frame_exists G hc hfar hg hm C
  have hM := (T.actual_label_ledger hc hfar hg hm).1
  obtain ⟨a,ha,b,hb,hab⟩ := T.intertype_edge hc hfar hg hm (by decide : (0:Fin 3)≠1)
  obtain ⟨c,hc',d,hd,hcd⟩ := T.intertype_edge hc hfar hg hm (by decide : (0:Fin 3)≠2)
  obtain ⟨e,he,f,hf,hef⟩ := T.intertype_edge hc hfar hg hm (by decide : (1:Fin 3)≠2)
  obtain ⟨i,hi,bi⟩ := T.pair_contact_block hc hfar hg hM (by decide : (0:Fin 3)≠1)
    (by decide : (0:Fin 3)≠2) (by decide : (1:Fin 3)≠2) ha hb hc' hd hab hcd
  obtain ⟨j,hj,bj⟩ := T.pair_contact_block hc hfar hg hM (by decide : (1:Fin 3)≠0)
    (by decide : (1:Fin 3)≠2) (by decide : (0:Fin 3)≠2) hb ha he hf hab.symm hef
  obtain ⟨k,hk,bk⟩ := T.pair_contact_block hc hfar hg hM (by decide : (2:Fin 3)≠0)
    (by decide : (2:Fin 3)≠1) (by decide : (0:Fin 3)≠1) hd hc' hf he hcd.symm hef.symm
  have hij : i≠j := fun h=>(by decide : (0:Fin 3)≠1) (hi.symm.trans ((congrArg branchType h).trans hj))
  have hik : i≠k := fun h=>(by decide : (0:Fin 3)≠2) (hi.symm.trans ((congrArg branchType h).trans hk))
  have hjk : j≠k := fun h=>(by decide : (1:Fin 3)≠2) (hj.symm.trans ((congrArg branchType h).trans hk))
  have p := T.blocks_distinct_parity hc hfar hg hm hij bi bj
  have q := T.blocks_distinct_parity hc hfar hg hm hik bi bk
  have r := T.blocks_distinct_parity hc hfar hg hm hjk bj bk
  have p' : (branchParity i).val≠(branchParity j).val := fun h=>p (Fin.ext h)
  have q' : (branchParity i).val≠(branchParity k).val := fun h=>q (Fin.ext h)
  have r' : (branchParity j).val≠(branchParity k).val := fun h=>r (Fin.ext h)
  have := (branchParity i).isLt
  have := (branchParity j).isLt
  have := (branchParity k).isLt
  omega

#print axioms TubeFrame.intertype_edge
#print axioms TubeFrame.pair_contact_block
#print axioms TubeFrame.blocks_distinct_parity
#print axioms no_six_cycle_51
end Erdos934Subcubic
