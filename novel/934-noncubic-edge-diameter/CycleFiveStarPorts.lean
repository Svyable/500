/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleFiveStars

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace Cycle5Frame
variable (T : Cycle5Frame G)
variable (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
variable (hm : G.edgeFinset.card=48) (hg : GirthFive G)

def star5 (c : V) : Finset V := insert c (G.neighborFinset c∩T.Twos5)

theorem one_mem_outer {c : V} (h : c∈T.Ones5) : c∈T.O5s := (mem_filter.mp h).1
theorem two_mem_outer {c : V} (h : c∈T.Twos5) : c∈T.O5s := (mem_filter.mp h).1
theorem one_not_two {c : V} (h : c∈T.Ones5) : c∉T.Twos5 := by
  intro ht
  have h1 := (mem_filter.mp h).2
  have h2 := (mem_filter.mp ht).2
  omega

theorem mem_star5 {c z : V} : z∈T.star5 c ↔ z=c ∨ (G.Adj c z ∧ z∈T.Twos5) := by
  simp [star5]

theorem star5_outer {c z : V} (h : c∈T.Ones5) (hz : z∈T.star5 c) : z∈T.O5s := by
  rcases T.mem_star5.mp hz with rfl|hh
  · exact T.one_mem_outer h
  · exact T.two_mem_outer hh.2

include hc hf hm hg in
theorem outer_star_unique {z : V} (hz : z∈T.O5s) :
    ∃! c : V,c∈T.Ones5 ∧ z∈T.star5 c := by
  have hpart := (T.actual_star_graph hc hf hm hg).2.2.1
  rw [hpart,mem_union] at hz
  rcases hz with h1|h2
  · refine ⟨z,⟨h1,T.mem_star5.mpr (Or.inl rfl)⟩,?_⟩
    intro c h
    rcases T.mem_star5.mp h.2 with hh|hh
    · exact hh.symm
    · exact (T.one_not_two h1 hh.2).elim
  · have hcard := T.two5_one_neighbor hc hf hm hg h2
    change (G.neighborFinset z∩T.Ones5).card=1 at hcard
    obtain ⟨c,hcset⟩ := card_eq_one.mp hcard
    have hcm : c∈G.neighborFinset z∩T.Ones5 := by rw [hcset]; simp
    have hadj := (G.mem_neighborFinset _ _).mp (mem_inter.mp hcm).1
    refine ⟨c,⟨(mem_inter.mp hcm).2,T.mem_star5.mpr (Or.inr ⟨hadj.symm,h2⟩)⟩,?_⟩
    intro d hd
    rcases T.mem_star5.mp hd.2 with he|he
    · subst d
      exact (T.one_not_two hd.1 h2).elim
    · have hdm : d∈G.neighborFinset z∩T.Ones5 :=
        mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.1.symm,hd.1⟩
      simpa [hcset] using hdm

include hc hf hm hg in
theorem star5_adj_closed {c z w : V} (h : c∈T.Ones5) (hz : z∈T.star5 c)
    (hw : w∈T.O5s) (he : G.Adj z w) : w∈T.star5 c := by
  rcases T.mem_star5.mp hz with rfl|hh
  · exact T.mem_star5.mpr (Or.inr ⟨he,T.one5_neighbor_two hc hf hm hg h hw he⟩)
  · have hdc := T.outer5_degree_budget hc (T.two_mem_outer hh.2)
    have h2 := (mem_filter.mp hh.2).2
    have hcard : (G.neighborFinset z∩T.O5s).card=1 := by
      change degIn G T.O5s z=1
      omega
    obtain ⟨d,hd⟩ := card_eq_one.mp hcard
    have hcm : c∈G.neighborFinset z∩T.O5s :=
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hh.1.symm,T.one_mem_outer h⟩
    have hwm : w∈G.neighborFinset z∩T.O5s :=
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he,hw⟩
    rw [hd,mem_singleton] at hcm hwm
    exact T.mem_star5.mpr (Or.inl (hwm.trans hcm.symm))

include hc hf hm hg in
theorem star5_card {c : V} (h : c∈T.Ones5) : (T.star5 c).card=3 := by
  unfold star5
  have hn : c∉G.neighborFinset c∩T.Twos5 := fun he=>((G.mem_neighborFinset _ _).mp (mem_inter.mp he).1).ne rfl
  rw [card_insert_of_notMem hn]
  have hcard := T.one5_two_neighbors hc hf hm hg h
  change (G.neighborFinset c∩T.Twos5).card=2 at hcard
  omega

def starChild5 (c : V) : Finset V := (T.star5 c).biUnion (fun z=>G.neighborFinset z∩T.Y5s)

theorem mem_starChild5 {c y : V} :
    y∈T.starChild5 c ↔ ∃ z∈T.star5 c,G.Adj z y ∧ y∈T.Y5s := by
  simp [starChild5,mem_biUnion,mem_inter]

include hg in
theorem star_children_disjoint {c : V} (h : c∈T.Ones5) :
    ((T.star5 c):Set V).PairwiseDisjoint (fun z=>G.neighborFinset z∩T.Y5s) := by
  intro z hz w hw hne
  change Disjoint (G.neighborFinset z∩T.Y5s) (G.neighborFinset w∩T.Y5s)
  rw [Finset.disjoint_left]
  intro y hy hy'
  have hzy := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
  have hwy := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy').1
  have hyY := (mem_inter.mp hy).2
  let p := Walk.cons hzy (Walk.cons hwy.symm Walk.nil)
  have hp : p.IsPath := by simp [p,Walk.isPath_def,hzy.ne,hwy.ne.symm,hne]
  have hyc : y≠c := by
    intro he
    subst y
    exact (T.mem_O5s.mp (T.one_mem_outer h)).2.2 hyY
  rcases T.mem_star5.mp hz with rfl|hz' <;> rcases T.mem_star5.mp hw with rfl|hw'
  · exact hne rfl
  · let q := Walk.cons hw'.1 Walk.nil
    have hq : q.IsPath := by simp [q,Walk.isPath_def,hw'.1.ne]
    have he := short_paths_unique_g5 G hg hp hq (by change 2+1≤4; decide)
    have hl := congrArg Walk.length he
    simp [p,q] at hl
  · let q := Walk.cons hz'.1.symm Walk.nil
    have hq : q.IsPath := by simp [q,Walk.isPath_def,hne]
    have he := short_paths_unique_g5 G hg hp hq (by change 2+1≤4; decide)
    have hl := congrArg Walk.length he
    simp [p,q] at hl
  · let q := Walk.cons hz'.1.symm (Walk.cons hw'.1 Walk.nil)
    have hq : q.IsPath := by simp [q,Walk.isPath_def,hz'.1.ne.symm,hw'.1.ne,hne]
    have he := short_paths_unique_g5 G hg hp hq (by change 2+2≤4; decide)
    have hx := congrArg (fun r : G.Walk z w=>r.getVert 1) he
    exact hyc hx

include hc hf hm hg in
theorem starChild5_card {c : V} (h : c∈T.Ones5) : (T.starChild5 c).card=5 := by
  rw [starChild5,card_biUnion (T.star_children_disjoint hg h),star5,
    sum_insert (fun hm=>((G.mem_neighborFinset _ _).mp (mem_inter.mp hm).1).ne rfl)]
  have h1 := (mem_filter.mp h).2
  change (G.neighborFinset c∩T.Y5s).card=1 at h1
  have hh : ∀ z∈G.neighborFinset c∩T.Twos5,(G.neighborFinset z∩T.Y5s).card=2 :=
    fun z hz=>(mem_filter.mp (mem_inter.mp hz).2).2
  rw [h1,sum_congr rfl hh,sum_const,nsmul_eq_mul]
  have hcard := T.one5_two_neighbors hc hf hm hg h
  change (G.neighborFinset c∩T.Twos5).card=2 at hcard
  rw [hcard]
  decide

include hc hf hm hg in
theorem Y5_next {y z : V} (hy : y∈T.Y5s) (he : G.Adj y z) :
    z∈T.O5s ∨ ∃ i : Fin 5,y∈T.children i ∧ z=T.X i := by
  by_cases hz : z∈T.O5s
  · exact Or.inl hz
  · right
    have hact := adj_active G he
    by_cases hcore : z∈T.CX5s
    · rcases T.mem_CX5s.mp hcore with ⟨i,rfl⟩|⟨i,rfl⟩
      · have hCX := T.C5_step_core he.symm
        exact ((Finset.disjoint_left.mp (T.CX5Y5_disjoint hc hf hm hg)) hCX hy).elim
      · rcases T.X5_next he.symm with he'|he'
        · have hCX := T.C5_mem_CX i
          rw [←he'] at hCX
          exact ((Finset.disjoint_left.mp (T.CX5Y5_disjoint hc hf hm hg)) hCX hy).elim
        · exact ⟨i,he',rfl⟩
    · have hy' : z∈T.Y5s := by
        by_contra hn
        exact hz (T.mem_O5s.mpr ⟨hact,hcore,hn⟩)
      exact (T.no_Y5_edge hc hf hm hg hy hy' he).elim

include hc hf hm hg in
theorem X5_walk_star {i : Fin 5} {c z : V} (h : c∈T.Ones5) (hz : z∈T.star5 c)
    (w : G.Walk (T.X i) z) (hw : w.length<4) :
    ∃ y∈T.children i,y∈T.starChild5 c := by
  have hout := T.star5_outer h hz
  have hcore : z∉T.core5s := (mem_sdiff.mp hout).2
  cases w with
  | nil => exact (hcore (T.mem_core5s.mpr (Or.inl (T.X5_mem_CX i)))).elim
  | @cons _ a _ e w =>
    simp only [Walk.length_cons] at hw
    rcases T.X5_next e with rfl|ha
    · exact (hcore (T.C5_walk_two w (by omega))).elim
    · cases w with
      | nil => exact (hcore (T.mem_core5s.mpr (Or.inr (T.mem_Y5s.mpr ⟨i,ha⟩)))).elim
      | @cons _ b _ e' w =>
        simp only [Walk.length_cons] at hw
        rcases T.Y5_next hc hf hm hg (T.mem_Y5s.mpr ⟨i,ha⟩) e' with hb|⟨j,_,rfl⟩
        · refine ⟨a,ha,T.mem_starChild5.mpr ⟨b,?_,e'.symm,T.mem_Y5s.mpr ⟨i,ha⟩⟩⟩
          cases w with
          | nil => exact hz
          | cons e'' w =>
            cases w with
            | nil => exact T.star5_adj_closed hc hf hm hg h hz hb e''.symm
            | cons e''' w => simp only [Walk.length_cons] at hw; omega
        · exact (hcore (T.CX5_walk_one (T.X5_mem_CX j) w (by omega))).elim

theorem C5_walk_star {i : Fin 5} {c z : V} (h : c∈T.Ones5) (hz : z∈T.star5 c)
    (w : G.Walk (T.C i) z) (hw : w.length<4) :
    ∃ y∈T.children i,y∈T.starChild5 c := by
  have hout := T.star5_outer h hz
  rcases T.C5_walk_three w hw with he|⟨y,hy,he⟩
  · exact ((mem_sdiff.mp hout).2 he).elim
  · exact ⟨y,hy,T.mem_starChild5.mpr ⟨z,hz,he.symm,T.mem_Y5s.mpr ⟨i,hy⟩⟩⟩

include hc hf hm hg in
theorem every_star_label {c : V} (h : c∈T.Ones5) (i : Fin 5) :
    ∃ y∈T.children i,y∈T.starChild5 c := by
  have hdeg := T.one5_two_neighbors hc hf hm hg h
  change (G.neighborFinset c∩T.Twos5).card=2 at hdeg
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0<(G.neighborFinset c∩T.Twos5).card)
  have he := (G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1
  have hzc := T.mem_star5.mpr (Or.inr ⟨he,(mem_inter.mp hz).2⟩)
  have hcc : c∈T.star5 c := T.mem_star5.mpr (Or.inl rfl)
  obtain ⟨a,ha,b,hb,w,hw⟩ := near_edges G hf (T.CX i) he
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  rcases ha with ha|ha <;> subst a <;> rcases hb with hb|hb <;> subst b
  · exact T.C5_walk_star h hcc w hw
  · exact T.C5_walk_star h hzc w hw
  · exact T.X5_walk_star hc hf hm hg h hcc w hw
  · exact T.X5_walk_star hc hf hm hg h hzc w hw

#print axioms outer_star_unique
#print axioms star5_adj_closed
#print axioms star5_card
#print axioms star_children_disjoint
#print axioms starChild5_card
#print axioms Y5_next
#print axioms X5_walk_star
#print axioms C5_walk_star
#print axioms every_star_label
end Cycle5Frame
end Erdos934Subcubic
