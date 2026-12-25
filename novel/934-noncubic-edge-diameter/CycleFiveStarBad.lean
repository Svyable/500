/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleFiveStarNear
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

include hc hf hm hg in
theorem label_ports_disjoint {c z w : V} (h : c∈T.Ones5)
    (hz : z∈T.star5 c) (hw : w∈T.star5 c) (hne : z≠w) :
    Disjoint (T.labels5 z) (T.labels5 w) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  obtain ⟨y,hy,he⟩ := T.mem_labels5.mp hi
  obtain ⟨y',hy',he'⟩ := T.mem_labels5.mp hj
  have hys := T.mem_starChild5.mpr ⟨z,hz,he.symm,T.mem_Y5s.mpr ⟨i,hy⟩⟩
  have hy's := T.mem_starChild5.mpr ⟨w,hw,he'.symm,T.mem_Y5s.mpr ⟨i,hy'⟩⟩
  obtain ⟨a,_,ha⟩ := T.star_label_unique hc hf hm hg h i
  have hey := (ha y ⟨hy,hys⟩).trans (ha y' ⟨hy',hy's⟩).symm
  subst y'
  obtain ⟨b,_,hb⟩ := T.star_port_unique hg h hys
  exact hne ((hb z ⟨hz,he.symm⟩).trans (hb w ⟨hw,he'.symm⟩).symm)

def LabelSplit5 (k : Fin 5) (A B : Finset (Fin 5)) : Prop :=
  A.card≤2 ∧ B.card≤2 ∧ k∉A ∧ k∉B ∧ Disjoint A B ∧
    (insert k (A∪B)=univ) ∧
    (∀ i : Fin 5,i∈insert k A ∨ i+1∈insert k A) ∧
    (∀ i : Fin 5,i∈insert k B ∨ i+1∈insert k B)
instance (k : Fin 5) (A B : Finset (Fin 5)) : Decidable (LabelSplit5 k A B) := by
  unfold LabelSplit5
  infer_instance

theorem split5_opposite : ∀ k : Fin 5,∀ A B : Finset (Fin 5),LabelSplit5 k A B→
    (k+1∈A ∧ k+4∈B) ∨ (k+1∈B ∧ k+4∈A) := by decide +kernel

theorem split5_remote : ∀ k k' : Fin 5,∀ A B : Finset (Fin 5),LabelSplit5 k' A B →
    ((k+1∈A ∧ k+4∈A) ∨ (k+1∈B ∧ k+4∈B)) →
    k'=k+2 ∨ k'=k+3 := by decide +kernel

theorem actual_star_split (s : Fin 4) :
    let c := (T.centerCoord hc hf hm hg s : V)
    ∃ a b : V,a≠b ∧ G.Adj c a ∧ G.Adj c b ∧ a∈T.Twos5 ∧ b∈T.Twos5 ∧
      T.star5 c={c,a,b} ∧
      LabelSplit5 (T.centerLabel5 hc hf hm hg s) (T.labels5 a) (T.labels5 b) := by
  dsimp only
  let c := (T.centerCoord hc hf hm hg s : V)
  let k := T.centerLabel5 hc hf hm hg s
  have hc' : c∈T.Ones5 := (T.centerCoord hc hf hm hg s).property
  have hcard := T.one5_two_neighbors hc hf hm hg hc'
  change (G.neighborFinset c∩T.Twos5).card=2 at hcard
  obtain ⟨a,b,hab,hset⟩ := card_eq_two.mp hcard
  have ha : a∈G.neighborFinset c∩T.Twos5 := by rw [hset]; simp
  have hb : b∈G.neighborFinset c∩T.Twos5 := by rw [hset]; simp
  have hea := (G.mem_neighborFinset _ _).mp (mem_inter.mp ha).1
  have heb := (G.mem_neighborFinset _ _).mp (mem_inter.mp hb).1
  have has := T.mem_star5.mpr (Or.inr ⟨hea,(mem_inter.mp ha).2⟩)
  have hbs := T.mem_star5.mpr (Or.inr ⟨heb,(mem_inter.mp hb).2⟩)
  have hcs := T.mem_star5.mpr (Or.inl rfl : c=c ∨ G.Adj c c ∧ c∈T.Twos5)
  have hstar : T.star5 c={c,a,b} := by rw [star5,hset]
  have hlabel : T.labels5 c={k} := by
    ext i
    rw [mem_singleton]
    exact T.centerLabel5_iff hc hf hm hg s i
  have hleA := T.label5_card_le hc hf hm hg a
  have hleB := T.label5_card_le hc hf hm hg b
  have hA := (mem_filter.mp (mem_inter.mp ha).2).2
  have hB := (mem_filter.mp (mem_inter.mp hb).2).2
  have hdisA := T.label_ports_disjoint hc hf hm hg hc' hcs has hea.ne
  have hdisB := T.label_ports_disjoint hc hf hm hg hc' hcs hbs heb.ne
  have hdis := T.label_ports_disjoint hc hf hm hg hc' has hbs hab
  have hkA : k∉T.labels5 a := fun hi=>(Finset.disjoint_left.mp hdisA) (by rw [hlabel]; simp) hi
  have hkB : k∉T.labels5 b := fun hi=>(Finset.disjoint_left.mp hdisB) (by rw [hlabel]; simp) hi
  have hcovA := T.outside5_cover hf (T.one_mem_outer hc') (T.two_mem_outer (mem_inter.mp ha).2) hea
  have hcovB := T.outside5_cover hf (T.one_mem_outer hc') (T.two_mem_outer (mem_inter.mp hb).2) heb
  have hcovA' : ∀ i : Fin 5,i∈insert k (T.labels5 a) ∨ i+1∈insert k (T.labels5 a) := by
    simpa only [hlabel,mem_union,mem_singleton,mem_insert] using hcovA
  have hcovB' : ∀ i : Fin 5,i∈insert k (T.labels5 b) ∨ i+1∈insert k (T.labels5 b) := by
    simpa only [hlabel,mem_union,mem_singleton,mem_insert] using hcovB
  have hall : insert k (T.labels5 a∪T.labels5 b)=univ := by
    ext i
    simp only [mem_univ,iff_true]
    obtain ⟨y,hy,hys⟩ := T.every_star_label hc hf hm hg hc' i
    obtain ⟨z,hz,he,_⟩ := T.mem_starChild5.mp hys
    have hil := T.mem_labels5.mpr ⟨y,hy,he.symm⟩
    rw [hstar] at hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · rw [hlabel,mem_singleton] at hil
      exact mem_insert.mpr (Or.inl hil)
    · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl hil)))
    · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inr hil)))
  exact ⟨a,b,hab,hea,heb,(mem_inter.mp ha).2,(mem_inter.mp hb).2,hstar,
    hleA.trans (by omega),hleB.trans (by omega),hkA,hkB,hdis,hall,hcovA',hcovB'⟩

include hc hf hm hg in
theorem two_leaf_not_adj {a b : V} (ha : a∈T.Twos5) (hb : b∈T.Twos5)
    (h : G.Adj a b) : False := by
  obtain ⟨c,hc',_⟩ := T.outer_star_unique hc hf hm hg (T.two_mem_outer ha)
  have hac := T.mem_star5.mp hc'.2
  rcases hac with hac|hac
  · subst a
    exact T.one_not_two hc'.1 ha
  · have hd := T.outer5_degree_budget hc (T.two_mem_outer ha)
    have h2 := (mem_filter.mp ha).2
    have hcard : (G.neighborFinset a∩T.O5s).card=1 := by
      change degIn G T.O5s a=1
      omega
    obtain ⟨d,hd'⟩ := card_eq_one.mp hcard
    have hcm : c∈G.neighborFinset a∩T.O5s :=
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hac.1.symm,T.one_mem_outer hc'.1⟩
    have hbm : b∈G.neighborFinset a∩T.O5s :=
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,T.two_mem_outer hb⟩
    rw [hd',mem_singleton] at hcm hbm
    have he := hbm.trans hcm.symm
    subst b
    exact T.one_not_two hc'.1 hb

include hc hf hm hg in
theorem child_label_eq {i j : Fin 5} {y : V} (hi : y∈T.children i) (hj : y∈T.children j) : i=j := by
  by_contra hne
  exact (Finset.disjoint_left.mp (T.no_shared_children_48 hc hf hm hg hne)) hi hj

include hc hf hm hg in
theorem child_not_CX5 {i : Fin 5} {y : V} (hy : y∈T.children i) : y∉T.CX5s := by
  intro hh
  exact (Finset.disjoint_left.mp (T.CX5Y5_disjoint hc hf hm hg)) hh (T.mem_Y5s.mpr ⟨i,hy⟩)

theorem child_not_O5 {i : Fin 5} {y : V} (hy : y∈T.children i) : y∉T.O5s :=
  fun h=>(T.mem_O5s.mp h).2.2 (T.mem_Y5s.mpr ⟨i,hy⟩)

include hc hf hm hg in
theorem X5_walk_child_one {i j : Fin 5} {y : V} (hy : y∈T.children j)
    (p : G.Walk (T.X i) y) (hp : p.length<2) : i=j := by
  cases p with
  | nil => exact (T.child_not_CX5 hc hf hm hg hy (T.X5_mem_CX i)).elim
  | cons e p =>
    cases p with
    | nil =>
      rcases T.X5_next e with he|he
      · exact (T.child_not_CX5 hc hf hm hg hy (he.symm ▸ T.C5_mem_CX i)).elim
      · exact T.child_label_eq hc hf hm hg he hy
    | cons e' p => simp only [Walk.length_cons] at hp; omega

include hc hf hm hg in
theorem C5_walk_child_two {i j : Fin 5} {y : V} (hy : y∈T.children j)
    (p : G.Walk (T.C i) y) (hp : p.length<3) : i=j := by
  cases p with
  | nil => exact (T.child_not_CX5 hc hf hm hg hy (T.C5_mem_CX i)).elim
  | @cons _ a _ e p =>
    simp only [Walk.length_cons] at hp
    rcases T.C5_next e with rfl|rfl|rfl
    · cases p with
      | nil => exact (T.child_not_CX5 hc hf hm hg hy (T.C5_mem_CX (i-1))).elim
      | cons e' p =>
        cases p with
        | nil => exact (T.child_not_CX5 hc hf hm hg hy (T.C5_step_core e')).elim
        | cons e'' p => simp only [Walk.length_cons] at hp; omega
    · cases p with
      | nil => exact (T.child_not_CX5 hc hf hm hg hy (T.C5_mem_CX (i+1))).elim
      | cons e' p =>
        cases p with
        | nil => exact (T.child_not_CX5 hc hf hm hg hy (T.C5_step_core e')).elim
        | cons e'' p => simp only [Walk.length_cons] at hp; omega
    · exact T.X5_walk_child_one hc hf hm hg hy p (by omega)

include hc hf hm hg in
theorem C5_walk_child_three {i j : Fin 5} {y : V} (hy : y∈T.children j)
    (p : G.Walk (T.C i) y) (hp : p.length<4) : j=i ∨ j=i-1 ∨ j=i+1 := by
  cases p with
  | nil => exact (T.child_not_CX5 hc hf hm hg hy (T.C5_mem_CX i)).elim
  | @cons _ a _ e p =>
    simp only [Walk.length_cons] at hp
    rcases T.C5_next e with rfl|rfl|rfl
    · exact Or.inr (Or.inl (T.C5_walk_child_two hc hf hm hg hy p (by omega)).symm)
    · exact Or.inr (Or.inr (T.C5_walk_child_two hc hf hm hg hy p (by omega)).symm)
    · cases p with
      | nil => exact (T.child_not_CX5 hc hf hm hg hy (T.X5_mem_CX i)).elim
      | @cons _ b _ e' p =>
        simp only [Walk.length_cons] at hp
        rcases T.X5_next e' with rfl|hb
        · exact Or.inl (T.C5_walk_child_two hc hf hm hg hy p (by omega)).symm
        · cases p with
          | nil => exact Or.inl (T.child_label_eq hc hf hm hg hb hy).symm
          | cons e'' p =>
            cases p with
            | nil => exact (T.no_Y5_edge hc hf hm hg (T.mem_Y5s.mpr ⟨i,hb⟩)
                (T.mem_Y5s.mpr ⟨j,hy⟩) e'').elim
            | cons e''' p => simp only [Walk.length_cons] at hp; omega

include hc hf hm hg in
theorem X5_walk_child_three {i j : Fin 5} {y : V} (hne : i≠j) (hy : y∈T.children j)
    (p : G.Walk (T.X i) y) (hp : p.length<4) :
    ∃ u∈T.children i,∃ v∈T.O5s,G.Adj u v ∧ G.Adj v y := by
  cases p with
  | nil => exact (T.child_not_CX5 hc hf hm hg hy (T.X5_mem_CX i)).elim
  | @cons _ a _ e p =>
    simp only [Walk.length_cons] at hp
    rcases T.X5_next e with rfl|ha
    · exact (hne (T.C5_walk_child_two hc hf hm hg hy p (by omega))).elim
    · cases p with
      | nil => exact (hne (T.child_label_eq hc hf hm hg ha hy)).elim
      | @cons _ b _ e' p =>
        simp only [Walk.length_cons] at hp
        rcases T.Y5_next hc hf hm hg (T.mem_Y5s.mpr ⟨i,ha⟩) e' with hb|⟨k,hk,rfl⟩
        · cases p with
          | nil => exact (T.child_not_O5 hy hb).elim
          | cons e'' p =>
            cases p with
            | nil => exact ⟨a,ha,b,hb,e',e''⟩
            | cons e''' p => simp only [Walk.length_cons] at hp; omega
        · have hik := T.child_label_eq hc hf hm hg ha hk
          subst k
          exact (hne (T.X5_walk_child_one hc hf hm hg hy p (by omega))).elim

include hc hf hm hg in
theorem X5_walk_outer_port {i : Fin 5} {c z : V} (h : c∈T.Ones5) (hz : z∈T.star5 c)
    (p : G.Walk (T.X i) z) (hp : p.length<4) :
    ∃ u∈T.children i,∃ v∈T.star5 c,G.Adj v u ∧ (v=z ∨ G.Adj v z) := by
  have hzO := T.star5_outer h hz
  have hn := (mem_sdiff.mp hzO).2
  cases p with
  | nil => exact (hn (T.mem_core5s.mpr (Or.inl (T.X5_mem_CX i)))).elim
  | @cons _ a _ e p =>
    simp only [Walk.length_cons] at hp
    rcases T.X5_next e with rfl|ha
    · exact (hn (T.C5_walk_two p (by omega))).elim
    · cases p with
      | nil => exact (hn (T.mem_core5s.mpr (Or.inr (T.mem_Y5s.mpr ⟨i,ha⟩)))).elim
      | @cons _ b _ e' p =>
        simp only [Walk.length_cons] at hp
        rcases T.Y5_next hc hf hm hg (T.mem_Y5s.mpr ⟨i,ha⟩) e' with hb|⟨k,_,rfl⟩
        · cases p with
          | nil => exact ⟨a,ha,b,hz,e'.symm,Or.inl rfl⟩
          | cons e'' p =>
            cases p with
            | nil => exact ⟨a,ha,b,T.star5_adj_closed hc hf hm hg h hz hb e''.symm,e'.symm,Or.inr e''⟩
            | cons e''' p => simp only [Walk.length_cons] at hp; omega
        · exact (hn (T.CX5_walk_one (T.X5_mem_CX k) p (by omega))).elim

/-- Two opposite leaf labels at a source star force the same two
labels to meet at the remote star of either bridge. -/
include hc hf hm hg in
theorem actual_bad_pair_port {c a b : V} (h : c∈T.Ones5) (ha : a∈T.star5 c)
    (hb : b∈T.star5 c) (ha2 : a∈T.Twos5) (hb2 : b∈T.Twos5) (hab : a≠b)
    {i j : Fin 5} (hi : i∈T.labels5 a) (hj : j∈T.labels5 b)
    (hij : j≠i ∧ j≠i-1 ∧ j≠i+1) :
    ∃ d∈T.Ones5,T.Bridge5 j c d ∧
      ∃ v∈T.star5 d,i∈T.labels5 v ∧ j∈T.labels5 v := by
  obtain ⟨y,hy,hey⟩ := T.mem_labels5.mp hj
  obtain ⟨x,hx,hex⟩ := T.mem_labels5.mp hi
  have hys := T.mem_starChild5.mpr ⟨b,hb,hey.symm,T.mem_Y5s.mpr ⟨j,hy⟩⟩
  have hxs := T.mem_starChild5.mpr ⟨a,ha,hex.symm,T.mem_Y5s.mpr ⟨i,hx⟩⟩
  have noPort : ∀ u∈T.children i,∀ v∈T.star5 c,G.Adj v u→v=a := by
    intro u hu v hv he
    have hus := T.mem_starChild5.mpr ⟨v,hv,he,T.mem_Y5s.mpr ⟨i,hu⟩⟩
    obtain ⟨z,_,hz⟩ := T.star_label_unique hc hf hm hg h i
    have hueq := (hz u ⟨hu,hus⟩).trans (hz x ⟨hx,hxs⟩).symm
    subst u
    obtain ⟨w,_,hw⟩ := T.star_port_unique hg h hxs
    exact (hw v ⟨hv,he⟩).trans (hw a ⟨ha,hex.symm⟩).symm
  obtain ⟨u,hu,v,hv,p,hp⟩ := near_edges G hf (T.CX i) hey
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
  rcases hu with hu|hu <;> subst u <;> rcases hv with hv|hv <;> subst v
  · rcases T.C5_walk_child_three hc hf hm hg hy p hp with hh|hh|hh
    · exact (hij.1 hh).elim
    · exact (hij.2.1 hh).elim
    · exact (hij.2.2 hh).elim
  · have hlabel := T.C5_walk_outer (T.two_mem_outer hb2) p hp
    obtain ⟨w,hw,he⟩ := T.mem_labels5.mp hlabel
    exact (hab (noPort w hw b hb he.symm).symm).elim
  · obtain ⟨w,hw,z,hz,hez,hezy⟩ := T.X5_walk_child_three hc hf hm hg hij.1.symm hy p hp
    obtain ⟨d,hd,_⟩ := T.outer_star_unique hc hf hm hg hz
    have hdne : c≠d := by
      intro he
      subst d
      have hza := noPort w hw z hd.2 hez.symm
      obtain ⟨l,_,hl⟩ := T.star_port_unique hg h hys
      have hzb := (hl z ⟨hd.2,hezy⟩).trans (hl b ⟨hb,hey.symm⟩).symm
      exact hab (hza.symm.trans hzb)
    exact ⟨d,hd.1,⟨hdne,y,hy,hys,T.mem_starChild5.mpr ⟨z,hd.2,hezy,T.mem_Y5s.mpr ⟨j,hy⟩⟩⟩,
      z,hd.2,T.mem_labels5.mpr ⟨w,hw,hez⟩,T.mem_labels5.mpr ⟨y,hy,hezy.symm⟩⟩
  · obtain ⟨w,hw,z,hz,hez,hzb⟩ := T.X5_walk_outer_port hc hf hm hg h hb p hp
    have hza := noPort w hw z hz hez
    subst z
    rcases hzb with h|h
    · exact (hab h).elim
    · exact (T.two_leaf_not_adj hc hf hm hg ha2 hb2 h).elim

theorem remote_center5 {k : Fin 5} (s : Fin 4) {v : V}
    (hv : v∈T.star5 (T.centerCoord hc hf hm hg s : V))
    (h1 : k+1∈T.labels5 v) (h4 : k+4∈T.labels5 v) :
    T.centerLabel5 hc hf hm hg s=k+2 ∨ T.centerLabel5 hc hf hm hg s=k+3 := by
  obtain ⟨a,b,_,_,_,_,_,hstar,hsplit⟩ := T.actual_star_split hc hf hm hg s
  rw [hstar] at hv
  simp only [mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl
  · have he := ((T.centerLabel5_iff hc hf hm hg s (k+1)).mp h1).trans
      ((T.centerLabel5_iff hc hf hm hg s (k+4)).mp h4).symm
    exact ((by decide : ∀ k : Fin 5,k+1≠k+4) k he).elim
  · exact split5_remote k _ _ _ hsplit (Or.inl ⟨h1,h4⟩)
  · exact split5_remote k _ _ _ hsplit (Or.inr ⟨h1,h4⟩)

theorem actual_match_badpair :
    CycleFiveWiring.BadPair (T.match5 hc hf hm hg) (T.centerLabel5 hc hf hm hg) := by
  intro s j hj
  let c := (T.centerCoord hc hf hm hg s : V)
  let k := T.centerLabel5 hc hf hm hg s
  have hc' : c∈T.Ones5 := (T.centerCoord hc hf hm hg s).property
  obtain ⟨a,b,hab,hea,heb,ha2,hb2,_,hsplit⟩ := T.actual_star_split hc hf hm hg s
  have ha : a∈T.star5 c := T.mem_star5.mpr (Or.inr ⟨hea,ha2⟩)
  have hb : b∈T.star5 c := T.mem_star5.mpr (Or.inr ⟨heb,hb2⟩)
  have h14 : (k+4≠k+1 ∧ k+4≠(k+1)-1 ∧ k+4≠(k+1)+1) :=
    (by decide : ∀ k : Fin 5,k+4≠k+1 ∧ k+4≠(k+1)-1 ∧ k+4≠(k+1)+1) k
  have h41 : (k+1≠k+4 ∧ k+1≠(k+4)-1 ∧ k+1≠(k+4)+1) :=
    (by decide : ∀ k : Fin 5,k+1≠k+4 ∧ k+1≠(k+4)-1 ∧ k+1≠(k+4)+1) k
  have hremote : ∃ d∈T.Ones5,T.Bridge5 (k+j) c d ∧
      ∃ v∈T.star5 d,k+1∈T.labels5 v ∧ k+4∈T.labels5 v := by
    rcases split5_opposite k _ _ hsplit with ⟨hA,hB⟩|⟨hB,hA⟩
    · rcases hj with rfl|rfl
      · obtain ⟨d,hd,he,v,hv,h4,h1⟩ :=
          T.actual_bad_pair_port hc hf hm hg hc' hb ha hb2 ha2 hab.symm hB hA h41
        exact ⟨d,hd,he,v,hv,h1,h4⟩
      · exact T.actual_bad_pair_port hc hf hm hg hc' ha hb ha2 hb2 hab hA hB h14
    · rcases hj with rfl|rfl
      · obtain ⟨d,hd,he,v,hv,h4,h1⟩ :=
          T.actual_bad_pair_port hc hf hm hg hc' ha hb ha2 hb2 hab hA hB h41
        exact ⟨d,hd,he,v,hv,h1,h4⟩
      · exact T.actual_bad_pair_port hc hf hm hg hc' hb ha hb2 ha2 hab.symm hB hA h14
  obtain ⟨d,hd,hbridge,v,hv,h1,h4⟩ := hremote
  let t := (T.centerCoord hc hf hm hg).symm ⟨d,hd⟩
  have htd : (T.centerCoord hc hf hm hg t : V)=d := by simp [t]
  have hb' : T.Bridge5 (k+j) c (T.centerCoord hc hf hm hg t : V) := by rw [htd]; exact hbridge
  have hmatch := (T.match5_bridge hc hf hm hg (k+j) s t).mp hb'
  have hv' : v∈T.star5 (T.centerCoord hc hf hm hg t : V) := by rw [htd]; exact hv
  have hres := T.remote_center5 hc hf hm hg t hv' h1 h4
  change T.centerLabel5 hc hf hm hg (CycleFiveWiring.partner (T.match5 hc hf hm hg (k+j)) s)=k+2 ∨
    T.centerLabel5 hc hf hm hg (CycleFiveWiring.partner (T.match5 hc hf hm hg (k+j)) s)=k+3
  rw [hmatch]
  exact hres

/-- The actual 48-edge cubic graph with no far pair cannot have a
girth-five cycle frame. This consumes only graph-derived scalar wiring rules. -/
include T hc hf hm hg in
theorem no_five_cycle_48 : False :=
  CycleFiveWiring.no_four_star_wiring (T.match5 hc hf hm hg) (T.centerLabel5 hc hf hm hg)
    (T.actual_match_cover hc hf hm hg) (T.actual_match_singleton hc hf hm hg)
    (T.actual_match_badpair hc hf hm hg)

#print axioms label_ports_disjoint
#print axioms actual_star_split
#print axioms split5_opposite
#print axioms split5_remote
#print axioms C5_walk_child_three
#print axioms X5_walk_child_three
#print axioms X5_walk_outer_port
#print axioms actual_bad_pair_port
#print axioms actual_match_badpair
#print axioms no_five_cycle_48
end Cycle5Frame
end Erdos934Subcubic
