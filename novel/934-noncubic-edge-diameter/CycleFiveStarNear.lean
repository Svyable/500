/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CycleFiveStarMatching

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

theorem outer5_next {z x : V} (hz : z∈T.O5s) (he : G.Adj z x) :
    x∈T.O5s ∨ x∈T.Y5s := by
  have hh := (G.mem_neighborFinset _ _).mpr he
  rw [T.outer5_neighbor_partition hz,mem_union] at hh
  rcases hh with h|h
  · exact Or.inr (mem_inter.mp h).2
  · exact Or.inl (mem_inter.mp h).2

include hc hf hm hg in
theorem star5_same {c d z : V} (hc' : c∈T.Ones5) (hd' : d∈T.Ones5)
    (hz : z∈T.star5 c) (hz' : z∈T.star5 d) : c=d := by
  obtain ⟨a,_,ha⟩ := T.outer_star_unique hc hf hm hg (T.star5_outer hc' hz)
  exact (ha c ⟨hc',hz⟩).trans (ha d ⟨hd',hz'⟩).symm

/- A short walk across distinct stars must use one bridge and at
least one of its two ports is an original endpoint of the walk. -/
include hc hf hm hg in
theorem star5_cross_walk {c d z w : V} (hc' : c∈T.Ones5) (hd' : d∈T.Ones5)
    (hz : z∈T.star5 c) (hw : w∈T.star5 d)
    (p : G.Walk z w) (hp : p.length<4) :
    c=d ∨ ∃ y∈T.starChild5 c,y∈T.starChild5 d ∧ (G.Adj z y ∨ G.Adj w y) := by
  have hzO := T.star5_outer hc' hz
  have hwO := T.star5_outer hd' hw
  cases p with
  | nil => exact Or.inl (T.star5_same hc hf hm hg hc' hd' hz hw)
  | @cons _ a _ e p =>
    simp only [Walk.length_cons] at hp
    rcases T.outer5_next hzO e with haO|haY
    · have ha := T.star5_adj_closed hc hf hm hg hc' hz haO e
      cases p with
      | nil => exact Or.inl (T.star5_same hc hf hm hg hc' hd' ha hw)
      | @cons _ b _ e' p =>
        simp only [Walk.length_cons] at hp
        rcases T.outer5_next haO e' with hbO|hbY
        · have hb := T.star5_adj_closed hc hf hm hg hc' ha hbO e'
          cases p with
          | nil => exact Or.inl (T.star5_same hc hf hm hg hc' hd' hb hw)
          | cons e'' p =>
            cases p with
            | nil => exact Or.inl (T.star5_same hc hf hm hg hc' hd'
                (T.star5_adj_closed hc hf hm hg hc' hb hwO e'') hw)
            | cons e''' p => simp only [Walk.length_cons] at hp; omega
        · cases p with
          | nil => exact ((T.mem_O5s.mp hwO).2.2 hbY).elim
          | cons e'' p =>
            cases p with
            | nil => exact Or.inr ⟨b,T.mem_starChild5.mpr ⟨a,ha,e',hbY⟩,
                T.mem_starChild5.mpr ⟨_,hw,e''.symm,hbY⟩,Or.inr e''.symm⟩
            | cons e''' p => simp only [Walk.length_cons] at hp; omega
    · have hac := T.mem_starChild5.mpr ⟨z,hz,e,haY⟩
      cases p with
      | nil => exact ((T.mem_O5s.mp hwO).2.2 haY).elim
      | @cons _ b _ e' p =>
        simp only [Walk.length_cons] at hp
        rcases T.Y5_next hc hf hm hg haY e' with hbO|⟨j,_,rfl⟩
        · cases p with
          | nil => exact Or.inr ⟨a,hac,T.mem_starChild5.mpr ⟨_,hw,e'.symm,haY⟩,Or.inl e⟩
          | cons e'' p =>
            cases p with
            | nil =>
              have hb := T.star5_adj_closed hc hf hm hg hd' hw hbO e''.symm
              exact Or.inr ⟨a,hac,T.mem_starChild5.mpr ⟨b,hb,e'.symm,haY⟩,Or.inl e⟩
            | cons e''' p => simp only [Walk.length_cons] at hp; omega
        · exact ((mem_sdiff.mp hwO).2 (T.CX5_walk_one (T.X5_mem_CX j) p (by omega))).elim

include hc hf hm hg in
theorem one5_has_leaf {c : V} (h : c∈T.Ones5) : ∃ z∈T.star5 c,G.Adj c z := by
  have hd := T.one5_two_neighbors hc hf hm hg h
  change (G.neighborFinset c∩T.Twos5).card=2 at hd
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0<(G.neighborFinset c∩T.Twos5).card)
  have he := (G.mem_neighborFinset _ _).mp (mem_inter.mp hz).1
  exact ⟨z,T.mem_star5.mpr (Or.inr ⟨he,(mem_inter.mp hz).2⟩),he⟩

include hc hf hm hg in
theorem bridge_cover_actual {c d : V} (hc' : c∈T.Ones5) (hd' : d∈T.Ones5)
    (hne : c≠d) : ∃ i : Fin 5,T.Bridge5 i c d := by
  obtain ⟨z,hz,he⟩ := T.one5_has_leaf hc hf hm hg hc'
  obtain ⟨w,hw,he'⟩ := T.one5_has_leaf hc hf hm hg hd'
  have hcc := T.mem_star5.mpr (Or.inl rfl : c=c ∨ G.Adj c c ∧ c∈T.Twos5)
  have hdd := T.mem_star5.mpr (Or.inl rfl : d=d ∨ G.Adj d d ∧ d∈T.Twos5)
  obtain ⟨a,ha,b,hb,p,hp⟩ := near_edges G hf he he'
  have ha' : a∈T.star5 c := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl <;> assumption
  have hb' : b∈T.star5 d := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hb
    rcases hb with rfl|rfl <;> assumption
  rcases T.star5_cross_walk hc hf hm hg hc' hd' ha' hb' p hp with h|⟨y,hy,hy',_⟩
  · exact (hne h).elim
  · obtain ⟨_,_,_,hY⟩ := T.mem_starChild5.mp hy
    obtain ⟨i,hi⟩ := T.mem_Y5s.mp hY
    exact ⟨i,hne,y,hi,hy,hy'⟩

theorem actual_match_cover : CycleFiveWiring.Cover (T.match5 hc hf hm hg) := by
  intro k
  let s : Fin 4 := 0
  let t := CycleFiveWiring.partner k s
  have hne : (T.centerCoord hc hf hm hg s : V)≠(T.centerCoord hc hf hm hg t : V) := by
    intro he
    have hh := (T.centerCoord hc hf hm hg).injective (Subtype.ext he)
    exact CycleFiveWiring.partner_ne k s hh.symm
  obtain ⟨i,hi⟩ := T.bridge_cover_actual hc hf hm hg
    (T.centerCoord hc hf hm hg s).property (T.centerCoord hc hf hm hg t).property hne
  have hmatch := (T.match5_bridge hc hf hm hg i s t).mp hi
  obtain ⟨l,_,hl⟩ := CycleFiveWiring.partner_exhaustive s t (fun he=>CycleFiveWiring.partner_ne k s he.symm)
  have he := (hl _ hmatch).trans (hl k rfl).symm
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩

include hc hf hm hg in
theorem center_label_unique {c : V} (h : c∈T.Ones5) :
    ∃! i : Fin 5,i∈T.labels5 c := by
  have hp := (mem_filter.mp h).2
  change (G.neighborFinset c∩T.Y5s).card=1 at hp
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0<(G.neighborFinset c∩T.Y5s).card)
  obtain ⟨i,hi⟩ := T.mem_Y5s.mp (mem_inter.mp hy).2
  have hil := T.mem_labels5.mpr ⟨y,hi,((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1).symm⟩
  have hle := T.label5_card_le hc hf hm hg c
  have hcard : (T.labels5 c).card=1 := by
    change (T.labels5 c).card≤(G.neighborFinset c∩T.Y5s).card at hle
    have hpos := card_pos.mpr ⟨i,hil⟩
    omega
  obtain ⟨j,hj⟩ := card_eq_one.mp hcard
  exact ⟨j,by rw [hj]; simp,fun k hk=>by simpa [hj] using hk⟩

noncomputable def centerLabel5 (s : Fin 4) : Fin 5 :=
  Classical.choose (ExistsUnique.exists (T.center_label_unique hc hf hm hg
    (T.centerCoord hc hf hm hg s).property))

theorem centerLabel5_iff (s : Fin 4) (i : Fin 5) :
    i∈T.labels5 (T.centerCoord hc hf hm hg s : V) ↔ i=T.centerLabel5 hc hf hm hg s := by
  have hs := Classical.choose_spec (ExistsUnique.exists (T.center_label_unique hc hf hm hg
    (T.centerCoord hc hf hm hg s).property))
  change T.centerLabel5 hc hf hm hg s∈T.labels5 (T.centerCoord hc hf hm hg s : V) at hs
  obtain ⟨j,_,hj⟩ := T.center_label_unique hc hf hm hg (T.centerCoord hc hf hm hg s).property
  exact ⟨fun h=>(hj i h).trans (hj _ hs).symm,fun h=>h.symm ▸ hs⟩

/- If the sole shared bridge is attached to a leaf, the other
center-leaf edge contains neither attachment endpoint. -/
include hc hf hm hg in
theorem other_leaf_edge {c y : V} (h : c∈T.Ones5) (hy : y∈T.starChild5 c) : ∃ z∈T.star5 c,G.Adj c z ∧ ¬G.Adj z y := by
  have hcard := T.one5_two_neighbors hc hf hm hg h
  change (G.neighborFinset c∩T.Twos5).card=2 at hcard
  obtain ⟨a,b,hab,hset⟩ := card_eq_two.mp hcard
  have ha : a∈G.neighborFinset c∩T.Twos5 := by rw [hset]; simp
  have hb : b∈G.neighborFinset c∩T.Twos5 := by rw [hset]; simp
  have hea := (G.mem_neighborFinset _ _).mp (mem_inter.mp ha).1
  have heb := (G.mem_neighborFinset _ _).mp (mem_inter.mp hb).1
  have has := T.mem_star5.mpr (Or.inr ⟨hea,(mem_inter.mp ha).2⟩)
  have hbs := T.mem_star5.mpr (Or.inr ⟨heb,(mem_inter.mp hb).2⟩)
  by_cases hay : G.Adj a y
  · have hby : ¬G.Adj b y := by
      intro hby
      obtain ⟨v,_,hv⟩ := T.star_port_unique hg h hy
      exact hab ((hv a ⟨has,hay⟩).trans (hv b ⟨hbs,hby⟩).symm)
    exact ⟨b,hbs,heb,hby⟩
  · exact ⟨a,has,hea,hay⟩

theorem actual_match_singleton :
    CycleFiveWiring.Singleton (T.match5 hc hf hm hg) (T.centerLabel5 hc hf hm hg) := by
  intro i hi s
  let t := CycleFiveWiring.partner (T.match5 hc hf hm hg i) s
  let c := (T.centerCoord hc hf hm hg s : V)
  let d := (T.centerCoord hc hf hm hg t : V)
  have hc' : c∈T.Ones5 := (T.centerCoord hc hf hm hg s).property
  have hd' : d∈T.Ones5 := (T.centerCoord hc hf hm hg t).property
  have hb : T.Bridge5 i c d := (T.match5_bridge hc hf hm hg i s t).mpr rfl
  obtain ⟨hne,y,hy,hyc,hyd⟩ := hb
  by_contra! hbad
  have hcy : ¬G.Adj c y := by
    intro he
    have hil := T.mem_labels5.mpr ⟨y,hy,he.symm⟩
    exact hbad.1 ((T.centerLabel5_iff hc hf hm hg s i).mp hil).symm
  have hdy : ¬G.Adj d y := by
    intro he
    have hil := T.mem_labels5.mpr ⟨y,hy,he.symm⟩
    exact hbad.2 ((T.centerLabel5_iff hc hf hm hg t i).mp hil).symm
  obtain ⟨z,hz,hez,hzy⟩ := T.other_leaf_edge hc hf hm hg hc' hyc
  obtain ⟨w,hw,hew,hwy⟩ := T.other_leaf_edge hc hf hm hg hd' hyd
  obtain ⟨a,ha,b,hb,p,hp⟩ := near_edges G hf hez hew
  have ha' : a∈T.star5 c := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl
    · exact T.mem_star5.mpr (Or.inl rfl)
    · exact hz
  have hb' : b∈T.star5 d := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hb
    rcases hb with rfl|rfl
    · exact T.mem_star5.mpr (Or.inl rfl)
    · exact hw
  rcases T.star5_cross_walk hc hf hm hg hc' hd' ha' hb' p hp with h|⟨u,huc,hud,hu⟩
  · exact hne h
  · obtain ⟨_,_,_,huY⟩ := T.mem_starChild5.mp huc
    obtain ⟨j,hj⟩ := T.mem_Y5s.mp huY
    have hbJ : T.Bridge5 j c d := ⟨hne,u,hj,huc,hud⟩
    have hmatchJ := (T.match5_bridge hc hf hm hg j s t).mp hbJ
    have hst : s≠t := fun h=>CycleFiveWiring.partner_ne (T.match5 hc hf hm hg i) s h.symm
    obtain ⟨k,_,hk⟩ := CycleFiveWiring.partner_exhaustive s t hst
    have hmi : T.match5 hc hf hm hg j=T.match5 hc hf hm hg i :=
      (hk _ hmatchJ).trans (hk _ rfl).symm
    change ((univ : Finset (Fin 5)).filter (fun j=>T.match5 hc hf hm hg j=T.match5 hc hf hm hg i)).card=1 at hi
    obtain ⟨l,hl⟩ := card_eq_one.mp hi
    have him : i∈(univ : Finset (Fin 5)).filter (fun j=>T.match5 hc hf hm hg j=T.match5 hc hf hm hg i) :=
      mem_filter.mpr ⟨mem_univ _,rfl⟩
    have hjm : j∈(univ : Finset (Fin 5)).filter (fun j=>T.match5 hc hf hm hg j=T.match5 hc hf hm hg i) :=
      mem_filter.mpr ⟨mem_univ _,hmi⟩
    rw [hl,mem_singleton] at him hjm
    have hji := hjm.trans him.symm
    rw [hji] at hj
    obtain ⟨v,_,hv⟩ := T.star_label_unique hc hf hm hg hc' i
    have hueq := (hv u ⟨hj,huc⟩).trans (hv y ⟨hy,hyc⟩).symm
    subst u
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> tauto

#print axioms star5_cross_walk
#print axioms bridge_cover_actual
#print axioms actual_match_cover
#print axioms center_label_unique
#print axioms centerLabel5_iff
#print axioms actual_match_singleton
end Cycle5Frame
end Erdos934Subcubic
