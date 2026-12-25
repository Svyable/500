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

def GirthSeven : Prop := ∀ {a : V} (w : G.Walk a a),w.IsCycle → 7≤w.length

theorem short_paths_unique_g7 (hg : GirthSeven G) {a b : V} {p q : G.Walk a b}
    (hp : p.IsPath) (hq : q.IsPath) (hlen : p.length+q.length≤6) : p=q := by
  by_contra h
  obtain ⟨v,_,_,w,hw,hwlen⟩ := hp.exists_isCycle_length_le_add_of_ne hq h
  have hh := hg w hw
  omega

theorem getVert_concat_at_g7 {a b c : V} (p : G.Walk a b) (h : G.Adj b c) (i : ℕ) (hi : i=p.length) : (p.concat h).getVert i=b := by
  subst i
  rw [Walk.concat_eq_append,Walk.getVert_append'] <;> simp [Walk.getVert_length]

theorem active_reachable_any (hf : ¬HasFarEdges G 4) {a x : V}
    (ha : a∈active G) (hx : x∈active G) : G.Reachable a x := by
  obtain ⟨b,hb⟩ := card_pos.mp (mem_filter.mp ha).2
  exact edge_active_reachable G hf ((G.mem_neighborFinset a b).mp hb) hx

theorem active_dist_le_five (hf : ¬HasFarEdges G 4) {a x : V}
    (ha : a∈active G) (hx : x∈active G) : G.dist a x≤5 := by
  obtain ⟨b,hb⟩ := card_pos.mp (mem_filter.mp ha).2
  have hab := (G.mem_neighborFinset a b).mp hb
  have h := edgeDepth_le_four G hf hab hx
  have hh := hab.diff_dist_adj (u:=x)
  rw [G.dist_comm (u:=x) (v:=a),G.dist_comm (u:=x) (v:=b)] at hh
  unfold edgeDepth at h
  omega

/-- Every depth-three vertex has exactly one first-step label in
girth seven, since two distinct shortest paths have total length six. -/
theorem depth_three_label_card (hg : GirthSeven G) {a x : V} (hx : x∈layer G a 3) :
    (labels G a x).card=1 := by
  have hd := ((mem_layer G).mp hx).2
  have hn := label_nonempty G (by omega : 0<G.dist a x)
  have hle : (labels G a x).card≤1 := by
    rw [card_le_one]
    intro b hb c hc
    obtain ⟨hab,hb2⟩ := (mem_labels G).mp hb
    obtain ⟨hac,hc2⟩ := (mem_labels G).mp hc
    obtain ⟨p,hp⟩ := (Reachable.of_dist_ne_zero (by omega : G.dist b x≠0)).exists_walk_length_eq_dist
    obtain ⟨q,hq⟩ := (Reachable.of_dist_ne_zero (by omega : G.dist c x≠0)).exists_walk_length_eq_dist
    have hp' : (Walk.cons hab p).IsPath := (Walk.cons hab p).isPath_of_length_eq_dist
      (by change p.length+1=G.dist a x; omega)
    have hq' : (Walk.cons hac q).IsPath := (Walk.cons hac q).isPath_of_length_eq_dist
      (by change q.length+1=G.dist a x; omega)
    have hh := congrArg (fun w : G.Walk a x=>w.getVert 1)
      (short_paths_unique_g7 G hg hp' hq' (by change p.length+1+(q.length+1)≤6; omega))
    simpa only [Walk.getVert_cons_succ,Walk.getVert_zero] using hh
  have := card_pos.mpr hn
  omega

/-- At depth four the first-step labels and depth-three parents
are in exact bijection: neither side can merge paths in girth seven. -/
theorem depth_four_label_eq_parent (hg : GirthSeven G) {a x : V} (hx : x∈layer G a 4) :
    (labels G a x).card=(parents G a x 3).card := by
  classical
  let P := parents G a x 3
  let L := labels G a x
  have hchoose : ∀ y : V,∃ b,y∈P→b∈labels G a y := by
    intro y
    by_cases hy : y∈P
    · have hy3 := ((mem_layer G).mp ((mem_parents G).mp hy).2).2
      obtain ⟨b,hb⟩ := label_nonempty G (by omega : 0<G.dist a y)
      exact ⟨b,fun _=>hb⟩
    · exact ⟨a,fun h=>(hy h).elim⟩
  choose f hf using hchoose
  have hdx := ((mem_layer G).mp hx).2
  have hforward : ∀ y∈P,f y∈L := by
    intro y hy
    have hf' := hf y hy
    obtain ⟨hab,hfy⟩ := (mem_labels G).mp hf'
    obtain ⟨hxy,hy3⟩ := (mem_parents G).mp hy
    have hy3' := ((mem_layer G).mp hy3).2
    have hh := hxy.diff_dist_adj (u:=f y)
    have ha := hab.diff_dist_adj (u:=x)
    rw [G.dist_comm (u:=x) (v:=a),G.dist_comm (u:=x) (v:=f y),hdx] at ha
    exact (mem_labels G).mpr ⟨hab,by omega⟩
  have him : P.image f=L := by
    ext b
    constructor
    · rintro hb
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      exact hforward y hy
    · intro hb
      obtain ⟨hab,hb3⟩ := (mem_labels G).mp hb
      obtain ⟨y,hxy,hy⟩ := predecessor G (by omega : 0<G.dist b x)
      have h1 := hxy.diff_dist_adj (u:=a)
      have h2 := hab.diff_dist_adj (u:=y)
      rw [hdx] at h1
      rw [G.dist_comm (u:=y) (v:=a),G.dist_comm (u:=y) (v:=b)] at h2
      have hyP : y∈P := (mem_parents G).mpr ⟨hxy,(mem_layer G).mpr
        ⟨adj_active G hxy,by omega⟩⟩
      have hb' : b∈labels G a y := (mem_labels G).mpr ⟨hab,by omega⟩
      have hc := depth_three_label_card G hg ((mem_parents G).mp hyP).2
      have hun := card_le_one.mp (by omega : (labels G a y).card≤1)
      exact mem_image.mpr ⟨y,hyP,hun (f y) (hf y hyP) b hb'⟩
  have hinj : Set.InjOn f (P:Set V) := by
    intro y hy z hz he
    obtain ⟨hby,hdy⟩ := (mem_labels G).mp (hf y hy)
    obtain ⟨hbz,hdz⟩ := (mem_labels G).mp (hf z hz)
    have hy3 := ((mem_layer G).mp ((mem_parents G).mp hy).2).2
    have hz3 := ((mem_layer G).mp ((mem_parents G).mp hz).2).2
    obtain ⟨p,hp⟩ := (Reachable.of_dist_ne_zero (by omega : G.dist (f y) y≠0)).exists_walk_length_eq_dist
    rw [←he] at hdz
    obtain ⟨q,hq⟩ := (Reachable.of_dist_ne_zero (by omega : G.dist (f y) z≠0)).exists_walk_length_eq_dist
    let P' := p.concat ((mem_parents G).mp hy).1.symm
    let Q' := q.concat ((mem_parents G).mp hz).1.symm
    have hd := ((mem_labels G).mp (hforward y hy)).2
    have hp' : P'.IsPath := P'.isPath_of_length_eq_dist (by simp [P',Walk.length_concat]; omega)
    have hq' : Q'.IsPath := Q'.isPath_of_length_eq_dist (by simp [Q',Walk.length_concat]; omega)
    have he' := short_paths_unique_g7 G hg hp' hq' (by simp [P',Q',Walk.length_concat]; omega)
    have hh := congrArg (fun w : G.Walk (f y) x=>w.getVert 2) he'
    simpa only [P',Q',getVert_concat_at_g7 G p _ 2 (by omega),getVert_concat_at_g7 G q _ 2 (by omega)] using hh
  change L.card=P.card
  rw [←him,card_image_iff.mpr hinj]

/-- The radius-five layer is empty under the actual no-far condition,
not a premise. A depth-four predecessor of a depth-five vertex must
carry all three labels, exhausting its degree. -/
theorem no_depth_five (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hg : GirthSeven G) {a x : V} (ha : a∈active G) (hx : x∈active G) :
    G.dist a x≠5 := by
  intro h5
  obtain ⟨y,hxy,hy⟩ := predecessor G (by omega : 0<G.dist a x)
  have hy4 : y∈layer G a 4 := (mem_layer G).mpr ⟨adj_active G hxy,by omega⟩
  have halls : G.neighborFinset a⊆labels G a y := by
    intro b hb
    have hab := (G.mem_neighborFinset a b).mp hb
    obtain ⟨s,hs,t,ht,w,hw⟩ := near_edges G hf hab hxy
    have hx' := hab.diff_dist_adj (u:=x)
    have hy' := hab.diff_dist_adj (u:=y)
    rw [G.dist_comm (u:=x) (v:=a),G.dist_comm (u:=x) (v:=b),h5] at hx'
    rw [G.dist_comm (u:=y) (v:=a),G.dist_comm (u:=y) (v:=b)] at hy'
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs ht
    rcases hs with rfl|rfl <;> rcases ht with rfl|rfl
    · have := G.dist_le w; omega
    · have := G.dist_le w; omega
    · have := G.dist_le w; omega
    · have hh := G.dist_le w
      exact (mem_labels G).mpr ⟨hab,by omega⟩
  have hcard := card_le_card halls
  rw [active_degree G hc ha,depth_four_label_eq_parent G hg hy4] at hcard
  have hdeg := parent_card_partition G hc (by decide : 0<4) hy4
  have hp5 : x∈parents G a y 5 := (mem_parents G).mpr ⟨hxy.symm,(mem_layer G).mpr ⟨hx,h5⟩⟩
  have hpos := card_pos.mpr ⟨x,hp5⟩
  change (parents G a y 3).card+(parents G a y 4).card+(parents G a y 5).card=3 at hdeg
  omega

theorem active_dist_le_four_g7 (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hg : GirthSeven G) {a x : V} (ha : a∈active G) (hx : x∈active G) :
    G.dist a x≤4 := by
  have h := active_dist_le_five G hf ha hx
  have hn := no_depth_five G hc hf hg ha hx
  omega

theorem vertex_zero {a : V} (hf : ¬HasFarEdges G 4) (ha : a∈active G) :
    layer G a 0={a} := by
  ext x
  rw [mem_layer,mem_singleton]
  constructor
  · intro hx
    exact ((active_reachable_any G hf ha hx.1).dist_eq_zero_iff.mp hx.2).symm
  · rintro rfl
    exact ⟨ha,by simp⟩

theorem vertex_partition_51 (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hg : GirthSeven G) (hm : G.edgeFinset.card=51) {a : V} (ha : a∈active G) :
    (layer G a 0).card+(layer G a 1).card+(layer G a 2).card+
      (layer G a 3).card+(layer G a 4).card=34 := by
  let A := layer G a 0
  let B := layer G a 1
  let C := layer G a 2
  let D := layer G a 3
  let E := layer G a 4
  have hu : A∪B∪C∪D∪E=active G := by
    ext x
    constructor
    · simp only [A,B,C,D,E,mem_union,mem_layer]
      tauto
    · intro hx
      have hh := active_dist_le_four_g7 G hc hf hg ha hx
      have h : G.dist a x=0 ∨ G.dist a x=1 ∨ G.dist a x=2 ∨
          G.dist a x=3 ∨ G.dist a x=4 := by omega
      simp only [A,B,C,D,E,mem_union,mem_layer]
      tauto
  have hab : Disjoint A B := layer_disjoint G a (by decide)
  have habc : Disjoint (A∪B) C := Finset.disjoint_union_left.mpr
    ⟨layer_disjoint G a (by decide),layer_disjoint G a (by decide)⟩
  have habcd : Disjoint (A∪B∪C) D := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨layer_disjoint G a (by decide),layer_disjoint G a (by decide)⟩,
      layer_disjoint G a (by decide)⟩
  have habcde : Disjoint (A∪B∪C∪D) E := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨layer_disjoint G a (by decide),layer_disjoint G a (by decide)⟩,
        layer_disjoint G a (by decide)⟩,layer_disjoint G a (by decide)⟩
  have hh := congrArg Finset.card hu
  rw [card_union_of_disjoint habcde,card_union_of_disjoint habcd,card_union_of_disjoint habc,
    card_union_of_disjoint hab] at hh
  have hcount := active_degree_sum G hc
  change A.card+B.card+C.card+D.card+E.card=34
  omega

theorem parent_unique_small_g7 (hf : ¬HasFarEdges G 4) (hg : GirthSeven G)
    {a x : V} (ha : a∈active G) {k : ℕ} (hk : 0<k) (hk3 : k≤3)
    (hx : x∈layer G a k) : (parents G a x (k-1)).card=1 := by
  have hxk := ((mem_layer G).mp hx).2
  obtain ⟨y,hxy,hy⟩ := predecessor G (by omega : 0<G.dist a x)
  have hn : (parents G a x (k-1)).Nonempty := ⟨y,(mem_parents G).mpr
    ⟨hxy,(mem_layer G).mpr ⟨adj_active G hxy,by omega⟩⟩⟩
  have hle : (parents G a x (k-1)).card≤1 := by
    rw [card_le_one]
    intro b hb c hc
    obtain ⟨hxb,hb'⟩ := (mem_parents G).mp hb
    obtain ⟨hxc,hc'⟩ := (mem_parents G).mp hc
    obtain ⟨p,hp⟩ := (active_reachable_any G hf ha ((mem_layer G).mp hb').1).exists_walk_length_eq_dist
    obtain ⟨q,hq⟩ := (active_reachable_any G hf ha ((mem_layer G).mp hc').1).exists_walk_length_eq_dist
    have hbp := ((mem_layer G).mp hb').2
    have hcq := ((mem_layer G).mp hc').2
    let p' := p.concat hxb.symm
    let q' := q.concat hxc.symm
    have hp' : p'.IsPath := p'.isPath_of_length_eq_dist (by simp [p',Walk.length_concat]; omega)
    have hq' : q'.IsPath := q'.isPath_of_length_eq_dist (by simp [q',Walk.length_concat]; omega)
    have he := short_paths_unique_g7 G hg hp' hq' (by simp [p',q',Walk.length_concat]; omega)
    have hh := congrArg (fun w : G.Walk a x=>w.getVert (k-1)) he
    simpa only [p',q',getVert_concat_at_g7 G p _ (k-1) (by omega),getVert_concat_at_g7 G q _ (k-1) (by omega)] using hh
  have := card_pos.mpr hn
  omega

theorem vertex_no_same_small (hg : GirthSeven G) {a x : V} {k : ℕ}
    (hk : 0<k) (hk2 : k≤2) (hx : x∈layer G a k) : parents G a x k=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hxy,hy⟩ := (mem_parents G).mp hy
  obtain ⟨z,w,hw,hwlen⟩ := same_layer_edge_forces_cycle G hk
    ((mem_layer G).mp hx).2 ((mem_layer G).mp hy).2 hxy
  have := hg w hw
  omega

theorem vertex_children_two (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hg : GirthSeven G) {a x : V} (ha : a∈active G) {k : ℕ}
    (hk : 0<k) (hk2 : k≤2) (hx : x∈layer G a k) :
    (parents G a x (k+1)).card=2 := by
  have hp := parent_unique_small_g7 G hf hg ha hk (by omega) hx
  have h0 := vertex_no_same_small G hg hk hk2 hx
  have h := parent_card_partition G hc hk hx
  simp [hp,h0] at h
  omega

theorem vertex_layer_double (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hg : GirthSeven G) {a : V} (ha : a∈active G) {k : ℕ} (hk : 0<k) (hk2 : k≤2) :
    (layer G a (k+1)).card=2*(layer G a k).card := by
  have h := incidence_symm G (layer G a k) (layer G a (k+1))
  change ∑ x∈layer G a k,(parents G a x (k+1)).card =
    ∑ x∈layer G a (k+1),(parents G a x k).card at h
  have he : ∀ x∈layer G a k,(parents G a x (k+1)).card=2 :=
    fun x hx=>vertex_children_two G hc hf hg ha hk hk2 hx
  have hf' : ∀ x∈layer G a (k+1),(parents G a x k).card=1 := by
    intro x hx
    have hh := parent_unique_small_g7 G hf hg ha (by omega : 0<k+1) (by omega : k+1≤3) hx
    simpa using hh
  rw [sum_congr rfl he,sum_congr rfl hf',sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one] at h
  change (layer G a k).card*2=(layer G a (k+1)).card at h
  omega

theorem vertex_layer_counts (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hg : GirthSeven G) (hm : G.edgeFinset.card=51) {a : V} (ha : a∈active G) :
    (layer G a 3).card=12 ∧ (layer G a 4).card=12 := by
  have h1 : (layer G a 1).card=3 := by rw [level_one G,active_degree G hc ha]
  have h2 := vertex_layer_double G hc hf hg ha (by decide : 0<1) (by decide)
  have h3 := vertex_layer_double G hc hf hg ha (by decide : 0<2) (by decide)
  change (layer G a 2).card=2*(layer G a 1).card at h2
  change (layer G a 3).card=2*(layer G a 2).card at h3
  have h := vertex_partition_51 G hc hf hg hm ha
  rw [vertex_zero G hf ha,card_singleton] at h
  omega

theorem layer_four_degree_g7 (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hg : GirthSeven G) {a x : V} (ha : a∈active G) (hx : x∈layer G a 4) :
    (labels G a x).card+(parents G a x 4).card=3 := by
  have h5 : parents G a x 5=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hxy,hy⟩ := (mem_parents G).mp hy
    exact no_depth_five G hc hf hg ha ((mem_layer G).mp hy).1 ((mem_layer G).mp hy).2
  have h := parent_card_partition G hc (by decide : 0<4) hx
  norm_num [h5] at h
  rwa [←depth_four_label_eq_parent G hg hx] at h

theorem layer_four_labels_cover_g7 (hf : ¬HasFarEdges G 4) {a x y : V}
    (hx : x∈layer G a 4) (hy : y∈layer G a 4) (hxy : G.Adj x y) :
    G.neighborFinset a⊆labels G a x∪labels G a y := by
  intro b hb
  have hab := (G.mem_neighborFinset _ _).mp hb
  have hx4 := ((mem_layer G).mp hx).2
  have hy4 := ((mem_layer G).mp hy).2
  obtain ⟨s,hs,t,ht,w,hw⟩ := near_edges G hf hab hxy
  have hbx := hab.diff_dist_adj (u:=x)
  have hby := hab.diff_dist_adj (u:=y)
  rw [G.dist_comm (u:=x) (v:=a),G.dist_comm (u:=x) (v:=b),hx4] at hbx
  rw [G.dist_comm (u:=y) (v:=a),G.dist_comm (u:=y) (v:=b),hy4] at hby
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hs ht
  rcases hs with hs|hs <;> subst s <;> rcases ht with ht|ht <;> subst t
  · have := G.dist_le w; omega
  · have := G.dist_le w; omega
  · have hh := G.dist_le w
    exact mem_union.mpr (Or.inl ((mem_labels G).mpr ⟨hab,by omega⟩))
  · have hh := G.dist_le w
    exact mem_union.mpr (Or.inr ((mem_labels G).mpr ⟨hab,by omega⟩))

/-- Every active vertex belongs to at most two seven-cycles, in the
equivalent form that the third shell has at most four internal
directed incidences. -/
theorem vertex_third_internal_le_four (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hg : GirthSeven G) (hm : G.edgeFinset.card=51) {a : V} (ha : a∈active G) :
    ∑ x∈layer G a 3,(parents G a x 3).card≤4 := by
  classical
  let A := layer G a 3
  let B := layer G a 4
  let S := singles G a 4
  let D := doubles G a 4
  let T := B.filter fun x=>(labels G a x).card=3
  let I := ∑ x∈A,(parents G a x 3).card
  obtain ⟨hA,hB⟩ := vertex_layer_counts G hc hf hg hm ha
  change A.card=12 at hA
  change B.card=12 at hB
  have hval : ∀ x∈B,1≤(labels G a x).card ∧ (labels G a x).card≤3 := by
    intro x hx
    have hx4 := ((mem_layer G).mp hx).2
    have hp := card_pos.mpr (label_nonempty G (by omega : 0<G.dist a x))
    have hh := layer_four_degree_g7 G hc hf hg ha hx
    omega
  have hu : S∪D∪T=B := by
    ext x
    simp only [S,D,T,mem_union,mem_singles,mem_doubles,mem_filter]
    constructor
    · tauto
    · intro hx
      have hv := hval x hx
      have he : (labels G a x).card=1 ∨ (labels G a x).card=2 ∨ (labels G a x).card=3 := by omega
      tauto
  have hdis1 : Disjoint S D := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h1 := ((mem_singles G).mp hx).2
    have h2 := ((mem_doubles G).mp hy).2
    omega
  have hdis2 : Disjoint (S∪D) T := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h3 := (mem_filter.mp hy).2
    rcases mem_union.mp hx with hx|hx
    · have h1 := ((mem_singles G).mp hx).2; omega
    · have h2 := ((mem_doubles G).mp hx).2; omega
  have hcB := congrArg Finset.card hu
  rw [card_union_of_disjoint hdis2,card_union_of_disjoint hdis1] at hcB
  have hs : ∀ x∈S,(labels G a x).card=1 := fun x hx=>((mem_singles G).mp hx).2
  have hd : ∀ x∈D,(labels G a x).card=2 := fun x hx=>((mem_doubles G).mp hx).2
  have ht : ∀ x∈T,(labels G a x).card=3 := fun x hx=>(mem_filter.mp hx).2
  have hsum : ∑ x∈B,(labels G a x).card=S.card+2*D.card+3*T.card := by
    rw [←hu,sum_union hdis2,sum_union hdis1,sum_congr rfl hs,sum_congr rfl hd,sum_congr rfl ht,
      sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,mul_one]
    change S.card+D.card*2+T.card*3=_
    omega
  have hAdeg : ∀ x∈A,(parents G a x 3).card+(parents G a x 4).card=2 := by
    intro x hx
    have h := parent_card_partition G hc (by decide : 0<3) hx
    have h1 := parent_unique_small_g7 G hf hg ha (by decide : 0<3) (by decide) hx
    change (parents G a x 2).card=1 at h1
    change (parents G a x 2).card+_+(parents G a x 4).card=3 at h
    omega
  have hI := sum_congr rfl hAdeg
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hI
  change I+(∑ x∈A,(parents G a x 4).card)=A.card*2 at hI
  have hAB := incidence_symm G A B
  change ∑ x∈A,(parents G a x 4).card=∑ x∈B,(parents G a x 3).card at hAB
  have hEq : ∀ x∈B,(parents G a x 3).card=(labels G a x).card :=
    fun x hx=>(depth_four_label_eq_parent G hg hx).symm
  rw [sum_congr rfl hEq,hsum] at hAB
  have hSdegree : ∀ x∈S,(G.neighborFinset x∩D).card=2 := by
    intro x hx
    obtain ⟨hx4,hx1⟩ := (mem_singles G).mp hx
    have he : parents G a x 4=G.neighborFinset x∩D := by
      ext y
      simp only [mem_parents,mem_inter,G.mem_neighborFinset]
      constructor
      · intro h
        have hy := h.2
        change y∈B at hy
        rw [←hu,mem_union,mem_union] at hy
        rcases hy with (hys|hyd)|hyt
        · have hcover := layer_four_labels_cover_g7 G hf hx4 ((mem_singles G).mp hys).1 h.1
          have hh := card_le_card hcover
          have hc' := card_union_le (labels G a x) (labels G a y)
          rw [active_degree G hc ha] at hh
          have hy1 := ((mem_singles G).mp hys).2
          omega
        · exact ⟨h.1,hyd⟩
        · have hyt' := mem_filter.mp hyt
          have hh := layer_four_degree_g7 G hc hf hg ha hyt'.1
          have hpos : 0<(parents G a y 4).card := card_pos.mpr
            ⟨x,(mem_parents G).mpr ⟨h.1.symm,hx4⟩⟩
          omega
      · exact fun h=>⟨h.1,((mem_doubles G).mp h.2).1⟩
    have hh := layer_four_degree_g7 G hc hf hg ha hx4
    rw [he,hx1] at hh
    omega
  have hDdegree : ∀ x∈D,(G.neighborFinset x∩S).card≤1 := by
    intro x hx
    obtain ⟨hx4,hx2⟩ := (mem_doubles G).mp hx
    have hh := layer_four_degree_g7 G hc hf hg ha hx4
    have hle : (G.neighborFinset x∩S).card≤(parents G a x 4).card := by
      apply card_le_card
      intro y hy
      exact (mem_parents G).mpr ⟨(G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1,
        ((mem_singles G).mp (mem_inter.mp hy).2).1⟩
    omega
  have hSD := incidence_symm G S D
  rw [sum_congr rfl hSdegree,sum_const,nsmul_eq_mul] at hSD
  have hD : (∑ x∈D,(G.neighborFinset x∩S).card)≤∑ _x∈D,(1:ℕ) := sum_le_sum hDdegree
  rw [sum_const,nsmul_eq_mul,mul_one] at hD
  change (∑ x∈D,(G.neighborFinset x∩S).card)≤D.card at hD
  change S.card*2=_ at hSD
  change I≤4
  omega

/-- A depth-two vertex belongs to exactly one side of an edge root. -/
theorem edge_two_not_both (hf : ¬HasFarEdges G 4) (hg : GirthSeven G)
    {u v p : V} (huv : G.Adj u v) (hp : p∈edgeLayer G u v 2)
    (hup : G.dist u p=2) (hvp : G.dist v p=2) : False := by
  let hg6 : GirthSix G := fun w hw=>by have h := hg w hw; omega
  obtain ⟨b,hpb,hb⟩ := predecessor G (by omega : 0<G.dist u p)
  obtain ⟨c,hpc,hc⟩ := predecessor G (by omega : 0<G.dist v p)
  have hub : G.Adj u b := G.dist_eq_one_iff_adj.mp (by omega)
  have hvc : G.Adj v c := G.dist_eq_one_iff_adj.mp (by omega)
  have hb0 : b∈edgeLayer G u v 1 := by
    have hh := edgeDepth_diff G (u:=u) (v:=v) hpb
    have hd := ((edgeLayer_mem G).mp hp).2
    exact (edgeLayer_mem G).mpr ⟨adj_active G hpb,by unfold edgeDepth at *; omega⟩
  have hc0 : c∈edgeLayer G u v 1 := by
    have hh := edgeDepth_diff G (u:=u) (v:=v) hpc
    have hd := ((edgeLayer_mem G).mp hp).2
    exact (edgeLayer_mem G).mpr ⟨adj_active G hpc,by unfold edgeDepth at *; omega⟩
  have he := layer_two_unique_parent G hf hg6 huv hp hb0 hc0 hpb.symm hpc.symm
  subst c
  exact layer_one_not_both G hg6 huv hub hvc

/-- A parent of a third-layer vertex determines a unique root
side; two parents on the same side would give two length-three
geodesics and contradict girth seven. -/
theorem edge_three_side_parent_unique (hf : ¬HasFarEdges G 4) (hg : GirthSeven G)
    {u v x p q : V} (huv : G.Adj u v) (hx : x∈edgeLayer G u v 3)
    (hp : p∈edgeLayer G u v 2) (hq : q∈edgeLayer G u v 2)
    (hxp : G.Adj x p) (hxq : G.Adj x q)
    (hup : G.dist u p=2) (huq : G.dist u q=2) : p=q := by
  have hx3 := ((edgeLayer_mem G).mp hx).2
  have h := hxp.diff_dist_adj (u:=u)
  have hux : G.dist u x=3 := by unfold edgeDepth at hx3; omega
  obtain ⟨p',hp'⟩ := (Reachable.of_dist_ne_zero (by omega : G.dist u p≠0)).exists_walk_length_eq_dist
  obtain ⟨q',hq'⟩ := (Reachable.of_dist_ne_zero (by omega : G.dist u q≠0)).exists_walk_length_eq_dist
  let P := p'.concat hxp.symm
  let Q := q'.concat hxq.symm
  have hP : P.IsPath := P.isPath_of_length_eq_dist (by simp [P,Walk.length_concat]; omega)
  have hQ : Q.IsPath := Q.isPath_of_length_eq_dist (by simp [Q,Walk.length_concat]; omega)
  have he := short_paths_unique_g7 G hg hP hQ (by simp [P,Q,Walk.length_concat]; omega)
  have hh := congrArg (fun w : G.Walk u x=>w.getVert 2) he
  simpa only [P,Q,getVert_concat_at_g7 G p' _ 2 (by omega),getVert_concat_at_g7 G q' _ 2 (by omega)] using hh

theorem edge_three_double_sides (hf : ¬HasFarEdges G 4) (hg : GirthSeven G)
    {u v x : V} (huv : G.Adj u v) (hx : x∈edgeLayer G u v 3)
    (hd : (edgeInto G u v x 2).card=2) :
    ∃ p∈edgeLayer G u v 2,∃ q∈edgeLayer G u v 2,
      G.Adj x p ∧ G.Adj x q ∧ G.dist u p=2 ∧ G.dist v q=2 ∧
      G.dist u x=3 ∧ G.dist v x=3 := by
  obtain ⟨p,q,hpq,he⟩ := card_eq_two.mp hd
  have hp : p∈edgeInto G u v x 2 := by rw [he]; simp
  have hq : q∈edgeInto G u v x 2 := by rw [he]; simp
  obtain ⟨hxp,hp2⟩ := (edgeInto_mem G).mp hp
  obtain ⟨hxq,hq2⟩ := (edgeInto_mem G).mp hq
  have hpD := ((edgeLayer_mem G).mp hp2).2
  have hqD := ((edgeLayer_mem G).mp hq2).2
  have hxD := ((edgeLayer_mem G).mp hx).2
  have hp' : G.dist u p=2 ∨ G.dist v p=2 := by unfold edgeDepth at hpD; omega
  have hq' : G.dist u q=2 ∨ G.dist v q=2 := by unfold edgeDepth at hqD; omega
  have hcase : ∀ p q,p∈edgeLayer G u v 2→q∈edgeLayer G u v 2→G.Adj x p→G.Adj x q→
      G.dist u p=2→G.dist v q=2→
      G.dist u x=3 ∧ G.dist v x=3 := by
    intro p q hp hq hxp hxq hup hvq
    have hh := hxp.diff_dist_adj (u:=u)
    have hh' := hxq.diff_dist_adj (u:=v)
    unfold edgeDepth at hxD
    omega
  rcases hp' with hpu|hpv <;> rcases hq' with hqu|hqv
  · exact (hpq (edge_three_side_parent_unique G hf hg huv hx hp2 hq2 hxp hxq hpu hqu)).elim
  · exact ⟨p,hp2,q,hq2,hxp,hxq,hpu,hqv,hcase p q hp2 hq2 hxp hxq hpu hqv⟩
  · exact ⟨q,hq2,p,hp2,hxq,hxp,hqu,hpv,hcase q p hq2 hp2 hxq hxp hqu hpv⟩
  · have hs : ∀ k,edgeLayer G v u k=edgeLayer G u v k := fun k=>edgeLayer_swap G v u k
    exact (hpq (edge_three_side_parent_unique G hf hg huv.symm (by rwa [hs]) (by rwa [hs])
      (by rwa [hs]) hxp hxq hpv hqv)).elim

/-- Double--double internal edges are impossible: their three
distinct edges in the third vertex shell would spend at least six
directed incidences, against the cap four. -/
theorem no_double_double_inner (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hg : GirthSeven G) (hm : G.edgeFinset.card=51)
    {u v x y : V} (huv : G.Adj u v)
    (hx : x∈edgeLayer G u v 3) (hy : y∈edgeLayer G u v 3)
    (hxy : G.Adj x y)
    (hdx : (edgeInto G u v x 2).card=2)
    (hdy : (edgeInto G u v y 2).card=2) : False := by
  obtain ⟨p,hp,q,hq,hxp,hxq,hup,hvq,hux,hvx⟩ := edge_three_double_sides G hf hg huv hx hdx
  obtain ⟨r,hr,s,hs,hyr,hys,hur,hvs,huy,hvy⟩ := edge_three_double_sides G hf hg huv hy hdy
  have huq : G.dist u q=3 := by
    have hne : G.dist u q≠2 := fun h=>edge_two_not_both G hf hg huv hq h hvq
    have h := huv.diff_dist_adj (u:=q)
    rw [G.dist_comm (u:=q) (v:=u),G.dist_comm (u:=q) (v:=v),hvq] at h
    have hh := ((edgeLayer_mem G).mp hq).2
    unfold edgeDepth at hh
    omega
  have hus : G.dist u s=3 := by
    have hne : G.dist u s≠2 := fun h=>edge_two_not_both G hf hg huv hs h hvs
    have h := huv.diff_dist_adj (u:=s)
    rw [G.dist_comm (u:=s) (v:=u),G.dist_comm (u:=s) (v:=v),hvs] at h
    have hh := ((edgeLayer_mem G).mp hs).2
    unfold edgeDepth at hh
    omega
  have hA : u∈active G := adj_active G huv.symm
  have hx3 : x∈layer G u 3 := (mem_layer G).mpr ⟨adj_active G hxy.symm,hux⟩
  have hy3 : y∈layer G u 3 := (mem_layer G).mpr ⟨adj_active G hxy,huy⟩
  have hq3 : q∈layer G u 3 := (mem_layer G).mpr ⟨adj_active G hxq,huq⟩
  have hs3 : s∈layer G u 3 := (mem_layer G).mpr ⟨adj_active G hys,hus⟩
  have hqs : q≠s := by
    intro he
    subst s
    let P := Walk.cons hxy Walk.nil
    let Q := Walk.cons hxq (Walk.cons hys.symm Walk.nil)
    have hp : P.IsPath := by simp [P,Walk.isPath_def,hxy.ne]
    have hq : Q.IsPath := by simp [Q,Walk.isPath_def,hxq.ne,hys.ne.symm,hxy.ne]
    have he := congrArg Walk.length (short_paths_unique_g7 G hg hp hq (by simp [P,Q]))
    simp [P,Q] at he
  have hxq' := edgeLayer_ne G (by decide : (3:ℕ)≠2) hx hq
  have hxs := edgeLayer_ne G (by decide : (3:ℕ)≠2) hx hs
  have hyq := edgeLayer_ne G (by decide : (3:ℕ)≠2) hy hq
  have hys' := edgeLayer_ne G (by decide : (3:ℕ)≠2) hy hs
  have hxlow : 2≤(parents G u x 3).card := by
    have hsub : ({y,q}:Finset V)⊆parents G u x 3 := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact (mem_parents G).mpr ⟨hxy,hy3⟩
      · exact (mem_parents G).mpr ⟨hxq,hq3⟩
    have hh := card_le_card hsub
    simpa [hyq] using hh
  have hylow : 2≤(parents G u y 3).card := by
    have hsub : ({x,s}:Finset V)⊆parents G u y 3 := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact (mem_parents G).mpr ⟨hxy.symm,hx3⟩
      · exact (mem_parents G).mpr ⟨hys,hs3⟩
    have hh := card_le_card hsub
    simpa [hxs] using hh
  have hqlow : 0<(parents G u q 3).card := card_pos.mpr ⟨x,(mem_parents G).mpr ⟨hxq.symm,hx3⟩⟩
  have hslow : 0<(parents G u s 3).card := card_pos.mpr ⟨y,(mem_parents G).mpr ⟨hys.symm,hy3⟩⟩
  have hsub : ({x,y,q,s}:Finset V)⊆layer G u 3 := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption
  have hS := sum_le_sum_of_subset_of_nonneg (f:=fun z=>(parents G u z 3).card) hsub (by intros; omega)
  rw [sum_insert (by simp [hxy.ne,hxq',hxs]),sum_insert (by simp [hyq,hys']),
    sum_insert (by simpa using hqs),sum_singleton] at hS
  have hh := vertex_third_internal_le_four G hc hf hg hm hA
  omega

/-- An edge between two depth-two vertices would create a cycle of
length at most six, even if their nearest root endpoints differ. -/
theorem no_layer_two_internal_g7 (hf : ¬HasFarEdges G 4) (hg : GirthSeven G)
    {u v x y : V} (huv : G.Adj u v)
    (hx : x∈edgeLayer G u v 2) (hy : y∈edgeLayer G u v 2) : ¬G.Adj x y := by
  intro hxy
  have hxD := ((edgeLayer_mem G).mp hx).2
  have hyD := ((edgeLayer_mem G).mp hy).2
  have hxside : G.dist u x=2 ∨ G.dist v x=2 := by unfold edgeDepth at hxD; omega
  have hyside : G.dist u y=2 ∨ G.dist v y=2 := by unfold edgeDepth at hyD; omega
  have hcross : ∀ u v : V,G.Adj u v → x∈edgeLayer G u v 2 → y∈edgeLayer G u v 2 →
      G.dist u x=2 → G.dist v y=2 → False := by
    intro a b hab hx hy hax hby
    have hneq : G.dist a y≠2 := fun he=>edge_two_not_both G hf hg hab hy he hby
    have hdiff := hab.diff_dist_adj (u:=y)
    rw [G.dist_comm (u:=y) (v:=a),G.dist_comm (u:=y) (v:=b),hby] at hdiff
    have hy' := ((edgeLayer_mem G).mp hy).2
    have hay : G.dist a y=3 := by unfold edgeDepth at hy'; omega
    obtain ⟨p,hp⟩ := (Reachable.of_dist_ne_zero (by omega : G.dist a x≠0)).exists_walk_length_eq_dist
    obtain ⟨q,hq⟩ := (Reachable.of_dist_ne_zero (by omega : G.dist b y≠0)).exists_walk_length_eq_dist
    let P := p.concat hxy
    let Q := Walk.cons hab q
    have hP : P.IsPath := P.isPath_of_length_eq_dist (by simp [P,Walk.length_concat]; omega)
    have hQ : Q.IsPath := Q.isPath_of_length_eq_dist (by change q.length+1=G.dist a y; omega)
    have he := short_paths_unique_g7 G hg hP hQ (by simp [P,Q,Walk.length_concat]; omega)
    have hfirst := congrArg (fun w : G.Walk a y=>w.getVert 1) he
    have hp1 : P.getVert 1=p.getVert 1 := by
      change (p.concat hxy).getVert 1=p.getVert 1
      rw [Walk.concat_eq_append,Walk.getVert_append'] <;> simp [show 1≤p.length by omega]
    have hQ1 : Q.getVert 1=b := by change q.getVert 0=b; exact q.getVert_zero
    have hbfirst := hp1.symm.trans (hfirst.trans hQ1)
    have hd := G.dist_le (p.drop 1)
    rw [Walk.drop_length,hp,hax] at hd
    change G.dist (p.getVert 1) x≤1 at hd
    rw [hbfirst] at hd
    have h := ((edgeLayer_mem G).mp hx).2
    unfold edgeDepth at h
    omega
  rcases hxside with hxU|hxV <;> rcases hyside with hyU|hyV
  · obtain ⟨z,w,hw,hwlen⟩ := same_layer_edge_forces_cycle G (by decide : 0<2) hxU hyU hxy
    have := hg w hw
    omega
  · exact hcross u v huv hx hy hxU hyV
  · have hs : ∀ k,edgeLayer G v u k=edgeLayer G u v k := fun k=>edgeLayer_swap G v u k
    exact hcross v u huv.symm (by rwa [hs]) (by rwa [hs]) hxV hyU
  · obtain ⟨z,w,hw,hwlen⟩ := same_layer_edge_forces_cycle G (by decide : 0<2) hxV hyV hxy
    have := hg w hw
    omega

/-- Actual 51-edge adjacent-root counts in girth seven. The only
variable is b, the number of double parents. -/
theorem root_b_internal_g7 (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hg : GirthSeven G) (hm : G.edgeFinset.card=51) {u v : V} (huv : G.Adj u v) :
    let b := ((edgeLayer G u v 3).filter fun x=>degIn G (edgeLayer G u v 2) x=2).card
    b≤2 ∧ (edgeLayer G u v 3).card+b=16 ∧
      (edgeLayer G u v 4).card=4+b ∧
      (∑ x∈edgeLayer G u v 3,degIn G (edgeLayer G u v 3) x)+6*b=20 := by
  classical
  let hg6 : GirthSix G := fun w hw=>by have h := hg w hw; omega
  let A := edgeLayer G u v 2
  let B := edgeLayer G u v 3
  let C := edgeLayer G u v 4
  let b := (B.filter fun x=>degIn G A x=2).card
  let c := (B.filter fun x=>degIn G A x=3).card
  let I := ∑ x∈B,degIn G B x
  change b≤2 ∧ B.card+b=16 ∧ C.card=4+b ∧ I+6*b=20
  have hbound := actual_edge_root_bound_51 G hc hf hg6 hm huv
  change 5*(∑ x∈A,degIn G A x)+6*b+16*c≤12 at hbound
  have hc0 : c=0 := by omega
  have hA := edge_layer_two_card G hc hf hg6 huv
  have hzero : ∀ x∈A,degIn G A x=0 := by
    intro x hx
    unfold degIn
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact no_layer_two_internal_g7 G hf hg huv hx (mem_inter.mp hy).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1)
  have hAdeg : ∀ x∈A,degIn G B x=2 := by
    intro x hx
    have hh := edgeInto_partition G hc (by decide : 0<2) hx
    have hp := edgeInto_two_parent_count G hf hg6 huv hx
    change (edgeInto G u v x 1).card+degIn G A x+degIn G B x=3 at hh
    have hz := hzero x hx
    omega
  have h23 := degIn_symm G A B
  rw [sum_congr rfl hAdeg,sum_const,nsmul_eq_mul] at h23
  change A.card=8 at hA
  rw [hA] at h23
  have hval : ∀ x∈B,degIn G A x=1 ∨ degIn G A x=2 := by
    intro x hx
    obtain ⟨p,hp,hxp⟩ := edge_predecessor G hx
    have hpos : 0<degIn G A x := card_pos.mpr ⟨p,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxp,hp⟩⟩
    have hh := edgeInto_partition G hc (by decide : 0<3) hx
    change degIn G A x+degIn G B x+degIn G C x=3 at hh
    have hn : degIn G A x≠3 := by
      intro h
      have hh : 0<c := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
      omega
    omega
  have hparent : ∑ x∈B,degIn G A x=B.card+b := by
    have he : ∀ x∈B,degIn G A x=1+(if degIn G A x=2 then 1 else 0) := by
      intro x hx
      rcases hval x hx with h|h <;> simp [h]
    rw [sum_congr rfl he,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,←sum_filter,
      sum_const,nsmul_eq_mul,mul_one]
    rfl
  have hB : B.card+b=16 := by
    rw [hparent] at h23
    omega
  have hpar := edgeLayer_partition_51 G hc hf hm huv
  rw [edge_layer_one_card G hc hf hg6 huv,edge_layer_two_card G hc hf hg6 huv] at hpar
  change 4+8+B.card+C.card=32 at hpar
  have hC : C.card=4+b := by omega
  have hBdeg : ∀ x∈B,degIn G A x+degIn G B x+degIn G C x=3 := by
    intro x hx; exact edgeInto_partition G hc (by decide : 0<3) hx
  have hCdeg : ∀ x∈C,degIn G B x=3 := by
    intro x hx
    have he : G.neighborFinset x∩B=G.neighborFinset x := inter_eq_left.mpr (edgeLayer_four_neighbors G hf huv hx)
    change (G.neighborFinset x∩B).card=3
    rw [he,active_degree G hc ((edgeLayer_mem G).mp hx).1]
  have hsum := sum_congr rfl hBdeg
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,degIn_symm G B C,
    sum_congr rfl hCdeg,sum_const,nsmul_eq_mul,hparent] at hsum
  change B.card+b+I+C.card*3=B.card*3 at hsum
  exact ⟨by omega,hB,hC,by omega⟩

#print axioms no_depth_five
#print axioms depth_four_label_eq_parent
#print axioms vertex_third_internal_le_four
#print axioms no_double_double_inner
#print axioms root_b_internal_g7
end Erdos934Subcubic
