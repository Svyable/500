/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
NONCERTIFYING CHECKPOINT: candidate layer adapter, no kernel verdict yet.
-/
import FiberPrune

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def layer (a : V) (k : ℕ) : Finset V := by
  classical
  exact (active G).filter fun x => G.dist a x = k
noncomputable def parents (a x : V) (k : ℕ) : Finset V :=
  G.neighborFinset x ∩ layer G a k
noncomputable def labels (a x : V) : Finset V := by
  classical
  exact (G.neighborFinset a).filter fun b => G.dist b x+1=G.dist a x

omit [DecidableEq V] in
theorem mem_layer {a x : V} {k : ℕ} :
    x∈layer G a k ↔ x∈active G ∧ G.dist a x=k := by
  classical
  simp [layer]
theorem mem_parents {a x y : V} {k : ℕ} :
    y∈parents G a x k ↔ G.Adj x y ∧ y∈layer G a k := by
  simp [parents]
omit [DecidableEq V] in
theorem mem_labels {a x b : V} :
    b∈labels G a x ↔ G.Adj a b ∧ G.dist b x+1=G.dist a x := by
  classical
  simp [labels]
omit [DecidableEq V] in
theorem adj_active {x y : V} (h : G.Adj x y) : y∈active G :=
  mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨x,by simpa using h.symm⟩⟩

theorem active_dist_four_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a x : V} (ha : a∈active G) (hx : x∈active G) :
    G.dist a x≤4 :=
  ENat.natCast_le_natCast.mp ((G.natCast_dist_le_edist).trans
    (active_edist_four_of_54 G hc hfar hm ha hx))
theorem active_reachable_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a x : V} (ha : a∈active G) (hx : x∈active G) :
    G.Reachable a x := by
  apply G.reachable_of_edist_ne_top
  have hh := active_edist_four_of_54 G hc hfar hm ha hx
  intro he
  rw [he] at hh
  simp at hh
omit [DecidableEq V] in
theorem active_degree (hc : CubicOnSupport G) {a : V} (ha : a∈active G) :
    (G.neighborFinset a).card=3 := by
  obtain ⟨b,hb⟩ := card_pos.mp (mem_filter.mp ha).2
  exact hc b a ((G.mem_neighborFinset a b).mp hb).symm

theorem level_zero_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a : V} (ha : a∈active G) :
    layer G a 0 = {a} := by
  ext x
  rw [mem_layer,mem_singleton]
  constructor
  · intro hx
    exact ((active_reachable_of_54 G hc hfar hm ha hx.1).dist_eq_zero_iff.mp hx.2).symm
  · rintro rfl
    exact ⟨ha,by simp⟩
omit [DecidableEq V] in
theorem level_one (a : V) : layer G a 1=G.neighborFinset a := by
  ext x
  rw [mem_layer,SimpleGraph.dist_eq_one_iff_adj,G.mem_neighborFinset]
  exact ⟨fun h=>h.2,fun h=>⟨adj_active G h,h⟩⟩
omit [DecidableEq V] in
theorem layer_disjoint (a : V) {j k : ℕ} (h : j≠k) :
    Disjoint (layer G a j) (layer G a k) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact h (((mem_layer G).mp hx).2.symm.trans ((mem_layer G).mp hy).2)

theorem layer_partition_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a : V} (ha : a∈active G) :
    (layer G a 0).card+(layer G a 1).card+(layer G a 2).card+
      (layer G a 3).card+(layer G a 4).card=36 := by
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
      have hh := active_dist_four_of_54 G hc hfar hm ha hx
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
  rw [card_union_of_disjoint habcde,card_union_of_disjoint habcd,
    card_union_of_disjoint habc,card_union_of_disjoint hab] at hh
  have hcount := active_degree_sum G hc
  change A.card+B.card+C.card+D.card+E.card=36
  omega

theorem layer_five_empty_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a : V} (ha : a∈active G) :
    layer G a 5=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hx,h5⟩ := (mem_layer G).mp hx
  have hh := active_dist_four_of_54 G hc hfar hm ha hx
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem predecessor {a x : V} (hx : 0<G.dist a x) :
    ∃ y : V, G.Adj x y ∧ G.dist a y+1=G.dist a x := by
  have hne : G.dist x a≠0 := by rw [G.dist_comm]; omega
  obtain ⟨p,hp⟩ := G.exists_walk_of_dist_ne_zero hne
  cases p with
  | nil => simp at hne
  | @cons x y a hxy p =>
    refine ⟨y,hxy,?_⟩
    have hq := G.dist_le p
    rw [G.dist_comm (u:=y) (v:=a)] at hq
    have hh := hxy.diff_dist_adj (u:=a)
    rw [G.dist_comm (u:=x) (v:=a)] at hp
    change p.length+1=G.dist a x at hp
    omega
theorem parent_nonempty {a x : V} {k : ℕ} (hx : x∈layer G a (k+1)) :
    (parents G a x k).Nonempty := by
  have hd := ((mem_layer G).mp hx).2
  obtain ⟨y,hxy,hy⟩ := predecessor G (by omega : 0<G.dist a x)
  exact ⟨y,(mem_parents G).mpr ⟨hxy,(mem_layer G).mpr ⟨adj_active G hxy,by omega⟩⟩⟩
theorem parent_card_partition (hc : CubicOnSupport G)
    {a x : V} {k : ℕ} (hk : 0<k) (hx : x∈layer G a k) :
    (parents G a x (k-1)).card+(parents G a x k).card+
      (parents G a x (k+1)).card=3 := by
  let A := parents G a x (k-1)
  let B := parents G a x k
  let C := parents G a x (k+1)
  have hd := ((mem_layer G).mp hx).2
  have hu : A∪B∪C=G.neighborFinset x := by
    ext y
    simp only [A,B,C,mem_union,mem_parents,mem_layer,G.mem_neighborFinset]
    constructor
    · tauto
    · intro h
      have ha := adj_active G h
      have hh := h.diff_dist_adj (u:=a)
      rw [hd] at hh
      tauto
  have hab : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro y hy hz
    have h1 := ((mem_layer G).mp ((mem_parents G).mp hy).2).2
    have h2 := ((mem_layer G).mp ((mem_parents G).mp hz).2).2
    omega
  have hac : Disjoint (A∪B) C := by
    rw [Finset.disjoint_left]
    intro y hy hz
    have h2 := ((mem_layer G).mp ((mem_parents G).mp hz).2).2
    rcases mem_union.mp hy with hy|hy
    · have h1 := ((mem_layer G).mp ((mem_parents G).mp hy).2).2
      omega
    · have h1 := ((mem_layer G).mp ((mem_parents G).mp hy).2).2
      omega
  have hh := congrArg Finset.card hu
  rw [card_union_of_disjoint hac,card_union_of_disjoint hab,
    active_degree G hc ((mem_layer G).mp hx).1] at hh
  exact hh

omit [Fintype V] [DecidableRel G.Adj] in
theorem same_layer_edge_forces_cycle
    {a x y : V} {k : ℕ} (hk : 0<k) (hx : G.dist a x=k)
    (hy : G.dist a y=k) (hxy : G.Adj x y) :
    ∃ (z : V) (w : G.Walk z z), w.IsCycle ∧ w.length≤2*k+1 := by
  obtain ⟨p,hp,hpl⟩ := (Reachable.of_dist_ne_zero (by omega : G.dist a x≠0)).exists_path_of_dist
  obtain ⟨q,hq,hql⟩ := (Reachable.of_dist_ne_zero (by omega : G.dist a y≠0)).exists_path_of_dist
  have hnot : y∉p.support := by
    intro hh
    have hl := p.length_takeUntil_lt_length hh hxy.ne.symm
    have hd := G.dist_le (p.takeUntil y hh)
    omega
  have hp' := hp.concat hnot hxy
  have hne : p.concat hxy≠q := by
    intro he
    have hl := congrArg Walk.length he
    simp only [Walk.length_concat] at hl
    omega
  obtain ⟨z,_,_,w,hw,hwl⟩ := hp'.exists_isCycle_length_le_add_of_ne hq hne
  refine ⟨z,w,hw,?_⟩
  simp only [Walk.length_concat] at hwl
  omega

theorem no_same_layer_edge_small_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a x : V} {k : ℕ} (hk : 0<k) (hk2 : k≤2)
    (hx : x∈layer G a k) : parents G a x k=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hxy,hy⟩ := (mem_parents G).mp hy
  obtain ⟨z,w,hw,hwl⟩ := same_layer_edge_forces_cycle G hk
    ((mem_layer G).mp hx).2 ((mem_layer G).mp hy).2 hxy
  have hh := cycle_len_ge_six_of_54 G hc hfar hm w hw
  omega

theorem two_hop_unique_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a x b c : V} (hax : G.dist a x=2)
    (hab : G.Adj a b) (hbx : G.Adj b x) (hac : G.Adj a c) (hcx : G.Adj c x) : b=c := by
  let p := Walk.cons hab (Walk.cons hbx Walk.nil)
  let q := Walk.cons hac (Walk.cons hcx Walk.nil)
  have hp : p.IsPath := p.isPath_of_length_eq_dist (by change 2=G.dist a x; omega)
  have hq : q.IsPath := q.isPath_of_length_eq_dist (by change 2=G.dist a x; omega)
  have h := short_paths_unique_of_54 G hc hfar hm hp hq (by change 2+2≤5; decide)
  exact congrArg (fun w : G.Walk a x => w.getVert 1) h

theorem second_parent_unique_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a x : V} (hx : x∈layer G a 2) :
    (parents G a x 1).card=1 := by
  have hn := parent_nonempty G (k:=1) hx
  have hl : (parents G a x 1).card≤1 := by
    rw [card_le_one]
    intro b hb c hc'
    obtain ⟨hxb,hb⟩ := (mem_parents G).mp hb
    obtain ⟨hxc,hc'⟩ := (mem_parents G).mp hc'
    rw [level_one G,G.mem_neighborFinset] at hb hc'
    exact two_hop_unique_of_54 G hc hfar hm ((mem_layer G).mp hx).2 hb hxb.symm hc' hxc.symm
  have := card_pos.mpr hn
  omega

theorem sum_neighbors_inter (A : Finset V) (x : V) (w : V→ℕ) :
    ∑ y ∈ G.neighborFinset x∩A, w y = ∑ y∈A, if G.Adj x y then w y else 0 := by
  have he : A.filter (G.Adj x)=G.neighborFinset x∩A := by
    ext y
    simp [and_comm]
  rw [← he,sum_filter]

theorem weighted_incidence (A B : Finset V) (w : V→ℕ) :
    (∑ x∈A, ∑ y∈G.neighborFinset x∩B,w y) =
      ∑ y∈B, w y*(G.neighborFinset y∩A).card := by
  simp_rw [sum_neighbors_inter G]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  rw [← sum_filter]
  have he : A.filter (fun x=>G.Adj x y)=G.neighborFinset y∩A := by
    ext x
    simp [G.adj_comm, and_comm]
  rw [he,sum_const,nsmul_eq_mul,mul_comm]
  simp
theorem incidence_symm (A B : Finset V) :
    ∑ x∈A,(G.neighborFinset x∩B).card =
      ∑ y∈B,(G.neighborFinset y∩A).card := by
  simpa using weighted_incidence G A B (fun _ => 1)

theorem first_parent_count_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a x : V} (ha : a∈active G) (hx : x∈layer G a 1) :
    (parents G a x 2).card=2 := by
  have h0 : parents G a x 0={a} := by
    rw [parents,level_zero_of_54 G hc hfar hm ha]
    have hax : G.Adj a x := G.dist_eq_one_iff_adj.mp ((mem_layer G).mp hx).2
    ext y
    simp only [mem_inter,mem_singleton,G.mem_neighborFinset]
    constructor
    · tauto
    · rintro rfl
      exact ⟨hax.symm,rfl⟩
  have h1 := no_same_layer_edge_small_of_54 G hc hfar hm (by decide : 0<1) (by decide) hx
  have hh := parent_card_partition G hc (by decide : 0<1) hx
  norm_num [h0,h1] at hh
  omega
theorem second_layer_card_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a : V} (ha : a∈active G) :
    (layer G a 2).card=6 := by
  have h := incidence_symm G (layer G a 1) (layer G a 2)
  change ∑ x∈layer G a 1,(parents G a x 2).card =
    ∑ x∈layer G a 2,(parents G a x 1).card at h
  have h1 : ∀ x∈layer G a 1,(parents G a x 2).card=2 :=
    fun x hx=>first_parent_count_of_54 G hc hfar hm ha hx
  have h2 : ∀ x∈layer G a 2,(parents G a x 1).card=1 :=
    fun x hx=>second_parent_unique_of_54 G hc hfar hm hx
  rw [sum_congr rfl h1,sum_congr rfl h2,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    level_one G,active_degree G hc ha] at h
  norm_num at h
  omega
theorem third_parent_incidence_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a : V} (ha : a∈active G) :
    ∑ x∈layer G a 3,(parents G a x 2).card=12 := by
  have h := incidence_symm G (layer G a 2) (layer G a 3)
  change ∑ x∈layer G a 2,(parents G a x 3).card =
    ∑ x∈layer G a 3,(parents G a x 2).card at h
  have h2 : ∀ x∈layer G a 2,(parents G a x 3).card=2 := by
    intro x hx
    have h1 := second_parent_unique_of_54 G hc hfar hm hx
    have h0 := no_same_layer_edge_small_of_54 G hc hfar hm (by decide : 0<2) (by decide) hx
    have hh := parent_card_partition G hc (by decide : 0<2) hx
    norm_num [h0,h1] at hh
    omega
  rw [sum_congr rfl h2,sum_const,nsmul_eq_mul,second_layer_card_of_54 G hc hfar hm ha] at h
  norm_num at h
  omega


omit [DecidableEq V] in
theorem label_nonempty {a x : V} (hx : 0<G.dist a x) : (labels G a x).Nonempty := by
  have hh : 0<G.dist x a := by rw [G.dist_comm]; exact hx
  obtain ⟨b,hab,hb⟩ := predecessor G hh
  refine ⟨b,(mem_labels G).mpr ⟨hab,?_⟩⟩
  rwa [G.dist_comm (u:=b) (v:=x),G.dist_comm (u:=a) (v:=x)]

theorem label_in_tip_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a b x : V}
    (hx : x∈active G) (hb : b∈labels G a x) (hle : G.dist a x≤4) :
    x∈tipSet G a b := by
  obtain ⟨hab,hb⟩ := (mem_labels G).mp hb
  obtain ⟨p,hp⟩ := (active_reachable_of_54 G hc hfar hm (adj_active G hab) hx).exists_walk_length_eq_dist
  have hpath : (Walk.cons hab p).IsPath :=
    (Walk.cons hab p).isPath_of_length_eq_dist (by change p.length+1=G.dist a x; omega)
  obtain ⟨hmem,he⟩ := path_word G hab p hpath (by omega : p.length≤3)
  exact mem_image.mpr ⟨p.support.tail,hmem,he⟩

theorem label_card_two_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a x : V} (ha : a∈active G) (hx : x∈active G) :
    (labels G a x).card≤2 := by
  have hsub : labels G a x⊆G.neighborFinset a := by
    intro b hb
    exact (G.mem_neighborFinset a b).mpr ((mem_labels G).mp hb).1
  by_contra! hh
  have he := eq_of_subset_of_card_le hsub (by rw [active_degree G hc ha]; omega)
  obtain ⟨b,c,d,hbc,hbd,hcd,hn⟩ := card_eq_three.mp (active_degree G hc ha)
  have hb : b∈labels G a x := by rw [he,hn]; simp
  have hcl : c∈labels G a x := by rw [he,hn]; simp
  have hd : d∈labels G a x := by rw [he,hn]; simp
  have h4 := active_dist_four_of_54 G hc hfar hm ha hx
  have hbt := label_in_tip_of_54 G hc hfar hm hx hb h4
  have hct := label_in_tip_of_54 G hc hfar hm hx hcl h4
  have hdt := label_in_tip_of_54 G hc hfar hm hx hd h4
  have hno := (root_tip_cover_of_54 G hc hfar hm ((mem_labels G).mp hb).1
    ((mem_labels G).mp hcl).1 ((mem_labels G).mp hd).1 hbc hbd hcd).2
  have hmem : x∈tipSet G a b∩tipSet G a c∩tipSet G a d :=
    mem_inter.mpr ⟨mem_inter.mpr ⟨hbt,hct⟩,hdt⟩
  rw [hno] at hmem
  simp at hmem

theorem third_label_card_eq_parents_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a x : V} (hx : x∈layer G a 3) :
    (labels G a x).card=(parents G a x 2).card := by
  classical
  let P := parents G a x 2
  let L := labels G a x
  have hchoose : ∀ y : V, ∃ b, y∈P → b∈parents G a y 1 := by
    intro y
    by_cases hy : y∈P
    · obtain ⟨b,hb⟩ := parent_nonempty G (k:=1) ((mem_parents G).mp hy).2
      exact ⟨b,fun _=>hb⟩
    · exact ⟨a,fun hy' => False.elim (hy hy')⟩
  choose f hf using hchoose
  have hdx := ((mem_layer G).mp hx).2
  have hforward (y : V) (hy : y∈P) : f y∈L := by
    obtain ⟨hxy,hy2⟩ := (mem_parents G).mp hy
    obtain ⟨hyb,hb1⟩ := (mem_parents G).mp (hf y hy)
    have hab := G.dist_eq_one_iff_adj.mp ((mem_layer G).mp hb1).2
    have hpath : G.dist (f y) x≤2 := G.dist_le (Walk.cons hyb.symm (Walk.cons hxy.symm Walk.nil))
    have hh := hab.diff_dist_adj (u:=x)
    rw [G.dist_comm (u:=x) (v:=a),G.dist_comm (u:=x) (v:=(f y)),hdx] at hh
    exact (mem_labels G).mpr ⟨hab,by omega⟩
  have him : P.image f=L := by
    ext b
    constructor
    · intro hb
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      exact hforward y hy
    · intro hb
      obtain ⟨hab,hb2⟩ := (mem_labels G).mp hb
      obtain ⟨y,hxy,hy⟩ := predecessor G (by omega : 0<G.dist b x)
      have hby : G.Adj b y := G.dist_eq_one_iff_adj.mp (by omega)
      have h1 := hxy.diff_dist_adj (u:=a)
      have h2 := hby.diff_dist_adj (u:=a)
      have hab1 := G.dist_eq_one_iff_adj.mpr hab
      rw [hdx] at h1
      rw [hab1] at h2
      have hyP : y∈P := (mem_parents G).mpr ⟨hxy,(mem_layer G).mpr
        ⟨adj_active G hxy,by omega⟩⟩
      have hb' : b∈parents G a y 1 := (mem_parents G).mpr ⟨hby.symm,
        (mem_layer G).mpr ⟨adj_active G hab,hab1⟩⟩
      have hcard := second_parent_unique_of_54 G hc hfar hm ((mem_parents G).mp hyP).2
      have hun := card_le_one.mp (by omega : (parents G a y 1).card≤1)
      exact mem_image.mpr ⟨y,hyP,hun (f y) (hf y hyP) b hb'⟩
  have hinj : Set.InjOn f (P:Set V) := by
    intro y hy z hz he
    have hy' := (mem_parents G).mp hy
    have hz' := (mem_parents G).mp hz
    obtain ⟨hyf,_⟩ := (mem_parents G).mp (hf y hy)
    obtain ⟨hzf,_⟩ := (mem_parents G).mp (hf z hz)
    have hh := ((mem_labels G).mp (hforward y hy)).2
    rw [← he] at hzf
    exact two_hop_unique_of_54 G hc hfar hm (by omega : G.dist (f y) x=2)
      hyf.symm hy'.1.symm hzf.symm hz'.1.symm
  change L.card=P.card
  rw [← him,card_image_iff.mpr hinj]

theorem fourth_label_union {a x : V} (hx : x∈layer G a 4) :
    labels G a x=(parents G a x 3).biUnion (labels G a) := by
  ext b
  have hdx := ((mem_layer G).mp hx).2
  constructor
  · intro hb
    obtain ⟨hab,hb3⟩ := (mem_labels G).mp hb
    obtain ⟨y,hxy,hy⟩ := predecessor G (by omega : 0<G.dist b x)
    have h1 := hxy.diff_dist_adj (u:=a)
    have h2 := hab.diff_dist_adj (u:=y)
    rw [hdx] at h1
    rw [G.dist_comm (u:=y) (v:=b),G.dist_comm (u:=y) (v:=a)] at h2
    have hy3 : G.dist a y=3 := by omega
    exact mem_biUnion.mpr ⟨y,(mem_parents G).mpr ⟨hxy,(mem_layer G).mpr
      ⟨adj_active G hxy,hy3⟩⟩,(mem_labels G).mpr ⟨hab,by omega⟩⟩
  · intro hb
    obtain ⟨y,hy,hl⟩ := mem_biUnion.mp hb
    obtain ⟨hxy,hy⟩ := (mem_parents G).mp hy
    have hy3 := ((mem_layer G).mp hy).2
    obtain ⟨hab,hb2⟩ := (mem_labels G).mp hl
    have h1 := hxy.diff_dist_adj (u:=b)
    have h2 := hab.diff_dist_adj (u:=x)
    rw [G.dist_comm (u:=x) (v:=a),G.dist_comm (u:=x) (v:=b),hdx] at h2
    exact (mem_labels G).mpr ⟨hab,by omega⟩

noncomputable def singles (a : V) (k : ℕ) : Finset V := by
  classical
  exact (layer G a k).filter fun x => (labels G a x).card=1
noncomputable def doubles (a : V) (k : ℕ) : Finset V := by
  classical
  exact (layer G a k).filter fun x => (labels G a x).card=2
omit [DecidableEq V] in
theorem mem_singles {a x : V} {k : ℕ} :
    x∈singles G a k ↔ x∈layer G a k ∧ (labels G a x).card=1 := by
  classical
  simp [singles]
omit [DecidableEq V] in
theorem mem_doubles {a x : V} {k : ℕ} :
    x∈doubles G a k ↔ x∈layer G a k ∧ (labels G a x).card=2 := by
  classical
  simp [doubles]

theorem label_partition_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a : V} (ha : a∈active G) {k : ℕ} (hk : 0<k) :
    singles G a k ∪ doubles G a k=layer G a k ∧
    Disjoint (singles G a k) (doubles G a k) := by
  constructor
  · ext x
    simp only [mem_union,mem_singles,mem_doubles]
    constructor
    · tauto
    · intro hx
      have hpos := card_pos.mpr (label_nonempty G (by have hh := ((mem_layer G).mp hx).2; omega : 0<G.dist a x))
      have hle := label_card_two_of_54 G hc hfar hm ha ((mem_layer G).mp hx).1
      have h : (labels G a x).card=1 ∨ (labels G a x).card=2 := by omega
      tauto
  · rw [Finset.disjoint_left]
    intro x hx hy
    have h1 := ((mem_singles G).mp hx).2
    have h2 := ((mem_doubles G).mp hy).2
    omega

theorem label_sum_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a : V} (ha : a∈active G) {k : ℕ} (hk : 0<k) :
    ∑ x∈layer G a k,(labels G a x).card =
      (singles G a k).card+2*(doubles G a k).card := by
  obtain ⟨he,hdis⟩ := label_partition_of_54 G hc hfar hm ha hk
  rw [← he,sum_union hdis]
  have h1 : ∀ x∈singles G a k,(labels G a x).card=1 := fun x hx=>((mem_singles G).mp hx).2
  have h2 : ∀ x∈doubles G a k,(labels G a x).card=2 := fun x hx=>((mem_doubles G).mp hx).2
  rw [sum_congr rfl h1,sum_congr rfl h2,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  norm_num
  omega

theorem third_layer_split_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a : V} (ha : a∈active G) :
    (layer G a 3).card+(doubles G a 3).card=12 := by
  have h := third_parent_incidence_of_54 G hc hfar hm ha
  have he : ∀ x∈layer G a 3,(labels G a x).card=(parents G a x 2).card :=
    fun x hx => third_label_card_eq_parents_of_54 G hc hfar hm hx
  rw [← sum_congr rfl he,label_sum_of_54 G hc hfar hm ha (by decide : 0<3)] at h
  obtain ⟨hu,hd⟩ := label_partition_of_54 G hc hfar hm ha (by decide : 0<3)
  have hh := congrArg card hu
  rw [card_union_of_disjoint hd] at hh
  omega



theorem fourth_layer_degree_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a x : V} (ha : a∈active G) (hx : x∈layer G a 4) :
    (parents G a x 3).card+(parents G a x 4).card=3 := by
  have h5 := layer_five_empty_of_54 G hc hfar hm ha
  have hz : parents G a x 5=∅ := by simp [parents,h5]
  have h := parent_card_partition G hc (by decide : 0<4) hx
  norm_num [hz] at h
  exact h

theorem layer_four_tip_iff_label_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a x b : V} (ha : a∈active G) (hx : x∈layer G a 4)
    (hab : G.Adj a b) :
    x∈tipSet G a b ↔ b∈labels G a x := by
  have hx' := (mem_layer G).mp hx
  have he : G.edist a x=4 := by
    rw [← (active_reachable_of_54 G hc hfar hm ha hx'.1).coe_dist_eq_edist,hx'.2]
    rfl
  constructor
  · intro h
    have hd := (layer_four_label_iff G hab he).mp h
    have hle : G.dist b x≤3 := ENat.natCast_le_natCast.mp
      ((G.natCast_dist_le_edist).trans hd)
    have hh := hab.diff_dist_adj (u:=x)
    rw [G.dist_comm (u:=x) (v:=a),G.dist_comm (u:=x) (v:=b),hx'.2] at hh
    exact (mem_labels G).mpr ⟨hab,by omega⟩
  · intro h
    exact label_in_tip_of_54 G hc hfar hm hx'.1 h (by omega)

theorem fourth_edge_all_labels_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a x y : V} (ha : a∈active G)
    (hx : x∈layer G a 4) (hy : y∈layer G a 4) (hxy : G.Adj x y) :
    G.neighborFinset a⊆labels G a x ∪ labels G a y := by
  intro b hb
  have hab := (G.mem_neighborFinset a b).mp hb
  have hx' := (mem_layer G).mp hx
  have hy' := (mem_layer G).mp hy
  have heX : G.edist a x=4 := by
    rw [← (active_reachable_of_54 G hc hfar hm ha hx'.1).coe_dist_eq_edist,hx'.2]; rfl
  have heY : G.edist a y=4 := by
    rw [← (active_reachable_of_54 G hc hfar hm ha hy'.1).coe_dist_eq_edist,hy'.2]; rfl
  rcases layer_four_edge_cover G hfar hab hxy heX heY with hh|hh
  · exact mem_union.mpr (Or.inl ((layer_four_tip_iff_label_of_54 G hc hfar hm ha hx hab).mp hh))
  · exact mem_union.mpr (Or.inr ((layer_four_tip_iff_label_of_54 G hc hfar hm ha hy hab).mp hh))

theorem no_singleton_four_edge_of_54 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=54) {a x y : V} (ha : a∈active G)
    (hx : x∈singles G a 4) (hy : y∈singles G a 4) :
    ¬G.Adj x y := by
  intro hxy
  obtain ⟨hx,hx1⟩ := (mem_singles G).mp hx
  obtain ⟨hy,hy1⟩ := (mem_singles G).mp hy
  have h := card_le_card (fourth_edge_all_labels_of_54 G hc hfar hm ha hx hy hxy)
  rw [active_degree G hc ha] at h
  have hu := card_union_le (labels G a x) (labels G a y)
  omega

theorem fourth_single_internal_le_double_of_54 (hc : CubicOnSupport G)
    (hfar : ¬HasFarEdges G 4) (hm : G.edgeFinset.card=54) {a : V} (ha : a∈active G) :
    ∑ x∈singles G a 4,(parents G a x 4).card ≤
      ∑ x∈doubles G a 4,(parents G a x 4).card := by
  obtain ⟨hu,hdis⟩ := label_partition_of_54 G hc hfar hm ha (by decide : 0<4)
  have he : ∀ x∈singles G a 4, parents G a x 4=G.neighborFinset x∩doubles G a 4 := by
    intro x hx
    ext y
    simp only [mem_parents,mem_inter,G.mem_neighborFinset,←hu,mem_union]
    constructor
    · rintro ⟨hxy,hy|hy⟩
      · exact False.elim (no_singleton_four_edge_of_54 G hc hfar hm ha hx hy hxy)
      · exact ⟨hxy,hy⟩
    · exact fun h => ⟨h.1,Or.inr h.2⟩
  have h := incidence_symm G (singles G a 4) (doubles G a 4)
  have he' : ∀ x∈singles G a 4,(parents G a x 4).card=
      (G.neighborFinset x∩doubles G a 4).card :=
    fun x hx=>congrArg card (he x hx)
  rw [sum_congr rfl he',h]
  apply sum_le_sum
  intro x hx
  apply card_le_card
  intro y hy
  exact (mem_parents G).mpr ⟨(G.mem_neighborFinset x y).mp (mem_inter.mp hy).1,
    ((mem_singles G).mp (mem_inter.mp hy).2).1⟩

theorem fourth_parent_weight_of_54 (hc : CubicOnSupport G)
    (hfar : ¬HasFarEdges G 4) (hm : G.edgeFinset.card=54) {a x : V}
    (ha : a∈active G) (_hx : x∈layer G a 4) :
    ∑ y∈parents G a x 3,(labels G a y).card =
      (parents G a x 3).card+(G.neighborFinset x∩doubles G a 3).card := by
  classical
  have he : ∀ y∈parents G a x 3,(labels G a y).card=1+(if y∈doubles G a 3 then 1 else 0) := by
    intro y hy
    have hy3 := ((mem_parents G).mp hy).2
    obtain ⟨hu,_⟩ := label_partition_of_54 G hc hfar hm ha (by decide : 0<3)
    rw [← hu] at hy3
    rcases mem_union.mp hy3 with hy3|hy3
    · have h := ((mem_singles G).mp hy3).2
      have hn : y∉doubles G a 3 := by intro hh; have := ((mem_doubles G).mp hh).2; omega
      simp [h,hn]
    · simp [hy3,((mem_doubles G).mp hy3).2]
  have hfilter : (parents G a x 3).filter (fun y=>y∈doubles G a 3)=
      G.neighborFinset x∩doubles G a 3 := by
    ext y
    simp only [mem_filter,mem_parents,mem_inter,G.mem_neighborFinset]
    constructor
    · tauto
    · intro hy
      exact ⟨⟨hy.1,((mem_doubles G).mp hy.2).1⟩,hy.2⟩
  rw [sum_congr rfl he,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_filter,hfilter,
    sum_const,nsmul_eq_mul,mul_one]
  simp

theorem fourth_parent_weight_ge_label {a x : V} (hx : x∈layer G a 4) :
    (labels G a x).card≤∑ y∈parents G a x 3,(labels G a y).card := by
  rw [fourth_label_union G hx]
  exact card_biUnion_le

theorem fourth_single_weight_eq_parents_of_54 (_hc : CubicOnSupport G)
    (_hfar : ¬HasFarEdges G 4) (_hm : G.edgeFinset.card=54) {a x : V}
    (_ha : a∈active G) (hx : x∈singles G a 4) :
    ∑ y∈parents G a x 3,(labels G a y).card=(parents G a x 3).card := by
  obtain ⟨hx,hx1⟩ := (mem_singles G).mp hx
  have he : ∀ y∈parents G a x 3,(labels G a y).card=1 := by
    intro y hy
    have hsub : labels G a y⊆labels G a x := by
      intro b hb
      rw [fourth_label_union G hx]
      exact mem_biUnion.mpr ⟨y,hy,hb⟩
    have hle := card_le_card hsub
    have hy3 := ((mem_layer G).mp ((mem_parents G).mp hy).2).2
    have hp := card_pos.mpr (label_nonempty G (by omega : 0<G.dist a y))
    omega
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one]
  simp

theorem fourth_double_degree_le_of_54 (hc : CubicOnSupport G)
    (hfar : ¬HasFarEdges G 4) (hm : G.edgeFinset.card=54) {a x : V}
    (ha : a∈active G) (hx : x∈doubles G a 4) :
    (parents G a x 4).card ≤ 1+(G.neighborFinset x∩doubles G a 3).card := by
  obtain ⟨hx,hx2⟩ := (mem_doubles G).mp hx
  have hw := fourth_parent_weight_of_54 G hc hfar hm ha hx
  have hge := fourth_parent_weight_ge_label G hx
  have hdeg := fourth_layer_degree_of_54 G hc hfar hm ha hx
  omega

/-- Candidate actual graph layer rigidity. The eventual CI gate must
verify the full incidence adapter and its consumer. -/
theorem third_layer_rigidity_of_54 (hc : CubicOnSupport G)
    (hfar : ¬HasFarEdges G 4) (hm : G.edgeFinset.card=54) {a : V} (ha : a∈active G) :
    doubles G a 3=∅ ∧ ∀ x∈layer G a 3, parents G a x 3=∅ := by
  classical
  let L3 := layer G a 3
  let L4 := layer G a 4
  let D3 := doubles G a 3
  let S4 := singles G a 4
  let D4 := doubles G a 4
  let B := ∑ x∈L3,(parents G a x 4).card
  let T := ∑ x∈D3,(parents G a x 4).card
  let I := ∑ x∈L3,(parents G a x 3).card
  let W := fun x => ∑ y∈parents G a x 3,(labels G a y).card
  let U := ∑ x∈L4,W x
  have hL3 : L3.card+D3.card=12 := third_layer_split_of_54 G hc hfar hm ha
  have hL4 : L3.card+L4.card=26 := by
    have h := layer_partition_of_54 G hc hfar hm ha
    rw [level_zero_of_54 G hc hfar hm ha,card_singleton,level_one G,active_degree G hc ha,
      second_layer_card_of_54 G hc hfar hm ha] at h
    change 1+3+6+L3.card+L4.card=36 at h
    omega
  have hB : B+I+12=3*L3.card := by
    have he : ∀ x∈L3,(parents G a x 2).card+(parents G a x 3).card+
        (parents G a x 4).card=3 := by
      intro x hx
      exact parent_card_partition G hc (by decide : 0<3) hx
    have hh := sum_congr rfl he
    rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,third_parent_incidence_of_54 G hc hfar hm ha] at hh
    change 12+I+B=L3.card*3 at hh
    omega
  have hT : T≤D3.card := by
    have hsub : ∀ x∈D3,(parents G a x 4).card≤1 := by
      intro x hx
      obtain ⟨hx,hx2⟩ := (mem_doubles G).mp hx
      have h2 := third_label_card_eq_parents_of_54 G hc hfar hm hx
      have hh := parent_card_partition G hc (by decide : 0<3) hx
      norm_num at hh
      omega
    exact (sum_le_sum hsub).trans (by simp)
  obtain ⟨hu,hdis⟩ := label_partition_of_54 G hc hfar hm ha (by decide : 0<4)
  change S4∪D4=L4 at hu
  change Disjoint S4 D4 at hdis
  have hS4 : S4.card+D4.card=L4.card := by
    change S4∪D4=L4 at hu
    change Disjoint S4 D4 at hdis
    rw [←hu,card_union_of_disjoint hdis]
  have hU : U=B+T := by
    have hw : ∀ x∈L4,W x=(parents G a x 3).card+
        (G.neighborFinset x∩D3).card :=
      fun x hx=>fourth_parent_weight_of_54 G hc hfar hm ha hx
    unfold U
    rw [sum_congr rfl hw,sum_add_distrib]
    have hb := incidence_symm G L4 L3
    change ∑ x∈L4,(parents G a x 3).card=B at hb
    rw [hb]
    have ht := incidence_symm G L4 D3
    change ∑ x∈L4,(G.neighborFinset x∩D3).card=T at ht
    rw [ht]
  have hUge : S4.card+2*D4.card≤U := by
    have h := sum_le_sum (fun x hx=>fourth_parent_weight_ge_label G hx :
      ∀ x∈L4,(labels G a x).card≤W x)
    rw [label_sum_of_54 G hc hfar hm ha (by decide : 0<4)] at h
    exact h
  have hDweight : 2*D4.card≤∑ x∈D4,W x := by
    have hh : ∀ x∈D4,2≤W x := by
      intro x hx
      obtain ⟨hx,hx2⟩ := (mem_doubles G).mp hx
      have hh := fourth_parent_weight_ge_label G hx
      change (labels G a x).card≤W x at hh
      rwa [hx2] at hh
    have h := sum_le_sum hh
    rw [sum_const,nsmul_eq_mul] at h
    simp at h
    omega
  have hSdeg : (∑ x∈S4,(parents G a x 4).card)+(∑ x∈S4,W x)=3*S4.card := by
    have he : ∀ x∈S4,(parents G a x 4).card+W x=3 := by
      intro x hx
      have hw := fourth_single_weight_eq_parents_of_54 G hc hfar hm ha hx
      have hd := fourth_layer_degree_of_54 G hc hfar hm ha ((mem_singles G).mp hx).1
      change W x=(parents G a x 3).card at hw
      omega
    have hh := sum_congr rfl he
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hh
    simp at hh
    omega
  have hsplitU : U=(∑ x∈S4,W x)+(∑ x∈D4,W x) := by
    unfold U
    rw [←hu,sum_union hdis]
  have hDdeg : ∑ x∈D4,(parents G a x 4).card ≤ D4.card+T := by
    have hh : ∀ x∈D4,(parents G a x 4).card≤1+(G.neighborFinset x∩D3).card :=
      fun x hx=>fourth_double_degree_le_of_54 G hc hfar hm ha hx
    have h := sum_le_sum hh
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at h
    simp at h
    have hsub : ∑ x∈D4,(G.neighborFinset x∩D3).card ≤ ∑ x∈L4,(G.neighborFinset x∩D3).card := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro x hx; exact ((mem_doubles G).mp hx).1
      · intros; omega
    have ht := incidence_symm G L4 D3
    change ∑ x∈L4,(G.neighborFinset x∩D3).card=T at ht
    omega
  have hSD := fourth_single_internal_le_double_of_54 G hc hfar hm ha
  have hzero : D3.card=0 ∧ I=0 := by
    change ∑ x∈S4,(parents G a x 4).card ≤ ∑ x∈D4,(parents G a x 4).card at hSD
    omega
  refine ⟨card_eq_zero.mp hzero.1,?_⟩
  intro x hx
  have hle : (parents G a x 3).card≤I := by
    change (parents G a x 3).card≤∑ z∈L3,(parents G a z 3).card
    exact single_le_sum (f:=fun z : V => (parents G a z 3).card) (fun _ _=>Nat.zero_le _) hx
  exact card_eq_zero.mp (by omega)



theorem three_path_geodesic_of_54 (hc : CubicOnSupport G)
    (hfar : ¬HasFarEdges G 4) (hm : G.edgeFinset.card=54) {a x : V}
    (p : G.Walk a x) (hp : p.IsPath) (hlen : p.length=3) : G.dist a x=3 := by
  have hle := G.dist_le p
  by_contra h
  obtain ⟨q,hq,hql⟩ := p.reachable.exists_path_of_dist
  have he := short_paths_unique_of_54 G hc hfar hm hp hq (by omega)
  have hlen' := congrArg Walk.length he
  omega

omit [DecidableEq V] in
theorem first_label_of_geodesic {a x : V} (p : G.Walk a x)
    (hp : p.length=G.dist a x) (hn : 0<p.length) :
    p.getVert 1∈labels G a x := by
  cases p with
  | nil => simp at hn
  | @cons a b x hab p =>
    have hle := G.dist_le p
    have h := hab.diff_dist_adj (u:=x)
    rw [G.dist_comm (u:=x) (v:=a),G.dist_comm (u:=x) (v:=b)] at h
    change p.length+1=G.dist a x at hp
    have hh : b∈labels G a x := (mem_labels G).mpr ⟨hab,by omega⟩
    simpa only [Walk.getVert_cons_succ,Walk.getVert_zero] using hh

/-- The rigidity certificate forbids real cycles of length six and seven. -/
theorem cycle_len_ge_eight_of_54 (hc : CubicOnSupport G)
    (hfar : ¬HasFarEdges G 4) (hm : G.edgeFinset.card=54) {a : V}
    (w : G.Walk a a) (hw : w.IsCycle) : 8≤w.length := by
  by_contra! h
  have h6 := cycle_len_ge_six_of_54 G hc hfar hm w hw
  have he : w.length=6 ∨ w.length=7 := by omega
  have ha0 : G.Adj a (w.getVert 1) := by simpa using w.adj_getVert_succ (by omega : 0<w.length)
  have ha := adj_active G ha0.symm
  rcases he with hlen|hlen
  · let x := w.getVert 3
    let p := w.take 3
    let q := (w.drop 3).reverse
    have hp : p.IsPath := hw.isPath_take (by omega : 3<w.length)
    have hq : q.IsPath := (hw.isPath_drop (by decide : 0<3)).reverse
    have hpl : p.length=3 := by dsimp [p]; rw [Walk.take_length,hlen]; decide
    have hql : q.length=3 := by dsimp [q]; rw [Walk.length_reverse,Walk.drop_length,hlen]
    have hx3 := three_path_geodesic_of_54 G hc hfar hm p hp hpl
    have hx : x∈layer G a 3 := (mem_layer G).mpr ⟨adj_active G (w.adj_getVert_succ (by omega : 2<w.length)),hx3⟩
    have hb := first_label_of_geodesic G p (hpl.trans hx3.symm) (by omega)
    have hc' := first_label_of_geodesic G q (hql.trans hx3.symm) (by omega)
    have hpn : p.getVert 1=w.getVert 1 := by simp [p,Walk.take_getVert]
    have hqn : q.getVert 1=w.getVert 5 := by
      dsimp [q]
      rw [Walk.getVert_reverse,Walk.drop_length,hlen,Walk.drop_getVert]
    have hne : p.getVert 1≠q.getVert 1 := by
      rw [hpn,hqn]
      intro hh
      have hh' := hw.getVert_injOn' (by change 1≤w.length-1; omega)
        (by change 5≤w.length-1; omega) hh
      omega
    have hge : 2≤(labels G a x).card := by
      have hsub : ({p.getVert 1,q.getVert 1}:Finset V)⊆labels G a x := by
        intro z hz; simp only [mem_insert,mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact hb
        · exact hc'
      exact (by simpa [hne] using card_le_card hsub)
    have hle := label_card_two_of_54 G hc hfar hm ha ((mem_layer G).mp hx).1
    have hd : x∈doubles G a 3 := (mem_doubles G).mpr ⟨hx,by omega⟩
    rw [(third_layer_rigidity_of_54 G hc hfar hm ha).1] at hd
    simp at hd
  · let x := w.getVert 3
    let y := w.getVert 4
    let p := w.take 3
    let q := (w.drop 4).reverse
    have hp : p.IsPath := hw.isPath_take (by omega : 3<w.length)
    have hq : q.IsPath := (hw.isPath_drop (by decide : 0<4)).reverse
    have hpl : p.length=3 := by dsimp [p]; rw [Walk.take_length,hlen]; decide
    have hql : q.length=3 := by dsimp [q]; rw [Walk.length_reverse,Walk.drop_length,hlen]
    have hx3 := three_path_geodesic_of_54 G hc hfar hm p hp hpl
    have hy3 := three_path_geodesic_of_54 G hc hfar hm q hq hql
    have hxy : G.Adj x y := w.adj_getVert_succ (by omega : 3<w.length)
    have hx : x∈layer G a 3 := (mem_layer G).mpr ⟨adj_active G hxy.symm,hx3⟩
    have hy : y∈layer G a 3 := (mem_layer G).mpr ⟨adj_active G hxy,hy3⟩
    have hh : y∈parents G a x 3 := (mem_parents G).mpr ⟨hxy,hy⟩
    rw [(third_layer_rigidity_of_54 G hc hfar hm ha).2 x hx] at hh
    simp at hh

theorem fourth_parents_labels_disjoint_of_54 (hc : CubicOnSupport G)
    (hfar : ¬HasFarEdges G 4) (hm : G.edgeFinset.card=54) {a x : V} (hx : x∈layer G a 4) :
    (parents G a x 3 : Set V).PairwiseDisjoint (labels G a) := by
  intro y hy z hz hne
  change Disjoint (labels G a y) (labels G a z)
  rw [Finset.disjoint_left]
  intro b hb hc'
  obtain ⟨hxy,hy3⟩ := (mem_parents G).mp hy
  obtain ⟨hxz,hz3⟩ := (mem_parents G).mp hz
  have hy3' := ((mem_layer G).mp hy3).2
  have hz3' := ((mem_layer G).mp hz3).2
  have hdx := ((mem_layer G).mp hx).2
  obtain ⟨hab,hby⟩ := (mem_labels G).mp hb
  obtain ⟨_,hbz⟩ := (mem_labels G).mp hc'
  have hbx : G.dist b x=3 := by
    have h1 := hxy.diff_dist_adj (u:=b)
    have h2 := hab.diff_dist_adj (u:=x)
    rw [G.dist_comm (u:=x) (v:=a),G.dist_comm (u:=x) (v:=b),hdx] at h2
    omega
  obtain ⟨p,hp⟩ := G.exists_walk_of_dist_ne_zero (by rw [G.dist_comm (u:=y) (v:=b)]; omega : G.dist y b≠0)
  obtain ⟨q,hq⟩ := G.exists_walk_of_dist_ne_zero (by rw [G.dist_comm (u:=z) (v:=b)]; omega : G.dist z b≠0)
  let P := Walk.cons hxy p
  let Q := Walk.cons hxz q
  have hp3 : P.length=3 := by change p.length+1=3; rw [G.dist_comm (u:=y) (v:=b)] at hp; omega
  have hq3 : Q.length=3 := by change q.length+1=3; rw [G.dist_comm (u:=z) (v:=b)] at hq; omega
  have hP : P.IsPath := P.isPath_of_length_eq_dist (by rw [hp3,G.dist_comm (u:=x) (v:=b),hbx])
  have hQ : Q.IsPath := Q.isPath_of_length_eq_dist (by rw [hq3,G.dist_comm (u:=x) (v:=b),hbx])
  have hPQ : P≠Q := by
    intro he
    have h' := congrArg (fun w:G.Walk x b=>w.getVert 1) he
    exact hne (by simpa only [P,Q,Walk.getVert_cons_succ,Walk.getVert_zero] using h')
  obtain ⟨v,_,_,w,hw,hwl⟩ := hP.exists_isCycle_length_le_add_of_ne hQ hPQ
  have h8 := cycle_len_ge_eight_of_54 G hc hfar hm w hw
  omega

theorem fourth_label_card_eq_parents_of_54 (hc : CubicOnSupport G)
    (hfar : ¬HasFarEdges G 4) (hm : G.edgeFinset.card=54) {a x : V}
    (ha : a∈active G) (hx : x∈layer G a 4) :
    (labels G a x).card=(parents G a x 3).card := by
  rw [fourth_label_union G hx,card_biUnion (fourth_parents_labels_disjoint_of_54 G hc hfar hm hx)]
  have he : ∀ y∈parents G a x 3,(labels G a y).card=1 := by
    intro y hy
    have hy3 := ((mem_parents G).mp hy).2
    have hpart := (label_partition_of_54 G hc hfar hm ha (by decide : 0<3)).1
    rw [(third_layer_rigidity_of_54 G hc hfar hm ha).1,union_empty] at hpart
    rw [← hpart] at hy3
    exact ((mem_singles G).mp hy3).2
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one]
  simp

theorem fourth_edge_disjoint_labels_of_54 (hc : CubicOnSupport G)
    (hfar : ¬HasFarEdges G 4) (hm : G.edgeFinset.card=54) {a x y : V}
    (hx : x∈layer G a 4) (hy : y∈layer G a 4) (hxy : G.Adj x y) :
    Disjoint (labels G a x) (labels G a y) := by
  rw [Finset.disjoint_left]
  intro b hb hc'
  have h1 := ((mem_labels G).mp hb).2
  have h2 := ((mem_labels G).mp hc').2
  have hx4 := ((mem_layer G).mp hx).2
  have hy4 := ((mem_layer G).mp hy).2
  obtain ⟨v,w,hw,hwl⟩ := same_layer_edge_forces_cycle G (by decide : 0<3)
    (by omega : G.dist b x=3) (by omega : G.dist b y=3) hxy
  have h8 := cycle_len_ge_eight_of_54 G hc hfar hm w hw
  omega

theorem no_double_four_edge_of_54 (hc : CubicOnSupport G)
    (hfar : ¬HasFarEdges G 4) (hm : G.edgeFinset.card=54) {a x y : V}
    (ha : a∈active G) (hx : x∈doubles G a 4) (hy : y∈doubles G a 4) :
    ¬G.Adj x y := by
  intro hxy
  obtain ⟨hx,hx2⟩ := (mem_doubles G).mp hx
  obtain ⟨hy,hy2⟩ := (mem_doubles G).mp hy
  have hdis := fourth_edge_disjoint_labels_of_54 G hc hfar hm hx hy hxy
  have hsub : labels G a x∪labels G a y⊆G.neighborFinset a := by
    intro b hb
    rcases mem_union.mp hb with hb|hb
    · exact (G.mem_neighborFinset a b).mpr ((mem_labels G).mp hb).1
    · exact (G.mem_neighborFinset a b).mpr ((mem_labels G).mp hb).1
  have h := card_le_card hsub
  rw [card_union_of_disjoint hdis,hx2,hy2,active_degree G hc ha] at h
  omega

theorem cubic_fiftyfour_impossible (hc : CubicOnSupport G)
    (hfar : ¬HasFarEdges G 4) (hm : G.edgeFinset.card=54) {a : V} (ha : a∈active G) : False := by
  classical
  obtain ⟨hd3,hi3⟩ := third_layer_rigidity_of_54 G hc hfar hm ha
  have hL3 := third_layer_split_of_54 G hc hfar hm ha
  rw [hd3,card_empty,add_zero] at hL3
  have hL4 : (layer G a 4).card=14 := by
    have hh := layer_partition_of_54 G hc hfar hm ha
    rw [level_zero_of_54 G hc hfar hm ha,card_singleton,level_one G,active_degree G hc ha,
      second_layer_card_of_54 G hc hfar hm ha,hL3] at hh
    omega
  obtain ⟨hu,hdis⟩ := label_partition_of_54 G hc hfar hm ha (by decide : 0<4)
  have hcard := congrArg card hu
  rw [card_union_of_disjoint hdis,hL4] at hcard
  have hinc := incidence_symm G (layer G a 3) (layer G a 4)
  change ∑ x∈layer G a 3,(parents G a x 4).card =
    ∑ x∈layer G a 4,(parents G a x 3).card at hinc
  have hcnt : ∀ x∈layer G a 3,(parents G a x 4).card=2 := by
    intro x hx
    have h := parent_card_partition G hc (by decide : 0<3) hx
    have h2 := third_label_card_eq_parents_of_54 G hc hfar hm hx
    have hpart := (label_partition_of_54 G hc hfar hm ha (by decide : 0<3)).1
    rw [hd3,union_empty] at hpart
    have hxS : x∈singles G a 3 := by rw [hpart]; exact hx
    have h1 := ((mem_singles G).mp hxS).2
    rw [hi3 x hx,card_empty] at h
    norm_num at h
    omega
  rw [sum_congr rfl hcnt,sum_const,nsmul_eq_mul,hL3] at hinc
  have hlabel : ∀ x∈layer G a 4,(labels G a x).card=(parents G a x 3).card :=
    fun x hx=>fourth_label_card_eq_parents_of_54 G hc hfar hm ha hx
  rw [← sum_congr rfl hlabel,label_sum_of_54 G hc hfar hm ha (by decide : 0<4)] at hinc
  have hs : (singles G a 4).card=4 := by omega
  have hd : (doubles G a 4).card=10 := by omega
  have heS : ∀ x∈singles G a 4, parents G a x 4=G.neighborFinset x∩doubles G a 4 := by
    intro x hx
    ext y
    simp only [mem_parents,mem_inter,G.mem_neighborFinset,←hu,mem_union]
    constructor
    · rintro ⟨hxy,hy|hy⟩
      · exact False.elim (no_singleton_four_edge_of_54 G hc hfar hm ha hx hy hxy)
      · exact ⟨hxy,hy⟩
    · exact fun h=>⟨h.1,Or.inr h.2⟩
  have heD : ∀ x∈doubles G a 4, parents G a x 4=G.neighborFinset x∩singles G a 4 := by
    intro x hx
    ext y
    simp only [mem_parents,mem_inter,G.mem_neighborFinset,←hu,mem_union]
    constructor
    · rintro ⟨hxy,hy|hy⟩
      · exact ⟨hxy,hy⟩
      · exact False.elim (no_double_four_edge_of_54 G hc hfar hm ha hx hy hxy)
    · exact fun h=>⟨h.1,Or.inl h.2⟩
  have hS : ∀ x∈singles G a 4,(G.neighborFinset x∩doubles G a 4).card=2 := by
    intro x hx
    rw [← heS x hx]
    obtain ⟨hx,hx1⟩ := (mem_singles G).mp hx
    have h := fourth_layer_degree_of_54 G hc hfar hm ha hx
    have h2 := hlabel x hx
    omega
  have hD : ∀ x∈doubles G a 4,(G.neighborFinset x∩singles G a 4).card=1 := by
    intro x hx
    rw [← heD x hx]
    obtain ⟨hx,hx2⟩ := (mem_doubles G).mp hx
    have h := fourth_layer_degree_of_54 G hc hfar hm ha hx
    have h2 := hlabel x hx
    omega
  have h := incidence_symm G (singles G a 4) (doubles G a 4)
  rw [sum_congr rfl hS,sum_congr rfl hD,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hs,hd] at h
  omega

theorem edge_card_four_le_51 (hdeg : ∀ v,(G.neighborFinset v).card≤3)
    (hfar : ¬HasFarEdges G 4) (a b : V) (hab : G.Adj a b) :
    G.edgeFinset.card≤51 := by
  by_contra! hm
  have h54 := edge_card_four_le_54 G hdeg hfar a b hab
  have hc : CubicOnSupport G := by
    intro x y hxy
    have h := hdeg y
    by_contra hne
    have hlo : (G.neighborFinset y).card≤2 := by omega
    have hbad := edge_card_four_low_le G hdeg hfar x y hxy hlo
    omega
  have hcount := active_degree_sum G hc
  have he : G.edgeFinset.card=54 := by omega
  exact cubic_fiftyfour_impossible G hc hfar he (adj_active G hab.symm)

/-- Candidate unrestricted endpoint, to be claimed only after exact-head
warning-fatal CI and independent replay pass. -/
theorem far_edges_of_52 (hdeg : ∀ v,(G.neighborFinset v).card≤3)
    (hm : 52≤G.edgeFinset.card) : HasFarEdges G 4 := by
  by_contra hfar
  obtain ⟨e,he⟩ := card_pos.mp (show 0<G.edgeFinset.card by omega)
  induction e using Sym2.inductionOn with
  | hf a b =>
    have hab : G.Adj a b := by simpa using he
    have hh := edge_card_four_le_51 G hdeg hfar a b hab
    omega


end Erdos934Subcubic
