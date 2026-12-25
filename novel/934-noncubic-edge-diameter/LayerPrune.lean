/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
NONCERTIFYING CHECKPOINT: candidate layer adapter, no kernel verdict yet.
-/
import FiberPrune

namespace Erdos934Subcubic
open Finset SimpleGraph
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

theorem mem_layer {a x : V} {k : ℕ} :
    x∈layer G a k ↔ x∈active G ∧ G.dist a x=k := by
  classical
  simp [layer]
theorem mem_parents {a x y : V} {k : ℕ} :
    y∈parents G a x k ↔ G.Adj x y ∧ y∈layer G a k := by
  simp [parents]
theorem mem_labels {a x b : V} :
    b∈labels G a x ↔ G.Adj a b ∧ G.dist b x+1=G.dist a x := by
  classical
  simp [labels]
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
theorem level_one (a : V) : layer G a 1=G.neighborFinset a := by
  ext x
  rw [mem_layer,SimpleGraph.dist_eq_one_iff_adj,G.mem_neighborFinset]
  exact ⟨fun h=>h.2,fun h=>⟨adj_active G h,h⟩⟩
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

theorem predecessor {a x : V} (hx : 0<G.dist a x) :
    ∃ y : V, G.Adj x y ∧ G.dist a y+1=G.dist a x := by
  have hne : G.dist x a≠0 := by rw [G.dist_comm]; omega
  obtain ⟨p,hp⟩ := G.exists_walk_of_dist_ne_zero hne
  cases p with
  | nil => simp at hne
  | @cons x y a hxy p =>
    refine ⟨y,hxy,?_⟩
    have hq := G.dist_le p
    rw [G.dist_comm y a] at hq
    have hh := hxy.diff_dist_adj (u:=a)
    rw [G.dist_comm x a] at hp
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

theorem same_layer_edge_forces_cycle
    {a x y : V} {k : ℕ} (hk : 0<k) (hx : G.dist a x=k)
    (hy : G.dist a y=k) (hxy : G.Adj x y) :
    ∃ z (w : G.Walk z z), w.IsCycle ∧ w.length≤2*k+1 := by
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
  omega


theorem label_nonempty {a x : V} (hx : 0<G.dist a x) : (labels G a x).Nonempty := by
  have hh : 0<G.dist x a := by rw [G.dist_comm]; exact hx
  obtain ⟨b,hab,hb⟩ := predecessor G hh
  refine ⟨b,(mem_labels G).mpr ⟨hab,?_⟩⟩
  rwa [G.dist_comm b x,G.dist_comm a x]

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
    rw [G.dist_comm x a,G.dist_comm x (f y),hdx] at hh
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
    rw [G.dist_comm y b,G.dist_comm y a] at h2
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
    rw [G.dist_comm x a,G.dist_comm x b,hdx] at h2
    exact (mem_labels G).mpr ⟨hab,by omega⟩

noncomputable def singles (a : V) (k : ℕ) : Finset V := by
  classical
  exact (layer G a k).filter fun x => (labels G a x).card=1
noncomputable def doubles (a : V) (k : ℕ) : Finset V := by
  classical
  exact (layer G a k).filter fun x => (labels G a x).card=2
theorem mem_singles {a x : V} {k : ℕ} :
    x∈singles G a k ↔ x∈layer G a k ∧ (labels G a x).card=1 := by
  classical
  simp [singles]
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


end Erdos934Subcubic
