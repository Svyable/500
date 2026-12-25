/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LayerPrune
import SixCycleTube

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The root edge may be rerooted freely without assuming an automorphism. -/
noncomputable def edgeDepth (u v x : V) : ℕ := min (G.dist u x) (G.dist v x)
noncomputable def edgeLayer (u v : V) (k : ℕ) : Finset V := by
  classical
  exact (active G).filter fun x => edgeDepth G u v x=k

theorem edgeLayer_mem {u v x : V} {k : ℕ} :
    x∈edgeLayer G u v k ↔ x∈active G ∧ edgeDepth G u v x=k := by
  classical
  simp [edgeLayer]

/-- The endpoint metric gives an actual short walk, not a distance surrogate. -/
theorem near_edges (hfar : ¬HasFarEdges G 4) {u v x y : V}
    (huv : G.Adj u v) (hxy : G.Adj x y) :
    ∃ a∈({u,v}:Set V), ∃ b∈({x,y}:Set V), ∃ w : G.Walk a b,w.length<4 := by
  have h : ∃ a∈({u,v}:Set V), ∃ b∈({x,y}:Set V), G.edist a b<4 := by
    by_contra! h
    exact hfar ⟨u,v,x,y,huv,hxy,h⟩
  obtain ⟨a,ha,b,hb,h⟩ := h
  have ht : G.edist a b≠⊤ := by intro he; rw [he] at h; simp at h
  obtain ⟨w,hw⟩ := G.exists_walk_of_edist_ne_top ht
  refine ⟨a,ha,b,hb,w,?_⟩
  rw [←hw] at h
  exact_mod_cast h

/-- Every active vertex is reachable from either endpoint. -/
theorem edge_active_reachable (hfar : ¬HasFarEdges G 4) {u v x : V}
    (huv : G.Adj u v) (hx : x∈active G) : G.Reachable u x := by
  obtain ⟨y,hy⟩ := card_pos.mp (mem_filter.mp hx).2
  have hxy := (G.mem_neighborFinset x y).mp hy
  obtain ⟨a,ha,b,hb,w,hw⟩ := near_edges G hfar huv hxy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact w.reachable
  · exact (w.append (Walk.cons hxy.symm Walk.nil)).reachable
  · exact ((Walk.cons huv Walk.nil).append w).reachable
  · exact (((Walk.cons huv Walk.nil).append w).append (Walk.cons hxy.symm Walk.nil)).reachable

theorem edgeDepth_le_four (hfar : ¬HasFarEdges G 4) {u v x : V}
    (huv : G.Adj u v) (hx : x∈active G) : edgeDepth G u v x≤4 := by
  obtain ⟨y,hy⟩ := card_pos.mp (mem_filter.mp hx).2
  have hxy := (G.mem_neighborFinset x y).mp hy
  obtain ⟨a,ha,b,hb,w,hw⟩ := near_edges G hfar huv hxy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  unfold edgeDepth
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (min_le_left _ _).trans (by have := G.dist_le w; omega)
  · exact (min_le_left _ _).trans (by
      have := G.dist_le (w.append (Walk.cons hxy.symm Walk.nil))
      simp only [Walk.length_append,Walk.length_cons,Walk.length_nil] at this
      omega)
  · exact (min_le_right _ _).trans (by have := G.dist_le w; omega)
  · exact (min_le_right _ _).trans (by
      have := G.dist_le (w.append (Walk.cons hxy.symm Walk.nil))
      simp only [Walk.length_append,Walk.length_cons,Walk.length_nil] at this
      omega)

/-- An edge changes the root depth by at most one, even when the
nearest endpoint changes. -/
theorem edgeDepth_diff {u v x y : V} (hxy : G.Adj x y) :
    edgeDepth G u v x≤edgeDepth G u v y+1 ∧
    edgeDepth G u v y≤edgeDepth G u v x+1 := by
  have h1 := hxy.diff_dist_adj (u:=u)
  have h2 := hxy.diff_dist_adj (u:=v)
  unfold edgeDepth
  omega

/-- Root-depth-four vertices form an independent set. -/
theorem edgeLayer_four_independent (hfar : ¬HasFarEdges G 4) {u v : V}
    (huv : G.Adj u v) {x y : V}
    (hx : x∈edgeLayer G u v 4) (hy : y∈edgeLayer G u v 4) : ¬G.Adj x y := by
  intro he
  obtain ⟨a,ha,b,hb,w,hw⟩ := near_edges G hfar huv he
  have hx' := ((edgeLayer_mem G).mp hx).2
  have hy' := ((edgeLayer_mem G).mp hy).2
  unfold edgeDepth at hx' hy'
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    have := G.dist_le w <;> omega

theorem edgeLayer_four_neighbors {u v x : V} (hfar : ¬HasFarEdges G 4) (huv : G.Adj u v)
    (hx : x∈edgeLayer G u v 4) :
    G.neighborFinset x⊆edgeLayer G u v 3 := by
  intro y hy
  have hxy := (G.mem_neighborFinset x y).mp hy
  have ya := adj_active G hxy
  have ym := edgeDepth_le_four G hfar huv ya
  have h4 := ((edgeLayer_mem G).mp hx).2
  have hdiff := edgeDepth_diff G (u:=u) (v:=v) hxy
  by_contra! hn
  have h3 : edgeDepth G u v y≠3 := by
    intro hh; exact hn ((edgeLayer_mem G).mpr ⟨ya,hh⟩)
  have hy' : y∈edgeLayer G u v 4 := (edgeLayer_mem G).mpr ⟨ya,by omega⟩
  exact edgeLayer_four_independent G hfar huv hx hy' hxy

/-- Every nonroot vertex has an actual predecessor in the preceding
edge layer. -/
theorem edge_predecessor {u v x : V} {k : ℕ}
    (hx : x∈edgeLayer G u v (k+1)) :
    ∃ y∈edgeLayer G u v k,G.Adj x y := by
  have h := ((edgeLayer_mem G).mp hx).2
  unfold edgeDepth at h
  rcases le_total (G.dist u x) (G.dist v x) with hl|hl
  · have hd : G.dist u x=k+1 := by omega
    obtain ⟨y,hxy,hy⟩ := predecessor G (by omega : 0<G.dist u x)
    refine ⟨y,(edgeLayer_mem G).mpr ⟨adj_active G hxy,?_⟩,hxy⟩
    have hdv := hxy.diff_dist_adj (u:=v)
    unfold edgeDepth
    omega
  · have hd : G.dist v x=k+1 := by omega
    obtain ⟨y,hxy,hy⟩ := predecessor G (by omega : 0<G.dist v x)
    refine ⟨y,(edgeLayer_mem G).mpr ⟨adj_active G hxy,?_⟩,hxy⟩
    have hdu := hxy.diff_dist_adj (u:=u)
    unfold edgeDepth
    omega

/-- Distinct depth layers are disjoint on the active support. -/
theorem edgeLayers_disjoint {u v : V} {j k : ℕ} (h : j≠k) :
    Disjoint (edgeLayer G u v j) (edgeLayer G u v k) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact h (((edgeLayer_mem G).mp hx).2.symm.trans ((edgeLayer_mem G).mp hy).2)

theorem edgeLayer_zero (hfar : ¬HasFarEdges G 4) {u v : V}
    (huv : G.Adj u v) : edgeLayer G u v 0={u,v} := by
  ext x
  rw [edgeLayer_mem,mem_insert,mem_singleton]
  constructor
  · rintro ⟨ha,h⟩
    have hreach := edge_active_reachable G hfar huv ha
    have hreach' := edge_active_reachable G hfar huv.symm ha
    unfold edgeDepth at h
    have hh : G.dist u x=0 ∨ G.dist v x=0 := by omega
    exact hh.elim (fun h=>Or.inl ((hreach.dist_eq_zero_iff.mp h).symm))
      (fun h=>Or.inr ((hreach'.dist_eq_zero_iff.mp h).symm))
  · rintro (rfl|rfl)
    · simp [edgeDepth,adj_active G huv.symm]
    · simp [edgeDepth,adj_active G huv]

/-- Exact support decomposition at 51 edges. -/
theorem edgeLayer_partition_51 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=51) {u v : V} (huv : G.Adj u v) :
    (edgeLayer G u v 1).card+(edgeLayer G u v 2).card+
      (edgeLayer G u v 3).card+(edgeLayer G u v 4).card=32 := by
  let A := edgeLayer G u v 0
  let B := edgeLayer G u v 1
  let C := edgeLayer G u v 2
  let D := edgeLayer G u v 3
  let E := edgeLayer G u v 4
  have hu : A∪B∪C∪D∪E=active G := by
    ext x
    constructor
    · simp only [A,B,C,D,E,mem_union,edgeLayer_mem]
      tauto
    · intro hx
      have hh := edgeDepth_le_four G hfar huv hx
      have h : edgeDepth G u v x=0 ∨ edgeDepth G u v x=1 ∨
        edgeDepth G u v x=2 ∨ edgeDepth G u v x=3 ∨ edgeDepth G u v x=4 := by omega
      simp only [A,B,C,D,E,mem_union,edgeLayer_mem]
      tauto
  have hab : Disjoint A B := edgeLayers_disjoint G (by decide)
  have habc : Disjoint (A∪B) C := Finset.disjoint_union_left.mpr
    ⟨edgeLayers_disjoint G (by decide),edgeLayers_disjoint G (by decide)⟩
  have habcd : Disjoint (A∪B∪C) D := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨edgeLayers_disjoint G (by decide),edgeLayers_disjoint G (by decide)⟩,
      edgeLayers_disjoint G (by decide)⟩
  have habcde : Disjoint (A∪B∪C∪D) E := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨edgeLayers_disjoint G (by decide),edgeLayers_disjoint G (by decide)⟩,
        edgeLayers_disjoint G (by decide)⟩,edgeLayers_disjoint G (by decide)⟩
  have hh := congrArg Finset.card hu
  rw [card_union_of_disjoint habcde,card_union_of_disjoint habcd,
    card_union_of_disjoint habc,card_union_of_disjoint hab] at hh
  have ha : A.card=2 := by
    change (edgeLayer G u v 0).card=2
    rw [edgeLayer_zero G hfar huv]
    simp [huv.ne]
  have hcount := active_degree_sum G hc
  change B.card+C.card+D.card+E.card=32
  omega

/-- Genuine girth premise on graph walks. -/
def GirthSix : Prop :=
  ∀ {a : V} (w : G.Walk a a),w.IsCycle → 6≤w.length

theorem short_paths_unique_g6 (hg : GirthSix G) {a b : V} {p q : G.Walk a b}
    (hp : p.IsPath) (hq : q.IsPath) (hlen : p.length+q.length≤5) : p=q := by
  by_contra h
  obtain ⟨v,_,_,w,hw,hwlen⟩ := hp.exists_isCycle_length_le_add_of_ne hq h
  have hh := hg w hw
  omega

theorem edgeLayer_ne {u v x y : V} {j k : ℕ} (hne : j≠k)
    (hx : x∈edgeLayer G u v j) (hy : y∈edgeLayer G u v k) : x≠y := by
  intro h
  subst y
  exact (Finset.disjoint_left.mp (edgeLayers_disjoint G hne)) hx hy

theorem layer_one_root {u v x : V} (hfar : ¬HasFarEdges G 4)
    (huv : G.Adj u v) (hx : x∈edgeLayer G u v 1) :
    G.Adj u x ∨ G.Adj v x := by
  obtain ⟨y,hy,hxy⟩ := edge_predecessor G hx
  rw [edgeLayer_zero G hfar huv,mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl
  · exact Or.inl hxy.symm
  · exact Or.inr hxy.symm

theorem layer_one_not_both {u v x : V} (hg : GirthSix G)
    (huv : G.Adj u v) (hux : G.Adj u x) (hvx : G.Adj v x) : False := by
  let p := Walk.cons hux Walk.nil
  let q := Walk.cons huv (Walk.cons hvx Walk.nil)
  have hp : p.IsPath := by simp [p,Walk.isPath_def,hux.ne]
  have hq : q.IsPath := by simp [q,Walk.isPath_def,huv.ne,hux.ne,hvx.ne]
  have h := short_paths_unique_g6 G hg hp hq (by decide)
  have hh := congrArg Walk.length h
  simp [p,q] at hh

theorem layer_one_independent {u v x y : V} (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (huv : G.Adj u v)
    (hx : x∈edgeLayer G u v 1) (hy : y∈edgeLayer G u v 1) : ¬G.Adj x y := by
  intro hxy
  have hu0 : u∈edgeLayer G u v 0 := by rw [edgeLayer_zero G hfar huv]; simp
  have hv0 : v∈edgeLayer G u v 0 := by rw [edgeLayer_zero G hfar huv]; simp
  have hxu := edgeLayer_ne G (by decide : (1:ℕ)≠0) hx hu0
  have hxv := edgeLayer_ne G (by decide : (1:ℕ)≠0) hx hv0
  have hyu := edgeLayer_ne G (by decide : (1:ℕ)≠0) hy hu0
  have hyv := edgeLayer_ne G (by decide : (1:ℕ)≠0) hy hv0
  let p := Walk.cons hxy Walk.nil
  have hp : p.IsPath := by simp [p,Walk.isPath_def,hxy.ne]
  rcases layer_one_root G hfar huv hx with hux|hvx <;>
    rcases layer_one_root G hfar huv hy with huy|hvy
  · let q := Walk.cons hux.symm (Walk.cons huy Walk.nil)
    have hq : q.IsPath := by simp [q,Walk.isPath_def,hxy.ne,hxu,hyu.symm]
    have h := congrArg Walk.length (short_paths_unique_g6 G hg hp hq (by decide))
    simp [p,q] at h
  · let q := Walk.cons hux.symm (Walk.cons huv (Walk.cons hvy Walk.nil))
    have hq : q.IsPath := by simp [q,Walk.isPath_def,hxy.ne,hxu,hxv,hyu.symm,hyv.symm,huv.ne]
    have h := congrArg Walk.length (short_paths_unique_g6 G hg hp hq (by decide))
    simp [p,q] at h
  · let q := Walk.cons hvx.symm (Walk.cons huv.symm (Walk.cons huy Walk.nil))
    have hq : q.IsPath := by simp [q,Walk.isPath_def,hxy.ne,hxu,hxv,hyu.symm,hyv.symm,huv.ne.symm]
    have h := congrArg Walk.length (short_paths_unique_g6 G hg hp hq (by decide))
    simp [p,q] at h
  · let q := Walk.cons hvx.symm (Walk.cons hvy Walk.nil)
    have hq : q.IsPath := by simp [q,Walk.isPath_def,hxy.ne,hxv,hyv.symm]
    have h := congrArg Walk.length (short_paths_unique_g6 G hg hp hq (by decide))
    simp [p,q] at h

theorem layer_two_unique_parent {u v x b c : V} (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (huv : G.Adj u v)
    (hx : x∈edgeLayer G u v 2) (hb : b∈edgeLayer G u v 1)
    (hc : c∈edgeLayer G u v 1) (hbx : G.Adj b x) (hcx : G.Adj c x) : b=c := by
  have hu0 : u∈edgeLayer G u v 0 := by rw [edgeLayer_zero G hfar huv]; simp
  have hv0 : v∈edgeLayer G u v 0 := by rw [edgeLayer_zero G hfar huv]; simp
  have hux := edgeLayer_ne G (by decide : (0:ℕ)≠2) hu0 hx
  have hvx := edgeLayer_ne G (by decide : (0:ℕ)≠2) hv0 hx
  have hub := edgeLayer_ne G (by decide : (0:ℕ)≠1) hu0 hb
  have hvb := edgeLayer_ne G (by decide : (0:ℕ)≠1) hv0 hb
  have huc := edgeLayer_ne G (by decide : (0:ℕ)≠1) hu0 hc
  have hvc := edgeLayer_ne G (by decide : (0:ℕ)≠1) hv0 hc
  rcases layer_one_root G hfar huv hb with hUb|hVb <;>
    rcases layer_one_root G hfar huv hc with hUc|hVc
  · let p := Walk.cons hUb (Walk.cons hbx Walk.nil)
    let q := Walk.cons hUc (Walk.cons hcx Walk.nil)
    have hp : p.IsPath := by simp [p,Walk.isPath_def,hub,hux,hbx.ne]
    have hq : q.IsPath := by simp [q,Walk.isPath_def,huc,hux,hcx.ne]
    exact congrArg (fun w : G.Walk u x => w.getVert 1)
      (short_paths_unique_g6 G hg hp hq (by decide))
  · let p := Walk.cons hUb (Walk.cons hbx Walk.nil)
    let q := Walk.cons huv (Walk.cons hVc (Walk.cons hcx Walk.nil))
    have hp : p.IsPath := by simp [p,Walk.isPath_def,hub,hux,hbx.ne]
    have hq : q.IsPath := by simp [q,Walk.isPath_def,huv.ne,hvc,huc,hux,hvx,hcx.ne]
    have h := congrArg Walk.length (short_paths_unique_g6 G hg hp hq (by decide))
    simp [p,q] at h
  · let p := Walk.cons hVb (Walk.cons hbx Walk.nil)
    let q := Walk.cons huv.symm (Walk.cons hUc (Walk.cons hcx Walk.nil))
    have hp : p.IsPath := by simp [p,Walk.isPath_def,hvb,hvx,hbx.ne]
    have hq : q.IsPath := by simp [q,Walk.isPath_def,huv.ne.symm,hvc,huc,hux,hvx,hcx.ne]
    have h := congrArg Walk.length (short_paths_unique_g6 G hg hp hq (by decide))
    simp [p,q] at h
  · let p := Walk.cons hVb (Walk.cons hbx Walk.nil)
    let q := Walk.cons hVc (Walk.cons hcx Walk.nil)
    have hp : p.IsPath := by simp [p,Walk.isPath_def,hvb,hvx,hbx.ne]
    have hq : q.IsPath := by simp [q,Walk.isPath_def,hvc,hvx,hcx.ne]
    exact congrArg (fun w : G.Walk v x => w.getVert 1)
      (short_paths_unique_g6 G hg hp hq (by decide))

noncomputable def edgeInto (u v x : V) (k : ℕ) : Finset V :=
  G.neighborFinset x ∩ edgeLayer G u v k

theorem edgeInto_mem {u v x y : V} {k : ℕ} :
    y∈edgeInto G u v x k ↔ G.Adj x y ∧ y∈edgeLayer G u v k := by simp [edgeInto]

theorem edgeInto_partition {u v x : V} {k : ℕ} (hc : CubicOnSupport G)
    (hk : 0<k) (hx : x∈edgeLayer G u v k) :
    (edgeInto G u v x (k-1)).card+(edgeInto G u v x k).card+
      (edgeInto G u v x (k+1)).card=3 := by
  let A := edgeInto G u v x (k-1)
  let B := edgeInto G u v x k
  let C := edgeInto G u v x (k+1)
  have hd := ((edgeLayer_mem G).mp hx).2
  have hu : A∪B∪C=G.neighborFinset x := by
    ext y
    simp only [A,B,C,mem_union,edgeInto_mem,edgeLayer_mem,G.mem_neighborFinset]
    constructor
    · tauto
    · intro h
      have ha := adj_active G h
      have hh := edgeDepth_diff G (u:=u) (v:=v) h
      rw [hd] at hh
      have hh' : edgeDepth G u v y=k-1 ∨ edgeDepth G u v y=k ∨ edgeDepth G u v y=k+1 := by omega
      tauto
  have hab : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro y hy hz
    have h1 := ((edgeLayer_mem G).mp ((edgeInto_mem G).mp hy).2).2
    have h2 := ((edgeLayer_mem G).mp ((edgeInto_mem G).mp hz).2).2
    omega
  have hac : Disjoint (A∪B) C := by
    rw [Finset.disjoint_left]
    intro y hy hz
    have h2 := ((edgeLayer_mem G).mp ((edgeInto_mem G).mp hz).2).2
    rcases mem_union.mp hy with hy|hy
    · have h1 := ((edgeLayer_mem G).mp ((edgeInto_mem G).mp hy).2).2
      omega
    · have h1 := ((edgeLayer_mem G).mp ((edgeInto_mem G).mp hy).2).2
      omega
  have hh := congrArg Finset.card hu
  rw [card_union_of_disjoint hac,card_union_of_disjoint hab,
    active_degree G hc ((edgeLayer_mem G).mp hx).1] at hh
  exact hh

theorem edgeInto_one_root_count {u v x : V} (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (huv : G.Adj u v) (hx : x∈edgeLayer G u v 1) :
    (edgeInto G u v x 0).card=1 := by
  rcases layer_one_root G hfar huv hx with hu|hv
  · have hn : ¬G.Adj x v := fun h=>layer_one_not_both G hg huv hu h.symm
    have he : edgeInto G u v x 0={u} := by
      ext y
      rw [edgeInto_mem,edgeLayer_zero G hfar huv,mem_insert,mem_singleton]
      constructor
      · rintro ⟨h,rfl|rfl⟩
        · rfl
        · exact (hn h).elim
      · rintro rfl; exact ⟨hu.symm,Or.inl rfl⟩
    simp [he]
  · have hn : ¬G.Adj x u := fun h=>layer_one_not_both G hg huv h.symm hv
    have he : edgeInto G u v x 0={v} := by
      ext y
      rw [edgeInto_mem,edgeLayer_zero G hfar huv,mem_insert,mem_singleton]
      constructor
      · rintro ⟨h,rfl|rfl⟩
        · exact (hn h).elim
        · rfl
      · rintro rfl; exact ⟨hv.symm,Or.inr rfl⟩
    simp [he]

theorem edgeInto_two_parent_count {u v x : V} (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (huv : G.Adj u v) (hx : x∈edgeLayer G u v 2) :
    (edgeInto G u v x 1).card=1 := by
  obtain ⟨y,hy,hxy⟩ := edge_predecessor G hx
  have hn : (edgeInto G u v x 1).Nonempty := ⟨y,(edgeInto_mem G).mpr ⟨hxy,hy⟩⟩
  have hle : (edgeInto G u v x 1).card≤1 := by
    rw [card_le_one]
    intro b hb c hc
    obtain ⟨hxb,hb'⟩ := (edgeInto_mem G).mp hb
    obtain ⟨hxc,hc'⟩ := (edgeInto_mem G).mp hc
    exact layer_two_unique_parent G hfar hg huv hx hb' hc' hxb.symm hxc.symm
  have := card_pos.mpr hn
  omega

theorem edge_layer_one_two_children {u v x : V} (hc : CubicOnSupport G)
    (hfar : ¬HasFarEdges G 4) (hg : GirthSix G) (huv : G.Adj u v)
    (hx : x∈edgeLayer G u v 1) : (edgeInto G u v x 2).card=2 := by
  have h0 := edgeInto_one_root_count G hfar hg huv hx
  have h1 : edgeInto G u v x 1=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hxy,hy'⟩ := (edgeInto_mem G).mp hy
    exact layer_one_independent G hfar hg huv hx hy' hxy
  have h := edgeInto_partition G hc (by decide : 0<1) hx
  norm_num [h0,h1] at h
  omega

/-- The first shell has four vertices. -/
theorem edge_layer_one_card {u v : V} (hc : CubicOnSupport G)
    (hfar : ¬HasFarEdges G 4) (hg : GirthSix G) (huv : G.Adj u v) :
    (edgeLayer G u v 1).card=4 := by
  have hx : ∀ r∈edgeLayer G u v 0,(edgeInto G u v r 1).card=2 := by
    intro r hr
    have hr' := ((edgeLayer_mem G).mp hr).2
    have hd := active_degree G hc ((edgeLayer_mem G).mp hr).1
    have he : G.neighborFinset r=(edgeInto G u v r 0)∪(edgeInto G u v r 1) := by
      ext y
      simp only [mem_union,edgeInto_mem,edgeLayer_mem,G.mem_neighborFinset]
      constructor
      · intro h
        have ha := adj_active G h
        have hh := edgeDepth_diff G (u:=u) (v:=v) h
        rw [hr'] at hh
        have hh' : edgeDepth G u v y=0 ∨ edgeDepth G u v y=1 := by omega
        tauto
      · tauto
    have hdis : Disjoint (edgeInto G u v r 0) (edgeInto G u v r 1) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact (Finset.disjoint_left.mp (edgeLayers_disjoint G (by decide : (0:ℕ)≠1)))
        ((edgeInto_mem G).mp hx).2 ((edgeInto_mem G).mp hy).2
    rw [he,card_union_of_disjoint hdis] at hd
    have h0 : (edgeInto G u v r 0).card=1 := by
      rw [edgeLayer_zero G hfar huv,mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl
      · have h : edgeInto G u v u 0={v} := by
          ext y; simp only [edgeInto_mem,edgeLayer_zero G hfar huv,mem_insert,mem_singleton]
          constructor
          · rintro ⟨h,rfl|rfl⟩
            · exact (h.ne rfl).elim
            · rfl
          · rintro rfl; exact ⟨huv,Or.inr rfl⟩
        simp [h]
      · have h : edgeInto G u v v 0={u} := by
          ext y; simp only [edgeInto_mem,edgeLayer_zero G hfar huv,mem_insert,mem_singleton]
          constructor
          · rintro ⟨h,rfl|rfl⟩
            · rfl
            · exact (h.ne rfl).elim
          · rintro rfl; exact ⟨huv.symm,Or.inl rfl⟩
        simp [h]
    omega
  have hy := fun x hx => edgeInto_one_root_count G hfar hg huv hx
  have hi := incidence_symm G (edgeLayer G u v 0) (edgeLayer G u v 1)
  change ∑ x∈edgeLayer G u v 0,(edgeInto G u v x 1).card =
    ∑ x∈edgeLayer G u v 1,(edgeInto G u v x 0).card at hi
  rw [sum_congr rfl hx,sum_congr rfl hy,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    edgeLayer_zero G hfar huv] at hi
  simp [huv.ne] at hi
  omega

theorem edge_layer_two_card {u v : V} (hc : CubicOnSupport G)
    (hfar : ¬HasFarEdges G 4) (hg : GirthSix G) (huv : G.Adj u v) :
    (edgeLayer G u v 2).card=8 := by
  have hx := fun x hx=>edge_layer_one_two_children G hc hfar hg huv hx
  have hy := fun x hx=>edgeInto_two_parent_count G hfar hg huv hx
  have hi := incidence_symm G (edgeLayer G u v 1) (edgeLayer G u v 2)
  change ∑ x∈edgeLayer G u v 1,(edgeInto G u v x 2).card =
    ∑ x∈edgeLayer G u v 2,(edgeInto G u v x 1).card at hi
  rw [sum_congr rfl hx,sum_congr rfl hy,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    edge_layer_one_card G hc hfar hg huv] at hi
  simp at hi

#print axioms near_edges
#print axioms edge_active_reachable
#print axioms edgeDepth_le_four
#print axioms edgeLayer_four_neighbors
#print axioms edgeLayer_partition_51
#print axioms edge_layer_one_card
#print axioms edge_layer_two_card

end Erdos934Subcubic
