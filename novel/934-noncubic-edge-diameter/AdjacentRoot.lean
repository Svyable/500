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
  by_contra hn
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
  have h := short_paths_unique_g6 G hg hp hq (by simp [p,q])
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
    have h := congrArg Walk.length (short_paths_unique_g6 G hg hp hq (by simp [p,q]))
    simp [p,q] at h
  · let q := Walk.cons hux.symm (Walk.cons huv (Walk.cons hvy Walk.nil))
    have hq : q.IsPath := by simp [q,Walk.isPath_def,hxy.ne,hxu,hxv,hyu.symm,hyv.symm,huv.ne]
    have h := congrArg Walk.length (short_paths_unique_g6 G hg hp hq (by simp [p,q]))
    simp [p,q] at h
  · let q := Walk.cons hvx.symm (Walk.cons huv.symm (Walk.cons huy Walk.nil))
    have hq : q.IsPath := by simp [q,Walk.isPath_def,hxy.ne,hxu,hxv,hyu.symm,hyv.symm,huv.ne.symm]
    have h := congrArg Walk.length (short_paths_unique_g6 G hg hp hq (by simp [p,q]))
    simp [p,q] at h
  · let q := Walk.cons hvx.symm (Walk.cons hvy Walk.nil)
    have hq : q.IsPath := by simp [q,Walk.isPath_def,hxy.ne,hxv,hyv.symm]
    have h := congrArg Walk.length (short_paths_unique_g6 G hg hp hq (by simp [p,q]))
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
      (short_paths_unique_g6 G hg hp hq (by simp [p,q]))
  · let p := Walk.cons hUb (Walk.cons hbx Walk.nil)
    let q := Walk.cons huv (Walk.cons hVc (Walk.cons hcx Walk.nil))
    have hp : p.IsPath := by simp [p,Walk.isPath_def,hub,hux,hbx.ne]
    have hq : q.IsPath := by simp [q,Walk.isPath_def,huv.ne,hvc,huc,hux,hvx,hcx.ne]
    have h := congrArg Walk.length (short_paths_unique_g6 G hg hp hq (by simp [p,q]))
    simp [p,q] at h
  · let p := Walk.cons hVb (Walk.cons hbx Walk.nil)
    let q := Walk.cons huv.symm (Walk.cons hUc (Walk.cons hcx Walk.nil))
    have hp : p.IsPath := by simp [p,Walk.isPath_def,hvb,hvx,hbx.ne]
    have hq : q.IsPath := by simp [q,Walk.isPath_def,huv.ne.symm,hvc,huc,hux,hvx,hcx.ne]
    have h := congrArg Walk.length (short_paths_unique_g6 G hg hp hq (by simp [p,q]))
    simp [p,q] at h
  · let p := Walk.cons hVb (Walk.cons hbx Walk.nil)
    let q := Walk.cons hVc (Walk.cons hcx Walk.nil)
    have hp : p.IsPath := by simp [p,Walk.isPath_def,hvb,hvx,hbx.ne]
    have hq : q.IsPath := by simp [q,Walk.isPath_def,hvc,hvx,hcx.ne]
    exact congrArg (fun w : G.Walk v x => w.getVert 1)
      (short_paths_unique_g6 G hg hp hq (by simp [p,q]))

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
      simp only [edgeInto_mem,edgeLayer_zero G hfar huv,mem_insert,mem_singleton]
      constructor
      · rintro ⟨h,rfl|rfl⟩
        · rfl
        · exact (hn h).elim
      · rintro rfl; exact ⟨hu.symm,Or.inl rfl⟩
    simp [he]
  · have hn : ¬G.Adj x u := fun h=>layer_one_not_both G hg huv h.symm hv
    have he : edgeInto G u v x 0={v} := by
      ext y
      simp only [edgeInto_mem,edgeLayer_zero G hfar huv,mem_insert,mem_singleton]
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
      rcases hr with hr|hr <;> subst r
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
  have hy : ∀ x∈edgeLayer G u v 1,(edgeInto G u v x 0).card=1 := fun x hx=>edgeInto_one_root_count G hfar hg huv hx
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
  have hx : ∀ x∈edgeLayer G u v 1,(edgeInto G u v x 2).card=2 := fun x hx=>edge_layer_one_two_children G hc hfar hg huv hx
  have hy : ∀ x∈edgeLayer G u v 2,(edgeInto G u v x 1).card=1 := fun x hx=>edgeInto_two_parent_count G hfar hg huv hx
  have hi := incidence_symm G (edgeLayer G u v 1) (edgeLayer G u v 2)
  change ∑ x∈edgeLayer G u v 1,(edgeInto G u v x 2).card =
    ∑ x∈edgeLayer G u v 2,(edgeInto G u v x 1).card at hi
  rw [sum_congr rfl hx,sum_congr rfl hy,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    edge_layer_one_card G hc hfar hg huv] at hi
  simp at hi
  omega

/-- Any walk can descend at most one layer per edge. -/
theorem edgeDepth_walk_le {u v a b : V} (w : G.Walk a b) :
    edgeDepth G u v a≤edgeDepth G u v b+w.length := by
  induction w with
  | nil => simp
  | cons h w ih =>
      have hh := edgeDepth_diff G (u:=u) (v:=v) h
      simp only [Walk.length_cons]
      omega

/-- A singleton-parent third-shell vertex whose parent and itself
have no horizontal edges can approach a first-shell vertex within
three steps only along its own parent chain. -/
theorem ordinary_short_to_one {u v w p a b : V}
    (hfar : ¬HasFarEdges G 4) (hg : GirthSix G) (huv : G.Adj u v)
    (hw : w∈edgeLayer G u v 3) (hp : p∈edgeLayer G u v 2)
    (ha : a∈edgeLayer G u v 1) (hb : b∈edgeLayer G u v 1)
    (pa : G.Adj p a)
    (hsole : ∀ x∈edgeLayer G u v 2,G.Adj w x → x=p)
    (horizw : ∀ x∈edgeLayer G u v 3,¬G.Adj w x)
    (horizp : ∀ x∈edgeLayer G u v 2,¬G.Adj p x)
    (r : G.Walk w b) (hr : r.length<4) : b=a := by
  have dw := ((edgeLayer_mem G).mp hw).2
  have db := ((edgeLayer_mem G).mp hb).2
  have dp := ((edgeLayer_mem G).mp hp).2
  cases r with
  | nil => omega
  | @cons w x b e q =>
    have d1 := edgeDepth_diff G (u:=u) (v:=v) e
    have d2 := edgeDepth_walk_le G (u:=u) (v:=v) q
    simp only [Walk.length_cons] at hr
    have dx : edgeDepth G u v x=2 ∨ edgeDepth G u v x=3 := by omega
    have dx2 : x∈edgeLayer G u v 2 := by
      rcases dx with h|h
      · exact (edgeLayer_mem G).mpr ⟨adj_active G e,h⟩
      · exact (horizw x ((edgeLayer_mem G).mpr ⟨adj_active G e,h⟩) e).elim
    have hx := hsole x dx2 e
    subst x
    cases q with
    | nil => omega
    | @cons p x b e' q =>
      have d1' := edgeDepth_diff G (u:=u) (v:=v) e'
      have d2' := edgeDepth_walk_le G (u:=u) (v:=v) q
      simp only [Walk.length_cons] at hr
      have dx : edgeDepth G u v x=1 ∨ edgeDepth G u v x=2 := by omega
      have hx1 : x∈edgeLayer G u v 1 := by
        rcases dx with h|h
        · exact (edgeLayer_mem G).mpr ⟨adj_active G e',h⟩
        · exact (horizp x ((edgeLayer_mem G).mpr ⟨adj_active G e',h⟩) e').elim
      have he := layer_two_unique_parent G hfar hg huv hp hx1 ha e'.symm pa.symm
      subst x
      cases q with
      | nil => rfl
      | cons e'' q =>
        cases q with
        | nil => exact (layer_one_independent G hfar hg huv ha hb e'').elim
        | cons e''' q => simp only [Walk.length_cons] at hr; omega

/-- The same forced descent fixes the endpoint of a length-three
walk to the root edge. -/
theorem ordinary_short_to_zero {u v w p a b : V}
    (hfar : ¬HasFarEdges G 4) (hg : GirthSix G) (huv : G.Adj u v)
    (hw : w∈edgeLayer G u v 3) (hp : p∈edgeLayer G u v 2)
    (ha : a∈edgeLayer G u v 1) (hb : b∈edgeLayer G u v 0)
    (pa : G.Adj p a)
    (hsole : ∀ x∈edgeLayer G u v 2,G.Adj w x → x=p)
    (r : G.Walk w b) (hr : r.length<4) : G.Adj a b := by
  have dw := ((edgeLayer_mem G).mp hw).2
  have db := ((edgeLayer_mem G).mp hb).2
  have dp := ((edgeLayer_mem G).mp hp).2
  cases r with
  | nil => omega
  | @cons w x b e q =>
    have d1 := edgeDepth_diff G (u:=u) (v:=v) e
    have d2 := edgeDepth_walk_le G (u:=u) (v:=v) q
    simp only [Walk.length_cons] at hr
    have dx2 : x∈edgeLayer G u v 2 := (edgeLayer_mem G).mpr ⟨adj_active G e,by omega⟩
    have hx := hsole x dx2 e
    subst x
    cases q with
    | nil => omega
    | @cons p x b e' q =>
      have d1' := edgeDepth_diff G (u:=u) (v:=v) e'
      have d2' := edgeDepth_walk_le G (u:=u) (v:=v) q
      simp only [Walk.length_cons] at hr
      have hx1 : x∈edgeLayer G u v 1 := (edgeLayer_mem G).mpr ⟨adj_active G e',by omega⟩
      have he := layer_two_unique_parent G hfar hg huv hp hx1 ha e'.symm pa.symm
      subst x
      cases q with
      | nil => have := ((edgeLayer_mem G).mp ha).2; omega
      | cons e'' q =>
        cases q with
        | nil => exact e''
        | cons e''' q => simp only [Walk.length_cons] at hr; omega

/-- A depth-four endpoint can reach depth one within three steps only
by a three-edge descent. -/
theorem outer_short_descent {u v y a : V}
    (hy : y∈edgeLayer G u v 4) (ha : a∈edgeLayer G u v 1)
    (r : G.Walk y a) (hr : r.length<4) :
    ∃ w∈edgeLayer G u v 3, ∃ p∈edgeLayer G u v 2,
      G.Adj y w ∧ G.Adj w p ∧ G.Adj p a := by
  have dy := ((edgeLayer_mem G).mp hy).2
  have da := ((edgeLayer_mem G).mp ha).2
  cases r with
  | nil => omega
  | @cons y x a e q =>
    have d1 := edgeDepth_diff G (u:=u) (v:=v) e
    have d2 := edgeDepth_walk_le G (u:=u) (v:=v) q
    simp only [Walk.length_cons] at hr
    have dx3 : x∈edgeLayer G u v 3 := (edgeLayer_mem G).mpr ⟨adj_active G e,by omega⟩
    have dx := ((edgeLayer_mem G).mp dx3).2
    cases q with
    | nil => omega
    | @cons x z a e' q =>
      have d1' := edgeDepth_diff G (u:=u) (v:=v) e'
      have d2' := edgeDepth_walk_le G (u:=u) (v:=v) q
      simp only [Walk.length_cons] at hr
      have dz2 : z∈edgeLayer G u v 2 := (edgeLayer_mem G).mpr ⟨adj_active G e',by omega⟩
      cases q with
      | nil => have := ((edgeLayer_mem G).mp dz2).2; omega
      | cons e'' q =>
        cases q with
        | nil => exact ⟨x,dx3,z,dz2,e,e',e''⟩
        | cons e''' q => simp only [Walk.length_cons] at hr; omega

/-- The root edge no-far test forces the other-end branch demand for
an ordinary third-layer vertex. This is the exact graph-metric
mechanism behind the exceptional-incidence budget. -/
theorem ordinary_demands_opposite {u v w p a b y : V}
    (hfar : ¬HasFarEdges G 4) (hg : GirthSix G) (huv : G.Adj u v)
    (hw : w∈edgeLayer G u v 3) (hp : p∈edgeLayer G u v 2)
    (ha : a∈edgeLayer G u v 1) (hb : b∈edgeLayer G u v 1)
    (hy : y∈edgeLayer G u v 4) (pa : G.Adj p a) (hau : G.Adj a u)
    (hbv : G.Adj b v) (hwy : G.Adj w y)
    (hsole : ∀ x∈edgeLayer G u v 2,G.Adj w x → x=p)
    (horizw : ∀ x∈edgeLayer G u v 3,¬G.Adj w x)
    (horizp : ∀ x∈edgeLayer G u v 2,¬G.Adj p x) :
    ∃ z∈edgeLayer G u v 3, ∃ q∈edgeLayer G u v 2,
      z≠w ∧ G.Adj y z ∧ G.Adj z q ∧ G.Adj q b := by
  have hv0 : v∈edgeLayer G u v 0 := by rw [edgeLayer_zero G hfar huv]; simp
  have hba : b≠a := by
    intro h
    subst b
    exact layer_one_not_both G hg huv hau.symm hbv.symm
  have hav : ¬G.Adj a v := fun h=>layer_one_not_both G hg huv hau.symm h.symm
  have dy := ((edgeLayer_mem G).mp hy).2
  have dv := ((edgeLayer_mem G).mp hv0).2
  obtain ⟨r,hr,s,hs,t,ht⟩ := near_edges G hfar hwy hbv.symm
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr hs
  have descent : ∃ r : G.Walk y b,r.length<4 := by
    rcases hr with hr|hr <;> subst r <;> rcases hs with hs|hs <;> subst s
    · exact (hav (ordinary_short_to_zero G hfar hg huv hw hp ha hv0 pa hsole t ht)).elim
    · exact (hba (ordinary_short_to_one G hfar hg huv hw hp ha hb
        pa hsole horizw horizp t ht)).elim
    · have h := edgeDepth_walk_le G (u:=u) (v:=v) t
      omega
    · exact ⟨t,ht⟩
  obtain ⟨r,hr⟩ := descent
  obtain ⟨z,hz,q,hq,hyz,hzq,hqb⟩ := outer_short_descent G hy hb r hr
  refine ⟨z,hz,q,hq,?_,hyz,hzq,hqb⟩
  intro he
  subst z
  have eq := hsole q hq hzq
  subst q
  exact hba (layer_two_unique_parent G hfar hg huv hp hb ha hqb.symm pa.symm)

/-- Number of neighbors of x in an arbitrary finite set. -/
def degIn (B : Finset V) (x : V) : ℕ := (G.neighborFinset x∩B).card

/-- The weighted partition identity, with every indicator evaluated
in the actual vertex set. -/
theorem degIn_partition (B C : Finset V) (x : V) (h : Disjoint B C) :
    degIn G (B∪C) x=degIn G B x+degIn G C x := by
  unfold degIn
  rw [inter_union_distrib_left]
  apply card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro y hy hz
  exact (Finset.disjoint_left.mp h) (mem_inter.mp hy).2 (mem_inter.mp hz).2

theorem degIn_le (B C : Finset V) (x : V) (h : B⊆C) :
    degIn G B x≤degIn G C x := by
  apply card_le_card
  intro y hy
  exact mem_inter.mpr ⟨(mem_inter.mp hy).1,h (mem_inter.mp hy).2⟩

theorem degIn_symm (B C : Finset V) :
    ∑ x∈B,degIn G C x=∑ x∈C,degIn G B x :=
  incidence_symm G B C

/-- Split a sum by a predicate while keeping overlapping exception
charges separate. -/
theorem sum_filter_le_of_zero (B : Finset V) (f : V→ℕ) (P : V→Prop)
    [DecidablePred P] (h : ∀ x∈B,¬P x → f x=0) :
    ∑ x∈B,f x=∑ x∈B.filter P,f x := by
  rw [sum_filter]
  apply sum_congr rfl
  intro x hx
  by_cases hp : P x
  · simp [hp]
  · simp [hp,h x hx hp]

/-- The scalar core uses actual graph incidences and finite root
layers, with the only remaining local premise named explicitly:
an outside vertex with singleton parents has at most one ordinary
neighbor. -/
theorem adjacent_root_budget
    (A B C : Finset V)
    (hA : A.card=8) (hBC : B.card+C.card=20)
    (h2 : ∀ x∈A,degIn G A x+degIn G B x=2)
    (h3 : ∀ x∈B,degIn G A x+degIn G B x+degIn G C x=3)
    (hpos : ∀ x∈B,0<degIn G A x)
    (h4 : ∀ x∈C,degIn G B x=3)
    (hord : ∀ y∈C,
      (∀ x∈G.neighborFinset y∩B,degIn G A x=1) →
      ((G.neighborFinset y∩B).filter
        (fun x=>degIn G B x=0 ∧
          degIn G (A.filter fun p=>0<degIn G A p) x=0)).card ≤1) :
    5*(∑ x∈A,degIn G A x)+
      6*(B.filter fun x=>degIn G A x=2).card+
      16*(B.filter fun x=>degIn G A x=3).card≤12 := by
  classical
  let M := B.filter fun x=>2≤degIn G A x
  let P := A.filter fun x=>0<degIn G A x
  let E := B.filter fun x=>degIn G A x=1 ∧ 0<degIn G P x
  let I := B.filter fun x=>degIn G A x=1 ∧ 0<degIn G B x
  let b := (B.filter fun x=>degIn G A x=2).card
  let c := (B.filter fun x=>degIn G A x=3).card
  let a2 := ∑ x∈A,degIn G A x
  let z2 := ∑ x∈B,degIn G B x
  let f := C.card
  have hm : ∑ x∈M,degIn G C x≤b := by
    have hle : ∀ x∈M,degIn G C x ≤ (if degIn G A x=2 then 1 else 0) := by
      intro x hx
      have hh := mem_filter.mp hx
      have hd := h3 x hh.1
      split <;> omega
    have h := sum_le_sum hle
    rw [←sum_filter] at h
    have he : M.filter (fun x=>degIn G A x=2)=B.filter (fun x=>degIn G A x=2) := by
      ext x
      simp [M]
      omega
    rw [he,sum_const,nsmul_eq_mul,mul_one] at h
    exact h
  have hEcard : E.card≤a2 := by
    have hle : E.card≤∑ x∈B,degIn G P x := by
      have hl : ∀ x∈E,1≤degIn G P x := fun x hx=>(mem_filter.mp hx).2.2
      have h := sum_le_sum hl
      rw [sum_const,nsmul_eq_mul,mul_one] at h
      exact h.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega))
    rw [degIn_symm G B P] at hle
    have h : ∑ x∈P,degIn G B x≤∑ x∈P,degIn G A x := by
      apply sum_le_sum
      intro x hx
      have hh := mem_filter.mp hx
      have hd := h2 x hh.1
      omega
    exact hle.trans (h.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)))
  have hE : ∑ x∈E,degIn G C x≤2*a2 := by
    have h : ∀ x∈E,degIn G C x≤2 := by
      intro x hx
      have hh := mem_filter.mp hx
      have hd := h3 x hh.1
      omega
    have hh := sum_le_sum h
    rw [sum_const,nsmul_eq_mul] at hh
    change (∑ x∈E,degIn G C x) ≤ E.card*2 at hh
    omega
  have hI : ∑ x∈I,degIn G C x≤z2 := by
    have hh : ∀ x∈I,degIn G C x≤degIn G B x := by
      intro x hx
      have hh := mem_filter.mp hx
      have hd := h3 x hh.1
      omega
    exact (sum_le_sum hh).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega))
  have hdemand : ∀ y∈C,2≤2*degIn G M y+degIn G E y+degIn G I y := by
    intro y hy
    by_cases hM : 0<degIn G M y
    · omega
    · have hz : ∀ x∈G.neighborFinset y∩B,degIn G A x=1 := by
        intro x hx
        have hx' := mem_inter.mp hx
        have hp := hpos x hx'.2
        by_contra! hn
        have hm' : x∈G.neighborFinset y∩M := mem_inter.mpr ⟨hx'.1,mem_filter.mpr ⟨hx'.2,by omega⟩⟩
        have hh := card_pos.mpr ⟨x,hm'⟩
        change 0<degIn G M y at hh
        omega
      let O := (G.neighborFinset y∩B).filter
        (fun x=>degIn G B x=0 ∧ degIn G P x=0)
      have hO : O.card≤1 := hord y hy hz
      have hsub : G.neighborFinset y∩B ⊆
          O∪(G.neighborFinset y∩E)∪(G.neighborFinset y∩I) := by
        intro x hx
        have hx' := mem_inter.mp hx
        have hh := hz x hx
        by_cases he : 0<degIn G P x
        · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
            (mem_inter.mpr ⟨hx'.1,mem_filter.mpr ⟨hx'.2,hh,he⟩⟩))))
        · by_cases hi : 0<degIn G B x
          · exact mem_union.mpr (Or.inr
              (mem_inter.mpr ⟨hx'.1,mem_filter.mpr ⟨hx'.2,hh,hi⟩⟩))
          · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
              (mem_filter.mpr ⟨hx,by omega,by omega⟩))))
      have hl := card_le_card hsub
      have hc1 := card_union_le (O∪(G.neighborFinset y∩E)) (G.neighborFinset y∩I)
      have hc2 := card_union_le O (G.neighborFinset y∩E)
      change degIn G B y≤_ at hl
      change _≤_+degIn G I y at hc1
      change _≤O.card+degIn G E y at hc2
      have h3' := h4 y hy
      omega
  have hcharge := sum_le_sum hdemand
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,
    degIn_symm G C M,degIn_symm G C E,degIn_symm G C I] at hcharge
  have hcut : 2*f≤2*b+2*a2+z2 := by
    change C.card*2≤2*(∑ x∈M,degIn G C x)+(∑ x∈E,degIn G C x)+
      ∑ x∈I,degIn G C x at hcharge
    omega
  have h23 : (∑ x∈B,degIn G A x)+a2=16 := by
    have hh := sum_congr rfl h2
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,hA,degIn_symm G A B] at hh
    omega
  have hparent : ∑ x∈B,degIn G A x=B.card+b+2*c := by
    have he : ∀ x∈B,degIn G A x=1+(if degIn G A x=2 then 1 else 0)+
      (if degIn G A x=3 then 2 else 0) := by
      intro x hx
      have hh := h3 x hx
      have hp := hpos x hx
      split <;> split <;> omega
    rw [sum_congr rfl he,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,
      ←sum_filter,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
    change B.card+b+c*2=B.card+b+2*c
    omega
  have hdegree : (∑ x∈B,degIn G A x)+z2+3*f=3*B.card := by
    have hh := sum_congr rfl h3
    rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,degIn_symm G B C] at hh
    have hc := sum_congr rfl h4
    rw [sum_const,nsmul_eq_mul] at hc
    change (∑ x∈C,degIn G B x)=C.card*3 at hc
    change (∑ x∈B,degIn G A x)+z2+(∑ x∈C,degIn G B x)=B.card*3 at hh
    omega
  change 5*a2+6*b+16*c≤12
  omega

/-- A non-root neighbor of a root endpoint belongs to layer one. -/
theorem root_other_neighbor_layer_one {u v x : V} (hfar : ¬HasFarEdges G 4)
    (huv : G.Adj u v) (hux : G.Adj u x) (hxv : x≠v) :
    x∈edgeLayer G u v 1 := by
  have hd : G.dist u x=1 := G.dist_eq_one_iff_adj.mpr hux
  have ha := adj_active G hux
  have hn : edgeDepth G u v x≠0 := by
    intro h
    have hh : x∈edgeLayer G u v 0 := (edgeLayer_mem G).mpr ⟨ha,h⟩
    rw [edgeLayer_zero G hfar huv,mem_insert,mem_singleton] at hh
    exact hh.elim (fun he=>hux.ne he.symm) hxv
  exact (edgeLayer_mem G).mpr ⟨ha,by unfold edgeDepth at *; omega⟩

theorem edgeLayer_swap (u v : V) (k : ℕ) :
    edgeLayer G u v k=edgeLayer G v u k := by
  ext x
  simp only [edgeLayer_mem,edgeDepth,min_comm]

/-- The two other branches at either root are available as genuine
distinct first-layer vertices. -/
theorem root_two_branches {u v : V} (hc : CubicOnSupport G)
    (hfar : ¬HasFarEdges G 4) (huv : G.Adj u v) :
    ∃ b∈edgeLayer G u v 1,∃ c∈edgeLayer G u v 1,
      b≠c ∧ G.Adj u b ∧ G.Adj u c := by
  let S := (G.neighborFinset u).erase v
  have hv : v∈G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
  have hs : S.card=2 := by
    dsimp [S]
    rw [card_erase_of_mem hv,hc v u huv.symm]
  obtain ⟨b,c,hbc,he⟩ := card_eq_two.mp hs
  have hb : b∈S := by rw [he]; simp
  have hc' : c∈S := by rw [he]; simp
  obtain ⟨hbv,hbu⟩ := mem_erase.mp hb
  obtain ⟨hcv,hcu⟩ := mem_erase.mp hc'
  have hub := (G.mem_neighborFinset u b).mp hbu
  have huc := (G.mem_neighborFinset u c).mp hcu
  exact ⟨b,root_other_neighbor_layer_one G hfar huv hub hbv,
    c,root_other_neighbor_layer_one G hfar huv huc hcv,hbc,hub,huc⟩

/-- Actual no-far metric plus degree-three forces at most one
ordinary neighbor at every all-single-parent outside vertex. -/
theorem outside_ordinary_card {u v y : V} (hc : CubicOnSupport G)
    (hfar : ¬HasFarEdges G 4) (hg : GirthSix G) (huv : G.Adj u v)
    (hy : y∈edgeLayer G u v 4)
    (hsingle : ∀ x∈G.neighborFinset y∩edgeLayer G u v 3,
      degIn G (edgeLayer G u v 2) x=1) :
    ((G.neighborFinset y∩edgeLayer G u v 3).filter
      (fun x=>degIn G (edgeLayer G u v 3) x=0 ∧
        degIn G ((edgeLayer G u v 2).filter fun p=>0<degIn G (edgeLayer G u v 2) p) x=0)).card≤1 := by
  classical
  let A := edgeLayer G u v 2
  let B := edgeLayer G u v 3
  let P := A.filter fun p=>0<degIn G A p
  let S := G.neighborFinset y∩B
  let O := S.filter fun x=>degIn G B x=0 ∧ degIn G P x=0
  have hS : S.card=3 := by
    have he : S=G.neighborFinset y :=
      inter_eq_left.mpr (edgeLayer_four_neighbors G hfar huv hy)
    rw [he,active_degree G hc ((edgeLayer_mem G).mp hy).1]
  have hchoose : ∀ z : V,∃ p a r : V,z∈S →
      p∈A ∧ a∈edgeLayer G u v 1 ∧ (r=u ∨ r=v) ∧
      G.Adj z p ∧ G.Adj p a ∧ G.Adj a r := by
    intro z
    by_cases hz : z∈S
    · obtain ⟨p,hp,hzp⟩ := edge_predecessor G (mem_inter.mp hz).2
      obtain ⟨a,ha,hpa⟩ := edge_predecessor G hp
      rcases layer_one_root G hfar huv ha with hu|hv
      · exact ⟨p,a,u,fun _=>⟨hp,ha,Or.inl rfl,hzp,hpa,hu.symm⟩⟩
      · exact ⟨p,a,v,fun _=>⟨hp,ha,Or.inr rfl,hzp,hpa,hv.symm⟩⟩
    · exact ⟨u,u,u,fun hh=>(hz hh).elim⟩
  choose p a r hr using hchoose
  have sole : ∀ w∈S,∀ q∈A,G.Adj w q → q=p w := by
    intro w hw q hq hwq
    have h := hsingle w hw
    have hcard : (G.neighborFinset w∩A).card=1 := h
    exact card_le_one.mp (by omega : (G.neighborFinset w∩A).card≤1) q
      (mem_inter.mpr ⟨(G.mem_neighborFinset w q).mpr hwq,hq⟩) (p w)
      (mem_inter.mpr ⟨(G.mem_neighborFinset w (p w)).mpr (hr w hw).2.2.2.1,(hr w hw).1⟩)
  have hopposite : ∀ w∈O,∀ z∈S,z≠w → r z≠r w := by
    intro w hwo
    have hw := (mem_filter.mp hwo).1
    have ho := (mem_filter.mp hwo).2
    have hwp := hr w hw
    let t := if r w=u then v else u
    have hrt : r w≠t := by
      rcases hwp.2.2.1 with h|h
      · simp [t,h,huv.ne]
      · simp [t,h,huv.ne.symm]
    have hrtEdge : G.Adj (r w) t := by
      rcases hwp.2.2.1 with h|h
      · simpa [t,h] using huv
      · simpa [t,h,huv.ne.symm] using huv.symm
    have hroots : ∀ k,edgeLayer G (r w) t k=edgeLayer G u v k := by
      intro k
      rcases hwp.2.2.1 with h|h
      · simp [t,h]
      · simpa [t,h,huv.ne.symm] using edgeLayer_swap G v u k
    have hzeroW : ∀ x∈B,¬G.Adj w x := by
      intro x hx he
      have h : x∈G.neighborFinset w∩B := mem_inter.mpr ⟨(G.mem_neighborFinset w x).mpr he,hx⟩
      have hh := card_pos.mpr ⟨x,h⟩
      change 0<degIn G B w at hh
      omega
    have hP : degIn G A (p w)=0 := by
      by_contra! h
      have hh : p w∈G.neighborFinset w∩P := mem_inter.mpr
        ⟨(G.mem_neighborFinset w (p w)).mpr hwp.2.2.2.1,mem_filter.mpr ⟨hwp.1,by omega⟩⟩
      have hh' := card_pos.mpr ⟨p w,hh⟩
      change 0<degIn G P w at hh'
      omega
    have hzeroP : ∀ x∈A,¬G.Adj (p w) x := by
      intro x hx he
      have h : x∈G.neighborFinset (p w)∩A := mem_inter.mpr
        ⟨(G.mem_neighborFinset (p w) x).mpr he,hx⟩
      have hh := card_pos.mpr ⟨x,h⟩
      change 0<degIn G A (p w) at hh
      omega
    obtain ⟨b,hb,d,hd,hbd,htb,htd⟩ := root_two_branches G hc hfar hrtEdge.symm
    rw [edgeLayer_swap G t (r w) 1,hroots] at hb hd
    have hrequest : ∀ b∈edgeLayer G u v 1,G.Adj t b →
        ∃ z∈S,z≠w ∧ a z=b ∧ r z=t := by
      intro b hb htb
      have ww : w∈edgeLayer G (r w) t 3 := by rw [hroots]; exact (mem_inter.mp hw).2
      have pp : p w∈edgeLayer G (r w) t 2 := by rw [hroots]; exact hwp.1
      have aa : a w∈edgeLayer G (r w) t 1 := by rw [hroots]; exact hwp.2.1
      have bb : b∈edgeLayer G (r w) t 1 := by rwa [hroots]
      have yy : y∈edgeLayer G (r w) t 4 := by rwa [hroots]
      have hwy := ((G.mem_neighborFinset y w).mp (mem_inter.mp hw).1).symm
      have hh := ordinary_demands_opposite G hfar hg hrtEdge ww pp aa bb yy
        hwp.2.2.2.2.1 hwp.2.2.2.2.2 htb.symm hwy
        (by rw [hroots]; exact sole w hw)
        (by rw [hroots]; exact hzeroW)
        (by rw [hroots]; exact hzeroP)
      obtain ⟨z,hz,q,hq,hzw,hyz,hzq,hqb⟩ := hh
      rw [hroots] at hz hq
      have hzS : z∈S := mem_inter.mpr ⟨(G.mem_neighborFinset y z).mpr hyz,hz⟩
      have hq' := sole z hzS q hq hzq
      subst q
      have ha' := layer_two_unique_parent G hfar hg huv (hr z hzS).1
        (hr z hzS).2.1 hb (hr z hzS).2.2.2.2.1.symm hqb.symm
      have hroot : r z=t := by
        have hrz := (hr z hzS).2.2.1
        have hrt' : t=u ∨ t=v := by
          rcases hwp.2.2.1 with h|h
          · simp [t,h]
          · simp [t,h,huv.ne.symm]
        have hadj : G.Adj b (r z) := by rw [←ha']; exact (hr z hzS).2.2.2.2.2
        by_contra hn
        rcases hrz with hrz|hrz <;> rcases hrt' with ht|ht
        · exact hn (hrz.trans ht.symm)
        · exact layer_one_not_both G hg huv (hrz ▸ hadj).symm (ht ▸ htb)
        · exact layer_one_not_both G hg huv (ht ▸ htb) (hrz ▸ hadj).symm
        · exact hn (hrz.trans ht.symm)
      exact ⟨z,hzS,hzw,ha',hroot⟩
    obtain ⟨z1,hz1,hz1w,hz1b,hz1t⟩ := hrequest b hb htb
    obtain ⟨z2,hz2,hz2w,hz2b,hz2t⟩ := hrequest d hd htd
    have h12 : z1≠z2 := by intro he; rw [he] at hz1b; exact hbd (hz1b.symm.trans hz2b)
    have hsub : ({w,z1,z2}:Finset V)⊆S := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact hw
      · exact hz1
      · exact hz2
    have he : ({w,z1,z2}:Finset V)=S := eq_of_subset_of_card_le hsub (by
      rw [hS]
      simp [hz1w.symm,hz2w.symm,h12])
    intro z hz hzw
    rw [←he] at hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with h|h|h
    · exact (hzw h).elim
    · rw [h,hz1t]; exact hrt.symm
    · rw [h,hz2t]; exact hrt.symm
  change O.card≤1
  rw [card_le_one]
  intro w hw z hz
  by_contra! hn
  have hwS := (mem_filter.mp hw).1
  have hzS := (mem_filter.mp hz).1
  have hdiff := hopposite w hw z hzS hn.symm
  let T := (S.erase w).erase z
  have hzm : z∈S.erase w := mem_erase.mpr ⟨hn.symm,hzS⟩
  have hT : T.card=1 := by dsimp [T]; rw [card_erase_of_mem hzm,card_erase_of_mem hwS,hS]
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<T.card)
  obtain ⟨hxz,hx'⟩ := mem_erase.mp hx
  obtain ⟨hxw,hxS⟩ := mem_erase.mp hx'
  have h1 := hopposite w hw x hxS hxw
  have h2 := hopposite z hz x hxS hxz
  have hw' := (hr w hwS).2.2.1
  have hz' := (hr z hzS).2.2.1
  have hx'' := (hr x hxS).2.2.1
  rcases hw' with h|h <;> rcases hz' with j|j <;> rcases hx'' with k|k <;>
    first | exact hdiff (j.trans h.symm) | exact h1 (k.trans h.symm) | exact h2 (k.trans j.symm)

/-- Concrete 51-edge root inequality, no surrogate incidence premise. -/
theorem actual_edge_root_bound_51 {u v : V} (hc : CubicOnSupport G)
    (hfar : ¬HasFarEdges G 4) (hg : GirthSix G) (hm : G.edgeFinset.card=51)
    (huv : G.Adj u v) :
    5*(∑ x∈edgeLayer G u v 2,degIn G (edgeLayer G u v 2) x)+
    6*((edgeLayer G u v 3).filter fun x=>degIn G (edgeLayer G u v 2) x=2).card+
    16*((edgeLayer G u v 3).filter fun x=>degIn G (edgeLayer G u v 2) x=3).card≤12 := by
  have hA := edge_layer_two_card G hc hfar hg huv
  have hBC := edgeLayer_partition_51 G hc hfar hm huv
  rw [edge_layer_one_card G hc hfar hg huv,hA] at hBC
  apply adjacent_root_budget G (edgeLayer G u v 2) (edgeLayer G u v 3) (edgeLayer G u v 4) hA (by omega)
  · intro x hx
    have h := edgeInto_partition G hc (by decide : 0<2) hx
    have h1 := edgeInto_two_parent_count G hfar hg huv hx
    change (edgeInto G u v x 1).card+(edgeInto G u v x 2).card+(edgeInto G u v x 3).card=3 at h
    change (edgeInto G u v x 2).card+(edgeInto G u v x 3).card=2
    omega
  · intro x hx
    exact edgeInto_partition G hc (by decide : 0<3) hx
  · intro x hx
    obtain ⟨p,hp,hxp⟩ := edge_predecessor G hx
    exact card_pos.mpr ⟨p,mem_inter.mpr ⟨(G.mem_neighborFinset x p).mpr hxp,hp⟩⟩
  · intro x hx
    have he : G.neighborFinset x∩edgeLayer G u v 3=G.neighborFinset x :=
      inter_eq_left.mpr (edgeLayer_four_neighbors G hfar huv hx)
    change (G.neighborFinset x∩edgeLayer G u v 3).card=3
    rw [he,active_degree G hc ((edgeLayer_mem G).mp hx).1]
  · exact fun y hy=>outside_ordinary_card G hc hfar hg huv hy

/-- A root edge with an actual internal second-layer edge has
the unique 51-edge profile: precisely one internal second-layer
edge, all third-layer parents singleton, six outside vertices. -/
theorem root_internal_profile_51 {u v x y : V}
    (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4) (hg : GirthSix G)
    (hm : G.edgeFinset.card=51) (huv : G.Adj u v)
    (hx : x∈edgeLayer G u v 2) (hy : y∈edgeLayer G u v 2) (hxy : G.Adj x y) :
    (∑ w∈edgeLayer G u v 2,degIn G (edgeLayer G u v 2) w)=2 ∧
    (∀ w∈edgeLayer G u v 3,degIn G (edgeLayer G u v 2) w=1) ∧
    (edgeLayer G u v 3).card=14 ∧ (edgeLayer G u v 4).card=6 ∧
    (∑ w∈edgeLayer G u v 3,degIn G (edgeLayer G u v 3) w)=10 := by
  classical
  let A := edgeLayer G u v 2
  let B := edgeLayer G u v 3
  let C := edgeLayer G u v 4
  let t := ∑ w∈A,degIn G A w
  let b := (B.filter fun w=>degIn G A w=2).card
  let c := (B.filter fun w=>degIn G A w=3).card
  have hbound := actual_edge_root_bound_51 G hc hfar hg hm huv
  change 5*t+6*b+16*c≤12 at hbound
  have h1 : 0<degIn G A x := card_pos.mpr ⟨y,mem_inter.mpr
    ⟨(G.mem_neighborFinset x y).mpr hxy,hy⟩⟩
  have h2 : 0<degIn G A y := card_pos.mpr ⟨x,mem_inter.mpr
    ⟨(G.mem_neighborFinset y x).mpr hxy.symm,hx⟩⟩
  have hsub : ({x,y}:Finset V)⊆A := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact hx
    · exact hy
  have hsum : degIn G A x+degIn G A y≤t := by
    have h := sum_le_sum_of_subset_of_nonneg (f:=fun w=>degIn G A w) hsub (by intros; omega)
    rw [sum_insert (by simpa using hxy.ne),sum_singleton] at h
    exact h
  have ht : t=2 := by omega
  have hb : b=0 := by omega
  have hc' : c=0 := by omega
  have hsingle : ∀ w∈B,degIn G A w=1 := by
    intro w hw
    obtain ⟨p,hp,hwp⟩ := edge_predecessor G hw
    have hp' : 0<degIn G A w := card_pos.mpr ⟨p,mem_inter.mpr
      ⟨(G.mem_neighborFinset w p).mpr hwp,hp⟩⟩
    have h := edgeInto_partition G hc (by decide : 0<3) hw
    change degIn G A w+degIn G B w+degIn G C w=3 at h
    by_contra hn
    have hh : degIn G A w=2 ∨ degIn G A w=3 := by omega
    rcases hh with hh|hh
    · have hh' : 0<b := card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,hh⟩⟩
      omega
    · have hh' : 0<c := card_pos.mpr ⟨w,mem_filter.mpr ⟨hw,hh⟩⟩
      omega
  have h2deg : ∀ w∈A,degIn G A w+degIn G B w=2 := by
    intro w hw
    have h := edgeInto_partition G hc (by decide : 0<2) hw
    have h1 := edgeInto_two_parent_count G hfar hg huv hw
    change (edgeInto G u v w 1).card+degIn G A w+degIn G B w=3 at h
    omega
  have h23 := sum_congr rfl h2deg
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,edge_layer_two_card G hc hfar hg huv,
    degIn_symm G A B,sum_congr rfl hsingle,sum_const,nsmul_eq_mul,mul_one] at h23
  change t+B.card=8*2 at h23
  have h_B : B.card=14 := by omega
  have hpar := edgeLayer_partition_51 G hc hfar hm huv
  rw [edge_layer_one_card G hc hfar hg huv,edge_layer_two_card G hc hfar hg huv] at hpar
  change 4+8+B.card+C.card=32 at hpar
  have h_C : C.card=6 := by omega
  have h3deg : ∀ w∈B,degIn G A w+degIn G B w+degIn G C w=3 := by
    intro w hw
    exact edgeInto_partition G hc (by decide : 0<3) hw
  have h4deg : ∀ w∈C,degIn G B w=3 := by
    intro w hw
    have he : G.neighborFinset w∩B=G.neighborFinset w :=
      inter_eq_left.mpr (edgeLayer_four_neighbors G hfar huv hw)
    change (G.neighborFinset w∩B).card=3
    rw [he,active_degree G hc ((edgeLayer_mem G).mp hw).1]
  have h3sum := sum_congr rfl h3deg
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,degIn_symm G B C,
    sum_congr rfl hsingle,sum_congr rfl h4deg,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    mul_one,h_B,h_C] at h3sum
  change 14+(∑ w∈B,degIn G B w)+6*3=14*3 at h3sum
  refine ⟨ht,hsingle,h_B,h_C,?_⟩
  change (∑ w∈B,degIn G B w)=10
  omega

/-- Any path of length at most three is geodesic in girth at least six. -/
theorem short_path_geodesic_g6 (hg : GirthSix G) {x y : V}
    (p : G.Walk x y) (hp : p.IsPath) (hlen : p.length≤3) : G.dist x y=p.length := by
  have hle := G.dist_le p
  by_contra h
  obtain ⟨q,hq,hql⟩ := p.reachable.exists_path_of_dist
  have he := short_paths_unique_g6 G hg hp hq (by omega)
  have hh := congrArg Walk.length he
  omega

/-- A labeled cycle is an injected cyclic coordinate system, not a
graph automorphism. -/
structure Cycle6 where
  emb : Fin 6 ↪ V
  adj : ∀ i : Fin 6,G.Adj (emb i) (emb (i+1))

namespace Cycle6
variable {G} (T : Cycle6 G)

theorem ne {i j : Fin 6} (h : i≠j) : T.emb i≠T.emb j := fun hh=>h (T.emb.injective hh)

theorem root_internal_edge (hg : GirthSix G) :
    T.emb 3∈edgeLayer G (T.emb 0) (T.emb 1) 2 ∧
    T.emb 4∈edgeLayer G (T.emb 0) (T.emb 1) 2 ∧
    G.Adj (T.emb 3) (T.emb 4) := by
  have e01 : G.Adj (T.emb 0) (T.emb 1) := T.adj 0
  have e12 : G.Adj (T.emb 1) (T.emb 2) := T.adj 1
  have e23 : G.Adj (T.emb 2) (T.emb 3) := T.adj 2
  have e34 : G.Adj (T.emb 3) (T.emb 4) := T.adj 3
  have e45 : G.Adj (T.emb 4) (T.emb 5) := T.adj 4
  have e50 : G.Adj (T.emb 5) (T.emb 0) := T.adj 5
  let p := Walk.cons e01 (Walk.cons e12 (Walk.cons e23 Walk.nil))
  let q := Walk.cons e12 (Walk.cons e23 Walk.nil)
  let a := Walk.cons e50.symm (Walk.cons e45.symm Walk.nil)
  let b := Walk.cons e12 (Walk.cons e23 (Walk.cons e34 Walk.nil))
  have hp : p.IsPath := by
    simp [p,Walk.isPath_def,T.ne (by decide : (0:Fin 6)≠1),
      T.ne (by decide : (0:Fin 6)≠2),T.ne (by decide : (0:Fin 6)≠3),
      T.ne (by decide : (1:Fin 6)≠2),T.ne (by decide : (1:Fin 6)≠3),
      T.ne (by decide : (2:Fin 6)≠3)]
  have hq : q.IsPath := by
    simp [q,Walk.isPath_def,T.ne (by decide : (1:Fin 6)≠2),
      T.ne (by decide : (1:Fin 6)≠3),T.ne (by decide : (2:Fin 6)≠3)]
  have ha : a.IsPath := by
    simp [a,Walk.isPath_def,T.ne (by decide : (0:Fin 6)≠5),
      T.ne (by decide : (0:Fin 6)≠4),T.ne (by decide : (5:Fin 6)≠4)]
  have hb : b.IsPath := by
    simp [b,Walk.isPath_def,T.ne (by decide : (1:Fin 6)≠2),
      T.ne (by decide : (1:Fin 6)≠3),T.ne (by decide : (1:Fin 6)≠4),
      T.ne (by decide : (2:Fin 6)≠3),T.ne (by decide : (2:Fin 6)≠4),
      T.ne (by decide : (3:Fin 6)≠4)]
  have dp := short_path_geodesic_g6 G hg p hp (by simp [p])
  have dq := short_path_geodesic_g6 G hg q hq (by simp [q])
  have da := short_path_geodesic_g6 G hg a ha (by simp [a])
  have db := short_path_geodesic_g6 G hg b hb (by simp [b])
  simp [p] at dp
  simp [q] at dq
  simp [a] at da
  simp [b] at db
  exact ⟨(edgeLayer_mem G).mpr ⟨adj_active G e23,by simp [edgeDepth,dp,dq]⟩,
    (edgeLayer_mem G).mpr ⟨adj_active G e34,by simp [edgeDepth,da,db]⟩,e34⟩

theorem root_profile_51 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51) :
    (∑ w∈edgeLayer G (T.emb 0) (T.emb 1) 2,degIn G (edgeLayer G (T.emb 0) (T.emb 1) 2) w)=2 ∧
    (∀ w∈edgeLayer G (T.emb 0) (T.emb 1) 3,degIn G (edgeLayer G (T.emb 0) (T.emb 1) 2) w=1) ∧
    (edgeLayer G (T.emb 0) (T.emb 1) 3).card=14 ∧
    (edgeLayer G (T.emb 0) (T.emb 1) 4).card=6 ∧
    (∑ w∈edgeLayer G (T.emb 0) (T.emb 1) 3,degIn G (edgeLayer G (T.emb 0) (T.emb 1) 3) w)=10 := by
  obtain ⟨hx,hy,hxy⟩ := T.root_internal_edge hg
  exact root_internal_profile_51 G hc hfar hg hm (T.adj 0) hx hy hxy

end Cycle6

#print axioms near_edges
#print axioms edge_active_reachable
#print axioms edgeDepth_le_four
#print axioms edgeLayer_four_neighbors
#print axioms edgeLayer_partition_51
#print axioms edge_layer_one_card
#print axioms edge_layer_two_card
#print axioms ordinary_demands_opposite
#print axioms adjacent_root_budget
#print axioms outside_ordinary_card
#print axioms actual_edge_root_bound_51
#print axioms root_internal_profile_51
#print axioms Cycle6.root_profile_51

end Erdos934Subcubic
