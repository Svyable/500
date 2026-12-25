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

/-- A simple length-four path cannot have endpoints at distance
zero or one in girth at least six. -/
theorem four_path_dist_ge_two (hg : GirthSix G) {x y : V}
    (p : G.Walk x y) (hp : p.IsPath) (hlen : p.length=4) : 2≤G.dist x y := by
  by_contra! h
  obtain ⟨q,hq,hql⟩ := p.reachable.exists_path_of_dist
  have he := short_paths_unique_g6 G hg hp hq (by omega)
  have hh := congrArg Walk.length he
  omega

/-- Exact central-edge profile of every length-five alternative
path to a root edge. -/
theorem five_path_internal_edge {u v : V} (hg : GirthSix G)
    (p : G.Walk u v) (hp : p.IsPath) (hlen : p.length=5) :
    p.getVert 2∈edgeLayer G u v 2 ∧ p.getVert 3∈edgeLayer G u v 2 ∧
      G.Adj (p.getVert 2) (p.getVert 3) := by
  have h2 := p.adj_getVert_succ (by omega : 2<p.length)
  have hdu2 := short_path_geodesic_g6 G hg (p.take 2) (hp.take 2) (by simp [Walk.take_length,hlen])
  have hdv2 := short_path_geodesic_g6 G hg (p.drop 2).reverse (hp.drop 2).reverse
    (by simp [Walk.drop_length,hlen])
  have hdu3 := short_path_geodesic_g6 G hg (p.take 3) (hp.take 3) (by simp [Walk.take_length,hlen])
  have hdv3 := short_path_geodesic_g6 G hg (p.drop 3).reverse (hp.drop 3).reverse
    (by simp [Walk.drop_length,hlen])
  norm_num [Walk.take_length,Walk.drop_length,hlen] at hdu2 hdv2 hdu3 hdv3
  exact ⟨(edgeLayer_mem G).mpr ⟨adj_active G h2.symm,by simp [edgeDepth,hdu2,hdv2]⟩,
    (edgeLayer_mem G).mpr ⟨adj_active G h2,by simp [edgeDepth,hdu3,hdv3]⟩,h2⟩

/-- No length-six alternative path can coexist with a six-cycle
root profile. Its central vertex has two distinct second-shell parents. -/
theorem no_six_path_of_singleton_profile {u v : V} (hg : GirthSix G)
    (hs : ∀ x∈edgeLayer G u v 3,degIn G (edgeLayer G u v 2) x=1)
    (p : G.Walk u v) (hp : p.IsPath) (hlen : p.length=6) : False := by
  have h23 := p.adj_getVert_succ (by omega : 2<p.length)
  have h34 := p.adj_getVert_succ (by omega : 3<p.length)
  have hdu3 := short_path_geodesic_g6 G hg (p.take 3) (hp.take 3) (by simp [Walk.take_length,hlen])
  have hdv3 := short_path_geodesic_g6 G hg (p.drop 3).reverse (hp.drop 3).reverse
    (by simp [Walk.drop_length,hlen])
  have hdu2 := short_path_geodesic_g6 G hg (p.take 2) (hp.take 2) (by simp [Walk.take_length,hlen])
  have hdv4 := short_path_geodesic_g6 G hg (p.drop 4).reverse (hp.drop 4).reverse
    (by simp [Walk.drop_length,hlen])
  have hdv2 := four_path_dist_ge_two G hg (p.drop 2).reverse (hp.drop 2).reverse
    (by simp [Walk.drop_length,hlen])
  have hdu4 := four_path_dist_ge_two G hg (p.take 4) (hp.take 4)
    (by simp [Walk.take_length,hlen])
  norm_num [Walk.take_length,Walk.drop_length,hlen] at hdu3 hdv3 hdu2 hdv4
  have h3 : p.getVert 3∈edgeLayer G u v 3 := (edgeLayer_mem G).mpr
    ⟨adj_active G h23,by simp [edgeDepth,hdu3,hdv3]⟩
  have h2 : p.getVert 2∈edgeLayer G u v 2 := (edgeLayer_mem G).mpr
    ⟨adj_active G h23.symm,by simp [edgeDepth,hdu2,hdv2]⟩
  have h4 : p.getVert 4∈edgeLayer G u v 2 := (edgeLayer_mem G).mpr
    ⟨adj_active G h34,by simpa [edgeDepth,hdv4] using min_eq_right hdu4⟩
  have hneq : p.getVert 2≠p.getVert 4 := by
    intro h
    have he := hp.getVert_injOn (show 2∈({i : ℕ | i≤p.length}:Set ℕ) by simp [hlen])
      (show 4∈({i : ℕ | i≤p.length}:Set ℕ) by simp [hlen]) h
    omega
  have hcard := hs _ h3
  change (G.neighborFinset (p.getVert 3)∩edgeLayer G u v 2).card=1 at hcard
  have he := card_le_one.mp (by omega : (G.neighborFinset (p.getVert 3)∩edgeLayer G u v 2).card≤1)
  exact hneq (he _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h23.symm,h2⟩)
    _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h34,h4⟩))

/-- A total internal-degree budget of two does not merely bound the
number of edges; it identifies every endpoint of every internal edge. -/
theorem degree_two_support {A : Finset V} {x y z : V}
    (h : ∑ w∈A,degIn G A w=2) (hx : x∈A) (hy : y∈A) (hxy : G.Adj x y)
    (hz : z∈A) (hzpos : 0<degIn G A z) : z=x ∨ z=y := by
  by_contra! hn
  have hxpos : 0<degIn G A x := card_pos.mpr ⟨y,mem_inter.mpr
    ⟨(G.mem_neighborFinset x y).mpr hxy,hy⟩⟩
  have hypos : 0<degIn G A y := card_pos.mpr ⟨x,mem_inter.mpr
    ⟨(G.mem_neighborFinset y x).mpr hxy.symm,hx⟩⟩
  have hsub : ({x,y,z}:Finset V)⊆A := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl <;> assumption
  have hh := sum_le_sum_of_subset_of_nonneg (f:=fun w=>degIn G A w) hsub (by intros; omega)
  rw [sum_insert (by simp [hxy.ne,hn.1.symm]),sum_insert (by simpa using hn.2.symm),
    sum_singleton,h] at hh
  omega

namespace Cycle6
variable {G} (T : Cycle6 G)

/-- Real graph consequence: at a six-cycle root, no length-six
alternative simple path exists. -/
theorem no_seven_overlap (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51)
    (p : G.Walk (T.emb 0) (T.emb 1)) (hp : p.IsPath) (hlen : p.length=6) : False := by
  exact no_six_path_of_singleton_profile G hg (T.root_profile_51 hc hfar hg hm).2.1 p hp hlen

/-- The middle edge of any length-five alternative is the already
present middle edge, irrespective of any automorphism. -/
theorem six_overlap_middle (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51)
    (p : G.Walk (T.emb 0) (T.emb 1)) (hp : p.IsPath) (hlen : p.length=5) :
    (p.getVert 2=T.emb 3 ∨ p.getVert 2=T.emb 4) ∧
    (p.getVert 3=T.emb 3 ∨ p.getVert 3=T.emb 4) := by
  obtain ⟨h2,h3,h23⟩ := five_path_internal_edge G hg p hp hlen
  obtain ⟨hx,hy,hxy⟩ := T.root_internal_edge hg
  have hsum := (T.root_profile_51 hc hfar hg hm).1
  have hp2 : 0<degIn G (edgeLayer G (T.emb 0) (T.emb 1) 2) (p.getVert 2) :=
    card_pos.mpr ⟨p.getVert 3,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h23,h3⟩⟩
  have hp3 : 0<degIn G (edgeLayer G (T.emb 0) (T.emb 1) 2) (p.getVert 3) :=
    card_pos.mpr ⟨p.getVert 2,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h23.symm,h2⟩⟩
  exact ⟨degree_two_support G hsum hx hy hxy h2 hp2,
    degree_two_support G hsum hx hy hxy h3 hp3⟩

end Cycle6

namespace Cycle6
variable {G} (T : Cycle6 G)

/-- Cyclic and reflected coordinates are purely label changes. -/
def rotate (i : Fin 6) : Cycle6 G where
  emb := ⟨fun j=>T.emb (i+j),fun a b h=> add_left_cancel (T.emb.injective h)⟩
  adj := fun j=>by
    change G.Adj (T.emb (i+j)) (T.emb (i+(j+1)))
    simpa only [add_assoc] using T.adj (i+j)

def reflect (i : Fin 6) : Cycle6 G where
  emb := ⟨fun j=>T.emb (i-j),fun a b h=>by
    have he := T.emb.injective h
    exact (by decide : ∀ i a b : Fin 6,i-a=i-b → a=b) i a b he⟩
  adj := fun j=>by
    have h := (by decide : ∀ i j : Fin 6,i-(j+1)+1=i-j) i j
    change G.Adj (T.emb (i-j)) (T.emb (i-(j+1)))
    simpa only [h] using (T.adj (i-(j+1))).symm

/-- A path with its internal vertices outside the cycle cannot join
the endpoints of a short cycle arc at combined length at most seven.
The auxiliary tail returns to branch one, so the actual adjacent
root profile is consumed, not postulated. -/
theorem no_external_append (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51)
    {j : Fin 6} (p : G.Walk (T.emb 0) (T.emb j))
    (hp : p.IsPath)
    (hout : ∀ k,0<k → k<p.length → ∀ i : Fin 6,p.getVert k≠T.emb i)
    (q : G.Walk (T.emb j) (T.emb 1)) (hq : q.IsPath)
    (hlen : 2≤p.length+q.length) (hql : q.length≤2) (hcap : p.length+q.length≤6)
    (hlabels : ∀ z∈q.support.tail, ∃ i : Fin 6,i≠0 ∧ i≠j ∧ z=T.emb i) : False := by
  have hdis : p.support.Disjoint q.support.tail := by
    intro z hz hz'
    obtain ⟨i,hi0,hij,rfl⟩ := hlabels z hz'
    obtain ⟨k,hk,hkl⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    by_cases h0 : k=0
    · subst k
      simp at hk
      exact hi0 hk.symm
    by_cases hl : k=p.length
    · subst k
      simp at hk
      exact hij hk.symm
    exact hout k (by omega) (by omega) i hk
  have hpath : (p.append q).IsPath := (Walk.isPath_append p q).mpr ⟨hp,hq.tail,hdis⟩
  have hl : (p.append q).length=p.length+q.length := Walk.length_append p q
  by_cases hsmall : (p.append q).length≤4
  · let w := Walk.cons (T.adj 0) Walk.nil
    have hw : w.IsPath := by simp [w,Walk.isPath_def,T.ne (by decide : (0:Fin 6)≠1)]
    have he := short_paths_unique_g6 G hg hpath hw (by simp [w]; omega)
    have he' := congrArg Walk.length he
    simp [w] at he'
    omega
  · have h5or6 : (p.append q).length=5 ∨ (p.append q).length=6 := by omega
    rcases h5or6 with h5|h6
    · have hmids := (T.six_overlap_middle hc hfar hg hm (p.append q) hpath h5).1
      have hpl : 2<p.length := by omega
      have hget : (p.append q).getVert 2=p.getVert 2 := by
        rw [Walk.getVert_append]
        simp [show 2<p.length by omega]
      rw [hget] at hmids
      exact hmids.elim (hout 2 (by decide) hpl 3) (hout 2 (by decide) hpl 4)
    · exact T.no_seven_overlap hc hfar hg hm (p.append q) hpath h6

/-- The common short-arc obstruction for the three possible cyclic
distances. -/
theorem no_external_short_arc (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51)
    {j : Fin 6} (hj : 0<j.val ∧ j.val≤3)
    (p : G.Walk (T.emb 0) (T.emb j)) (hp : p.IsPath)
    (hlen : 3≤p.length+j.val) (hcap : p.length+j.val≤7)
    (hout : ∀ k,0<k → k<p.length → ∀ i : Fin 6,p.getVert k≠T.emb i) : False := by
  fin_cases j
  · norm_num at hj
  · let q : G.Walk (T.emb 1) (T.emb 1) := Walk.nil
    exact T.no_external_append hc hfar hg hm p hp hout q (by simp [q])
      (by norm_num at hlen; simp [q] <;> omega) (by simp [q]) (by norm_num at hcap; simp [q] <;> omega) (by simp [q])
  · let q : G.Walk (T.emb 2) (T.emb 1) := Walk.cons (T.adj 1).symm Walk.nil
    have hq : q.IsPath := by simp [q,Walk.isPath_def,T.ne (by decide : (2:Fin 6)≠1)]
    apply T.no_external_append hc hfar hg hm p hp hout q hq (by norm_num at hlen; simp [q] <;> omega) (by simp [q])
    · norm_num at hcap; simp [q] <;> omega
    · intro z hz
      simp [q] at hz
      exact ⟨1,by decide,by decide,hz⟩
  · let q : G.Walk (T.emb 3) (T.emb 1) :=
      Walk.cons (T.adj 2).symm (Walk.cons (T.adj 1).symm Walk.nil)
    have hq : q.IsPath := by simp [q,Walk.isPath_def,T.ne (by decide : (3:Fin 6)≠2),
      T.ne (by decide : (3:Fin 6)≠1),T.ne (by decide : (2:Fin 6)≠1)]
    apply T.no_external_append hc hfar hg hm p hp hout q hq (by norm_num at hlen; simp [q] <;> omega) (by simp [q])
    · norm_num at hcap; simp [q] <;> omega
    · intro z hz
      simp [q] at hz
      rcases hz with hz|hz
      · exact ⟨2,by decide,by decide,hz⟩
      · exact ⟨1,by decide,by decide,hz⟩
  · norm_num at hj
  · norm_num at hj

end Cycle6

namespace Cycle6
variable {G} (T : Cycle6 G)

/-- Cyclic separation, a coordinate invariant under rotation and
reflection. -/
def cyclicDist (i j : Fin 6) : ℕ := min (j-i).val (i-j).val

/-- The detour obstruction holds simultaneously at every pair of
cycle vertices. Rotation/reflection only relabels the chosen cycle. -/
theorem no_external_detour (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hg : GirthSix G) (hm : G.edgeFinset.card=51)
    {i j : Fin 6} (hne : i≠j)
    (p : G.Walk (T.emb i) (T.emb j)) (hp : p.IsPath)
    (hlen : 3≤p.length+cyclicDist i j) (hcap : p.length+cyclicDist i j≤7)
    (hout : ∀ k,0<k → k<p.length → ∀ l : Fin 6,p.getVert k≠T.emb l) : False := by
  fin_cases i <;> fin_cases j
  · exact hne rfl
  · exact (T.rotate 0).no_external_short_arc hc hfar hg hm (j:=1)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((0:Fin 6)+l))
  · exact (T.rotate 0).no_external_short_arc hc hfar hg hm (j:=2)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((0:Fin 6)+l))
  · exact (T.rotate 0).no_external_short_arc hc hfar hg hm (j:=3)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((0:Fin 6)+l))
  · exact (T.reflect 0).no_external_short_arc hc hfar hg hm (j:=2)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((0:Fin 6)-l))
  · exact (T.reflect 0).no_external_short_arc hc hfar hg hm (j:=1)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((0:Fin 6)-l))
  · exact (T.reflect 1).no_external_short_arc hc hfar hg hm (j:=1)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((1:Fin 6)-l))
  · exact hne rfl
  · exact (T.rotate 1).no_external_short_arc hc hfar hg hm (j:=1)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((1:Fin 6)+l))
  · exact (T.rotate 1).no_external_short_arc hc hfar hg hm (j:=2)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((1:Fin 6)+l))
  · exact (T.rotate 1).no_external_short_arc hc hfar hg hm (j:=3)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((1:Fin 6)+l))
  · exact (T.reflect 1).no_external_short_arc hc hfar hg hm (j:=2)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((1:Fin 6)-l))
  · exact (T.reflect 2).no_external_short_arc hc hfar hg hm (j:=2)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((2:Fin 6)-l))
  · exact (T.reflect 2).no_external_short_arc hc hfar hg hm (j:=1)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((2:Fin 6)-l))
  · exact hne rfl
  · exact (T.rotate 2).no_external_short_arc hc hfar hg hm (j:=1)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((2:Fin 6)+l))
  · exact (T.rotate 2).no_external_short_arc hc hfar hg hm (j:=2)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((2:Fin 6)+l))
  · exact (T.rotate 2).no_external_short_arc hc hfar hg hm (j:=3)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((2:Fin 6)+l))
  · exact (T.rotate 3).no_external_short_arc hc hfar hg hm (j:=3)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((3:Fin 6)+l))
  · exact (T.reflect 3).no_external_short_arc hc hfar hg hm (j:=2)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((3:Fin 6)-l))
  · exact (T.reflect 3).no_external_short_arc hc hfar hg hm (j:=1)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((3:Fin 6)-l))
  · exact hne rfl
  · exact (T.rotate 3).no_external_short_arc hc hfar hg hm (j:=1)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((3:Fin 6)+l))
  · exact (T.rotate 3).no_external_short_arc hc hfar hg hm (j:=2)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((3:Fin 6)+l))
  · exact (T.rotate 4).no_external_short_arc hc hfar hg hm (j:=2)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((4:Fin 6)+l))
  · exact (T.rotate 4).no_external_short_arc hc hfar hg hm (j:=3)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((4:Fin 6)+l))
  · exact (T.reflect 4).no_external_short_arc hc hfar hg hm (j:=2)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((4:Fin 6)-l))
  · exact (T.reflect 4).no_external_short_arc hc hfar hg hm (j:=1)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((4:Fin 6)-l))
  · exact hne rfl
  · exact (T.rotate 4).no_external_short_arc hc hfar hg hm (j:=1)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((4:Fin 6)+l))
  · exact (T.rotate 5).no_external_short_arc hc hfar hg hm (j:=1)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((5:Fin 6)+l))
  · exact (T.rotate 5).no_external_short_arc hc hfar hg hm (j:=2)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((5:Fin 6)+l))
  · exact (T.rotate 5).no_external_short_arc hc hfar hg hm (j:=3)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((5:Fin 6)+l))
  · exact (T.reflect 5).no_external_short_arc hc hfar hg hm (j:=2)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((5:Fin 6)-l))
  · exact (T.reflect 5).no_external_short_arc hc hfar hg hm (j:=1)
      (by decide) p hp (by exact hlen) (by exact hcap)
      (fun k hk hkl l=>hout k hk hkl ((5:Fin 6)-l))
  · exact hne rfl

end Cycle6

#print axioms five_path_internal_edge
#print axioms no_six_path_of_singleton_profile
#print axioms Cycle6.six_overlap_middle
#print axioms Cycle6.no_seven_overlap
#print axioms Cycle6.no_external_short_arc
#print axioms Cycle6.no_external_detour
end Erdos934Subcubic
