/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Direct cubic specialization of the C9-free theorem of
Cambie–Cames van Batenburg–de Joannis de Verclos–Kang,
Maximising line subgraphs of diameter at most t,
arXiv:2103.11898v2, Theorem 10. No historical novelty claim.
-/
import GirthSevenShell
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def NoNineCycle : Prop := ∀ {v : V} (p : G.Walk v v),p.IsCycle → p.length≠9

/-- A marked first neighbor of a depth-four vertex supplies an actual
four-step geodesic with the indicated root layers. -/
theorem label_four_route {r u x : V} (hx : x∈layer G r 4) (hu : u∈labels G r x) :
    ∃ p q : V,G.Adj r u ∧ G.Adj u p ∧ G.Adj p q ∧ G.Adj q x ∧
      G.dist r u=1 ∧ G.dist r p=2 ∧ G.dist r q=3 ∧ G.dist u q=2 := by
  obtain ⟨hru,hd⟩ := (mem_labels G).mp hu
  have hx4 := ((mem_layer G).mp hx).2
  obtain ⟨q,hxq,hq⟩ := predecessor G (by omega : 0<G.dist u x)
  obtain ⟨p,hqp,hp⟩ := predecessor G (by omega : 0<G.dist u q)
  have hup : G.Adj u p := G.dist_eq_one_iff_adj.mp (by omega)
  have hu1 := G.dist_eq_one_iff_adj.mpr hru
  have hpq := hqp.diff_dist_adj (u:=r)
  have hqx := hxq.diff_dist_adj (u:=r)
  have hup' := hup.diff_dist_adj (u:=r)
  exact ⟨p,q,hru,hup,hqp.symm,hxq.symm,hu1,by omega,by omega,by omega⟩

/-- In a C9-free graph, two adjacent fourth-layer vertices must have
the same root-first-neighbor labels. A missing label would make
two geodesics disjoint away from the root, creating an actual C9. -/
theorem four_edge_label_subset (h9 : NoNineCycle G) {r x y : V}
    (hx : x∈layer G r 4) (hy : y∈layer G r 4) (hxy : G.Adj x y) :
    labels G r y⊆labels G r x := by
  intro w hw
  by_contra hmissing
  have hx4 := ((mem_layer G).mp hx).2
  have hy4 := ((mem_layer G).mp hy).2
  obtain ⟨u,hu⟩ := label_nonempty G (by omega : 0<G.dist r x)
  have huw : u≠w := fun h=>hmissing (h ▸ hu)
  obtain ⟨p,q,hru,hup,hpq,hqx,hu1,hp2,hq3,huq⟩ := label_four_route G hx hu
  obtain ⟨t,s,hrw,hwt,hts,hsy,hw1,ht2,hs3,hws⟩ := label_four_route G hy hw
  have hr0 : G.dist r r=0 := by simp
  have hlow := hrw.diff_dist_adj (u:=x)
  rw [G.dist_comm (u:=x) (v:=r),G.dist_comm (u:=x) (v:=w),hx4] at hlow
  have hpt : p≠t := by
    intro he
    have hwp : G.dist w p=1 := by rw [he]; exact G.dist_eq_one_iff_adj.mpr hwt
    have h1 := hpq.diff_dist_adj (u:=w)
    have h2 := hqx.diff_dist_adj (u:=w)
    exact hmissing ((mem_labels G).mpr ⟨hrw,by omega⟩)
  have hqs : q≠s := by
    intro he
    have hwq : G.dist w q=2 := by rwa [he]
    have h1 := hqx.diff_dist_adj (u:=w)
    exact hmissing ((mem_labels G).mpr ⟨hrw,by omega⟩)
  have hne01 : u≠p := by
    intro he
    rw [he] at hu1
    omega
  have hne02 : u≠q := by
    intro he
    rw [he] at hu1
    omega
  have hne03 : u≠x := by
    intro he
    rw [he] at hu1
    omega
  have hne04 : u≠y := by
    intro he
    rw [he] at hu1
    omega
  have hne05 : u≠s := by
    intro he
    rw [he] at hu1
    omega
  have hne06 : u≠t := by
    intro he
    rw [he] at hu1
    omega
  have hne07 : u≠w := huw
  have hne08 : u≠r := by
    intro he
    rw [he] at hu1
    omega
  have hne12 : p≠q := by
    intro he
    rw [he] at hp2
    omega
  have hne13 : p≠x := by
    intro he
    rw [he] at hp2
    omega
  have hne14 : p≠y := by
    intro he
    rw [he] at hp2
    omega
  have hne15 : p≠s := by
    intro he
    rw [he] at hp2
    omega
  have hne16 : p≠t := hpt
  have hne17 : p≠w := by
    intro he
    rw [he] at hp2
    omega
  have hne18 : p≠r := by
    intro he
    rw [he] at hp2
    omega
  have hne23 : q≠x := by
    intro he
    rw [he] at hq3
    omega
  have hne24 : q≠y := by
    intro he
    rw [he] at hq3
    omega
  have hne25 : q≠s := hqs
  have hne26 : q≠t := by
    intro he
    rw [he] at hq3
    omega
  have hne27 : q≠w := by
    intro he
    rw [he] at hq3
    omega
  have hne28 : q≠r := by
    intro he
    rw [he] at hq3
    omega
  have hne34 : x≠y := hxy.ne
  have hne35 : x≠s := by
    intro he
    rw [he] at hx4
    omega
  have hne36 : x≠t := by
    intro he
    rw [he] at hx4
    omega
  have hne37 : x≠w := by
    intro he
    rw [he] at hx4
    omega
  have hne38 : x≠r := by
    intro he
    rw [he] at hx4
    omega
  have hne45 : y≠s := by
    intro he
    rw [he] at hy4
    omega
  have hne46 : y≠t := by
    intro he
    rw [he] at hy4
    omega
  have hne47 : y≠w := by
    intro he
    rw [he] at hy4
    omega
  have hne48 : y≠r := by
    intro he
    rw [he] at hy4
    omega
  have hne56 : s≠t := by
    intro he
    rw [he] at hs3
    omega
  have hne57 : s≠w := by
    intro he
    rw [he] at hs3
    omega
  have hne58 : s≠r := by
    intro he
    rw [he] at hs3
    omega
  have hne67 : t≠w := by
    intro he
    rw [he] at ht2
    omega
  have hne68 : t≠r := by
    intro he
    rw [he] at ht2
    omega
  have hne78 : w≠r := by
    intro he
    rw [he] at hw1
    omega
  let path : G.Walk u r := Walk.cons hup (Walk.cons hpq (Walk.cons hqx
    (Walk.cons hxy (Walk.cons hsy.symm (Walk.cons hts.symm
    (Walk.cons hwt.symm (Walk.cons hrw.symm Walk.nil)))))))
  have hpath : path.IsPath := by
    simp [path,Walk.isPath_def,hne01,hne02,hne03,hne04,hne05,hne06,hne07,hne08,hne12,hne13,hne14,hne15,hne16,hne17,hne18,hne23,hne24,hne25,hne26,hne27,hne28,hne34,hne35,hne36,hne37,hne38,hne45,hne46,hne47,hne48,hne56,hne57,hne58,hne67,hne68,hne78]
  let cyc : G.Walk r r := Walk.cons hru path
  have hcyc : cyc.IsCycle := (Walk.isCycle_iff_isPath_tail_and_le_length).mpr
    ⟨by simpa [cyc] using hpath,by simp [cyc,path]⟩
  exact h9 cyc hcyc (by simp [cyc,path])

theorem four_edge_all_labels (hf : ¬HasFarEdges G 4) (h9 : NoNineCycle G)
    {r x y : V} (hx : x∈layer G r 4) (hy : y∈layer G r 4) (hxy : G.Adj x y) :
    G.neighborFinset r⊆labels G r x := by
  have hcov := layer_four_labels_cover_g7 G hf hx hy hxy
  have hs := four_edge_label_subset G h9 hx hy hxy
  intro u hu
  rcases mem_union.mp (hcov hu) with h|h
  · exact h
  · exact hs h

theorem four_five_all_labels (hf : ¬HasFarEdges G 4)
    {r x y : V} (hx : x∈layer G r 4) (hy : y∈layer G r 5) (hxy : G.Adj x y) :
    G.neighborFinset r⊆labels G r x := by
  intro b hb
  have hrb := (G.mem_neighborFinset _ _).mp hb
  have hx4 := ((mem_layer G).mp hx).2
  have hy5 := ((mem_layer G).mp hy).2
  have hbx := hrb.diff_dist_adj (u:=x)
  have hby := hrb.diff_dist_adj (u:=y)
  rw [G.dist_comm (u:=x) (v:=r),G.dist_comm (u:=x) (v:=b),hx4] at hbx
  rw [G.dist_comm (u:=y) (v:=r),G.dist_comm (u:=y) (v:=b),hy5] at hby
  obtain ⟨a,ha,c,hc,p,hp⟩ := near_edges G hf hrb hxy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hc
  rcases ha with ha|ha <;> subst a <;> rcases hc with hc|hc <;> subst c
  · have := G.dist_le p; omega
  · have := G.dist_le p; omega
  · have h := G.dist_le p
    exact (mem_labels G).mpr ⟨hrb,by omega⟩
  · have := G.dist_le p; omega

theorem no_five_five (hf : ¬HasFarEdges G 4) {r x y : V}
    (hr : r∈active G) (hx : x∈layer G r 5) (hy : y∈layer G r 5) : ¬G.Adj x y := by
  intro hxy
  obtain ⟨b,hb⟩ := card_pos.mp (mem_filter.mp hr).2
  have hrb := (G.mem_neighborFinset _ _).mp hb
  have hx5 := ((mem_layer G).mp hx).2
  have hy5 := ((mem_layer G).mp hy).2
  have hbx := hrb.diff_dist_adj (u:=x)
  have hby := hrb.diff_dist_adj (u:=y)
  rw [G.dist_comm (u:=x) (v:=r),G.dist_comm (u:=x) (v:=b),hx5] at hbx
  rw [G.dist_comm (u:=y) (v:=r),G.dist_comm (u:=y) (v:=b),hy5] at hby
  obtain ⟨a,ha,c,hc,p,hp⟩ := near_edges G hf hrb hxy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hc
  rcases ha with ha|ha <;> subst a <;> rcases hc with hc|hc <;> subst c <;>
    have := G.dist_le p <;> omega

#print axioms label_four_route
#print axioms four_edge_label_subset
#print axioms four_edge_all_labels
#print axioms four_five_all_labels
#print axioms no_five_five
end Erdos934Subcubic
