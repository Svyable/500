/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AdjacentRoot

/-! Exact 48-edge adaptation of the certified 51-edge adjacent-root ledger.
All actual graph geometry is imported unchanged. The scalar ledger is copied
only to change |B|+|C|=20 to 18 and the exact tariff from 12 to 22,
because #507 is a protected immutable pin. -/
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem edgeLayer_partition_48 (hc : CubicOnSupport G) (hfar : ¬HasFarEdges G 4)
    (hm : G.edgeFinset.card=48) {u v : V} (huv : G.Adj u v) :
    (edgeLayer G u v 1).card+(edgeLayer G u v 2).card+
      (edgeLayer G u v 3).card+(edgeLayer G u v 4).card=30 := by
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
  change B.card+C.card+D.card+E.card=30
  omega

theorem adjacent_root_budget48
    (A B C : Finset V)
    (hA : A.card=8) (hBC : B.card+C.card=18)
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
      16*(B.filter fun x=>degIn G A x=3).card≤22 := by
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
  change 5*a2+6*b+16*c≤22
  omega

theorem actual_edge_root_bound_48 {u v : V} (hc : CubicOnSupport G)
    (hfar : ¬HasFarEdges G 4) (hg : GirthSix G) (hm : G.edgeFinset.card=48)
    (huv : G.Adj u v) :
    5*(∑ x∈edgeLayer G u v 2,degIn G (edgeLayer G u v 2) x)+
    6*((edgeLayer G u v 3).filter fun x=>degIn G (edgeLayer G u v 2) x=2).card+
    16*((edgeLayer G u v 3).filter fun x=>degIn G (edgeLayer G u v 2) x=3).card≤22 := by
  have hA := edge_layer_two_card G hc hfar hg huv
  have hBC := edgeLayer_partition_48 G hc hfar hm huv
  rw [edge_layer_one_card G hc hfar hg huv,hA] at hBC
  apply adjacent_root_budget48 G (edgeLayer G u v 2) (edgeLayer G u v 3) (edgeLayer G u v 4) hA (by omega)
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

/-- A 48-edge root has at most four internal second-layer incidences.
The exact third-layer excess above one parent per vertex is at most three;
a second-layer edge lowers that cap to two, and two such edges force
every third-layer vertex to have only one parent. -/
theorem actual_edge_root_collision_caps_48 {u v : V} (hc : CubicOnSupport G)
    (hfar : ¬HasFarEdges G 4) (hg : GirthSix G) (hm : G.edgeFinset.card=48)
    (huv : G.Adj u v) :
    let A := edgeLayer G u v 2
    let B := edgeLayer G u v 3
    let t := ∑ x∈A,degIn G A x
    let S := ∑ x∈B,degIn G A x
    t≤4 ∧ S≤B.card+3 ∧ (2≤t → S≤B.card+2) ∧ (4≤t → S=B.card) := by
  classical
  let A := edgeLayer G u v 2
  let B := edgeLayer G u v 3
  let t := ∑ x∈A,degIn G A x
  let b := (B.filter fun x=>degIn G A x=2).card
  let c := (B.filter fun x=>degIn G A x=3).card
  have hbound := actual_edge_root_bound_48 G hc hfar hg hm huv
  change 5*t+6*b+16*c≤22 at hbound
  have hparent : ∑ x∈B,degIn G A x=B.card+b+2*c := by
    have he : ∀ x∈B,degIn G A x=1+(if degIn G A x=2 then 1 else 0)+
      (if degIn G A x=3 then 2 else 0) := by
      intro x hx
      have hh := edgeInto_partition G hc (by decide : 0<3) hx
      change degIn G A x+degIn G B x+degIn G (edgeLayer G u v 4) x=3 at hh
      obtain ⟨p,hp,hxp⟩ := edge_predecessor G hx
      have hp' : 0<degIn G A x := card_pos.mpr ⟨p,mem_inter.mpr
        ⟨(G.mem_neighborFinset x p).mpr hxp,hp⟩⟩
      split <;> split <;> omega
    rw [sum_congr rfl he,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,
      ←sum_filter,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
    change B.card+b+c*2=B.card+b+2*c
    omega
  change t≤4 ∧ (∑ x∈B,degIn G A x)≤B.card+3 ∧
    (2≤t → (∑ x∈B,degIn G A x)≤B.card+2) ∧
    (4≤t → (∑ x∈B,degIn G A x)=B.card)
  omega

#print axioms edgeLayer_partition_48
#print axioms adjacent_root_budget48
#print axioms actual_edge_root_bound_48
#print axioms actual_edge_root_collision_caps_48

end Erdos934Subcubic
