/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The odd demand 9 must be paid by an even aggregate charge:
rounding to 10 is necessary, not a heuristic improvement.
-/
import CycleNineBlankLedger
import CycleNineOuterCharge
namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Any oriented-edge statistic can be reversed on a finite
induced undirected graph. -/
theorem edge_stat_reversal9 (B : Finset V) (f : V→V→ℕ) :
    (∑ x∈B,∑ y∈G.neighborFinset x∩B,f x y)=
      ∑ x∈B,∑ y∈G.neighborFinset x∩B,f y x := by
  classical
  have he : ∀ x : V,G.neighborFinset x∩B=B.filter fun y=>G.Adj x y := by
    intro x
    ext y
    simp only [mem_inter,G.mem_neighborFinset,mem_filter,and_comm]
  simp_rw [he,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  by_cases h : G.Adj x y
  · simp [h,h.symm]
  · have h' : ¬G.Adj y x := fun h'=>h h'.symm
    simp [h,h']

namespace Cycle9Frame
variable (T : Cycle9Frame G)

theorem outside9_degree_le (hc : CubicOnSupport G) {y : V}
    (hy : y∈T.O9s) : degIn G T.O9s y≤3 := by
  have hh := card_le_card (inter_subset_left : G.neighborFinset y∩T.O9s⊆_)
  rw [active_degree G hc (mem_sdiff.mp hy).1] at hh
  exact hh

theorem outside9_deg_cap (hc : CubicOnSupport G) {y x : V}
    (he : G.Adj y x) (hx : x∉T.O9s) : degIn G T.O9s y≤2 := by
  have hsub : G.neighborFinset y∩T.O9s⊆(G.neighborFinset y).erase x := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_inter.mp hz
    refine mem_erase.mpr ⟨?_,h1⟩
    intro h
    exact hx (h ▸ h2)
  have hcard := card_le_card hsub
  rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr he),hc _ _ he.symm] at hcard
  exact hcard

theorem outer9_raw_degree_cap (hc : CubicOnSupport G) (y : V)
    (hy : 0<(T.directLabels9 y).card) : degIn G T.O9s y≤2 := by
  obtain ⟨i,hi⟩ := card_pos.mp hy
  have he := T.mem_directLabels9.mp hi
  exact T.outside9_deg_cap hc he.symm (fun hx=>(mem_sdiff.mp hx).2 (T.X_mem_CX9 i))

theorem outer9_path_degree_cap (hc : CubicOnSupport G) (y : V)
    (hy : 0<(T.spokePathLabels9 y).card) : degIn G T.O9s y≤2 := by
  obtain ⟨i,hi⟩ := card_pos.mp hy
  obtain ⟨r,hr,he⟩ := T.mem_spokePathLabels9.mp hi
  exact T.outside9_deg_cap hc he.symm (fun hx=>(mem_sdiff.mp hx).2 (T.X_mem_CX9 r))

theorem outer9_even_charge (hf : ¬HasFarEdges G 4) {u v : V}
    (hu : u∈T.O9s) (hv : v∈T.O9s) (he : G.Adj u v) :
    10≤4*((T.directLabels9 u).card+(T.directLabels9 v).card)+
      2*((∑ y∈T.thirdNeighbors9 u v,(T.directLabels9 y).card)+
         (∑ y∈T.thirdNeighbors9 v u,(T.directLabels9 y).card))+
      2*((T.spokePathLabels9 u).card+(T.spokePathLabels9 v).card) := by
  have h := T.outer9_edge_charge hf hu hv he
  omega

/-- The entire even charge collapses exactly to one local
vertex price. Opposite endpoints are removed from the third
neighbor sums, so no endpoint label is paid twice. -/
def vertexPrice9 (z : V) : ℕ :=
  (T.directLabels9 z).card+
  (∑ y∈G.neighborFinset z∩T.O9s,(T.directLabels9 y).card)+
  (T.spokePathLabels9 z).card

theorem outer9_edge_price (hf : ¬HasFarEdges G 4) {u v : V}
    (hu : u∈T.O9s) (hv : v∈T.O9s) (he : G.Adj u v) :
    5≤T.vertexPrice9 u+T.vertexPrice9 v := by
  have h := T.outer9_even_charge hf hu hv he
  have h1 : v∈G.neighborFinset u∩T.O9s :=
    mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he,hv⟩
  have h2 : u∈G.neighborFinset v∩T.O9s :=
    mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr he.symm,hu⟩
  have hsum1 := sum_erase_add (G.neighborFinset u∩T.O9s) (fun y=>(T.directLabels9 y).card) h1
  have hsum2 := sum_erase_add (G.neighborFinset v∩T.O9s) (fun y=>(T.directLabels9 y).card) h2
  change (∑ y∈T.thirdNeighbors9 u v,(T.directLabels9 y).card)+(T.directLabels9 v).card=
    ∑ y∈G.neighborFinset u∩T.O9s,(T.directLabels9 y).card at hsum1
  change (∑ y∈T.thirdNeighbors9 v u,(T.directLabels9 y).card)+(T.directLabels9 u).card=
    ∑ y∈G.neighborFinset v∩T.O9s,(T.directLabels9 y).card at hsum2
  unfold vertexPrice9
  omega

/-- Sum the exact vertex price over actual outer edges in two
orientations. No pair enumeration of geometrically impossible
adjacencies and no untrusted solver is used. -/
theorem outer9_global_even_charge (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4) :
    10*(∑ z∈T.O9s,degIn G T.O9s z)≤
      32*(∑ z∈T.O9s,(T.directLabels9 z).card)+
      8*(∑ z∈T.O9s,(T.spokePathLabels9 z).card) := by
  classical
  let B := T.O9s
  let d := fun z : V=>degIn G B z
  let l := fun z : V=>(T.directLabels9 z).card
  let p := fun z : V=>(T.spokePathLabels9 z).card
  let M := fun z : V=>∑ y∈G.neighborFinset z∩B,l y
  let b := T.vertexPrice9
  have hloc : ∀ u∈B,5*d u≤∑ v∈G.neighborFinset u∩B,(b u+b v) := by
    intro u hu
    have h := sum_le_sum (fun v hv=>T.outer9_edge_price hf hu
      (mem_inter.mp hv).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp hv).1))
    simpa [d,B,degIn,b,Nat.mul_comm] using h
  have hs := sum_le_sum hloc
  have he : ∀ u : V,(∑ v∈G.neighborFinset u∩B,(b u+b v))=
      d u*b u+∑ v∈G.neighborFinset u∩B,b v := by
    intro u
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    rfl
  simp_rw [he] at hs
  rw [←mul_sum,sum_add_distrib,weighted_incidence9 (G:=G) B B b] at hs
  change 5*(∑ u∈B,d u)≤(∑ u∈B,d u*b u)+(∑ u∈B,d u*b u) at hs
  have hdecomp : ∀ u : V,d u*b u=d u*l u+d u*M u+d u*p u := by
    intro u
    change d u*(l u+M u+p u)=_
    rw [mul_add,mul_add]
  simp_rw [hdecomp] at hs
  simp only [sum_add_distrib] at hs
  have hl : ∀ y∈B,d y*l y≤2*l y := by
    intro y hy
    by_cases h : l y=0
    · simp [h]
    · exact Nat.mul_le_mul_right _ (T.outer9_raw_degree_cap hc y (by change 0<l y; omega))
  have hp : ∀ y∈B,d y*p y≤2*p y := by
    intro y hy
    by_cases h : p y=0
    · simp [h]
    · exact Nat.mul_le_mul_right _ (T.outer9_path_degree_cap hc y (by change 0<p y; omega))
  have hM : ∀ y∈B,d y*M y≤3*M y := fun y hy=>
    Nat.mul_le_mul_right _ (T.outside9_degree_le hc hy)
  have hls := sum_le_sum hl
  have hps := sum_le_sum hp
  have hMs := sum_le_sum hM
  rw [←mul_sum] at hls hps hMs
  have hMsum : (∑ y∈B,M y)=∑ y∈B,d y*l y :=
    weighted_incidence9 (G:=G) B B l
  rw [hMsum] at hMs
  change 10*(∑ z∈B,d z)≤32*(∑ z∈B,l z)+8*(∑ z∈B,p z)
  omega

/-- The odd demand and even RHS are both necessary for the
rounding gain: either dropping parity or replacing 9 by 8
allows a value strictly below 10. -/
theorem even_charge_controls :
    (∀ n : Fin 10,9≤2*n.val→10≤2*n.val) ∧
      (9:ℕ)<10 ∧ 8≤2*(4:ℕ) ∧ 2*(4:ℕ)<10 := by decide +kernel

#print axioms edge_stat_reversal9
#print axioms Cycle9Frame.outer9_edge_price
#print axioms Cycle9Frame.outer9_even_charge
#print axioms Cycle9Frame.outer9_global_even_charge
#print axioms Cycle9Frame.outer9_raw_degree_cap
#print axioms Cycle9Frame.outer9_path_degree_cap
#print axioms even_charge_controls
end Cycle9Frame
end Erdos934Subcubic
