/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquarePacking.BoundaryRigidity

namespace Erdos106.Packing

open Finset

/-- A tangent lower bound for the sum of squares, singling out one coordinate. -/
private theorem one_tangent (d : Fin 10 → ℝ) (i : Fin 10) (a r : ℝ) :
    2*a*d i-a^2+2*r*((∑ j, d j)-d i)-9*r^2 ≤ ∑ j, (d j)^2 := by
  let J := (univ : Finset (Fin 10)).erase i
  have hcard : J.card = 9 := by simp [J]
  have hs : (∑ j ∈ J, d j)+d i = ∑ j, d j := by
    exact sum_erase_add _ _ (mem_univ i)
  have hs2 : (∑ j ∈ J, (d j)^2)+(d i)^2 = ∑ j, (d j)^2 := by
    exact sum_erase_add _ _ (mem_univ i)
  have hnonneg := sum_nonneg (s:=J) (f:=fun j => (d j-r)^2) fun j _ => sq_nonneg _
  have he : (∑ j ∈ J, (d j-r)^2) =
      (∑ j ∈ J, (d j)^2)-2*r*(∑ j ∈ J, d j)+9*r^2 := by
    calc
      _ = ∑ j ∈ J, ((d j)^2-2*r*d j+r^2) := by
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,hcard,nsmul_eq_mul]
        norm_num
  rw [he] at hnonneg
  nlinarith [sq_nonneg (d i-a), congrArg (fun z => 2*r*z) hs]

/-- The analogous two-coordinate supporting plane. -/
private theorem two_tangent (d : Fin 10 → ℝ) (i j : Fin 10) (hij : i ≠ j) (a b r : ℝ) :
    2*a*d i-a^2+2*b*d j-b^2+2*r*((∑ k, d k)-d i-d j)-8*r^2 ≤ ∑ k, (d k)^2 := by
  let I := (univ : Finset (Fin 10)).erase i
  let J := I.erase j
  have hj : j ∈ I := by simp [I, Ne.symm hij]
  have hcardI : I.card = 9 := by simp [I]
  have hcard : J.card = 8 := by
    rw [show J = I.erase j from rfl, card_erase_of_mem hj, hcardI]
  have h1 : (∑ k ∈ I, d k)+d i = ∑ k, d k := sum_erase_add _ _ (mem_univ i)
  have h2 : (∑ k ∈ I, (d k)^2)+(d i)^2 = ∑ k, (d k)^2 := sum_erase_add _ _ (mem_univ i)
  have h3 : (∑ k ∈ J, d k)+d j = ∑ k ∈ I, d k := sum_erase_add _ _ hj
  have h4 : (∑ k ∈ J, (d k)^2)+(d j)^2 = ∑ k ∈ I, (d k)^2 := sum_erase_add _ _ hj
  have hnonneg := sum_nonneg (s:=J) (f:=fun k => (d k-r)^2) fun k _ => sq_nonneg _
  have he : (∑ k ∈ J, (d k-r)^2) =
      (∑ k ∈ J, (d k)^2)-2*r*(∑ k ∈ J, d k)+8*r^2 := by
    calc
      _ = ∑ k ∈ J, ((d k)^2-2*r*d k+r^2) := by
        apply sum_congr rfl
        intro k _
        ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,hcard,nsmul_eq_mul]
        norm_num
  rw [he] at hnonneg
  nlinarith [sq_nonneg (d i-a), sq_nonneg (d j-b), congrArg (fun z => 2*r*z) h1,
    congrArg (fun z => 2*r*z) h3]

/-- Exact rational improvement over the area/minimal-side bound.
The sole external input is a bound on one side, implied by the classical
Stromquist equal-ten packing theorem. This file does not formalize that theorem. -/
theorem ten_total_lt (P : Packing 10)
    (hmin : ∃ i, (P.sq i).d ≤ 26975215/100000000) :
    P.total < 3158541505/1000000000 := by
  classical
  let d : Fin 10 → ℝ := fun i => (P.sq i).d
  let T : ℝ := 3158541505/1000000000
  let a : ℝ := 26975215/100000000
  obtain ⟨i,hi⟩ := hmin
  change d i ≤ a at hi
  have harea : ∑ j, d j^2 ≤ 1 := P.sum_sq_le_one
  by_contra! hT
  change T ≤ ∑ j, d j at hT
  have hlower : ∀ j, 26/100 < d j := by
    intro j
    by_contra! hj
    have ht := one_tangent d j (26/100) ((T-26/100)/9)
    dsimp [T] at ht hT
    norm_num at ht hj hT
    linarith
  have hupper : ∀ j, d j < 323/1000 := by
    intro j
    by_contra! hj
    have hij : i ≠ j := by
      intro he
      subst j
      dsimp [a] at hi
      linarith
    have ht := two_tangent d i j hij a (323/1000) ((T-a-323/1000)/8)
    dsimp [T,a] at ht hT hi
    norm_num at ht hi hj hT
    linarith
  have hgap : ∀ J : Finset (Fin 10),
      (∑ j ∈ J, d j) ≤ 1-3/100 ∨ 1+3/100 ≤ ∑ j ∈ J, d j := by
    intro J
    by_cases hc : J.card ≤ 3
    · left
      have hsum := sum_le_sum (s := J) (f := d) (g := fun _ => (323:ℝ)/1000)
        (fun j _ => (hupper j).le)
      rw [sum_const,nsmul_eq_mul] at hsum
      have hcard : (J.card:ℝ) ≤ 3 := by exact_mod_cast hc
      linarith
    · right
      have hsum := sum_le_sum (s := J) (f := fun _ => (26:ℝ)/100) (g := d)
        (fun j _ => (hlower j).le)
      rw [sum_const,nsmul_eq_mul] at hsum
      have hcard : (4:ℝ) ≤ J.card := by exact_mod_cast (show 4 ≤ J.card by omega)
      linarith
  have hdef := P.boundary_deficit (h:=1/500000) (δ:=1/100) (γ:=3/100) (dmin:=1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun j => by linarith [hlower j]) (by norm_num) hgap
  have hlow := one_tangent d i a ((T-a)/9)
  change (∑ j, d j^2) ≤ _ at hdef
  dsimp [T,a] at hlow hT hi
  norm_num at hdef hlow hT hi
  linarith

end Erdos106.Packing
