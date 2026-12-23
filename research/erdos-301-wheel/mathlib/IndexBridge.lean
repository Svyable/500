/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import HarmonicCNF

open Finset
open Erdos301.RUP
open Erdos301.Cert
namespace Erdos301

def den (D : List ℕ) (i : ℕ) : ℕ := D[i]!

def indexMissing (D : List ℕ) (A : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (range n).filter (fun i => den D i ∉ A)

def indexBox (D : List ℕ) (n : ℕ) : Finset ℕ :=
  (range n).image (den D)

theorem den_inj {D : List ℕ} (hn : D.Nodup) {i j : ℕ}
    (hi : i<D.length) (hj : j<D.length) (he : den D i = den D j) : i=j := by
  simp only [den,getElem!_pos D i hi,getElem!_pos D j hj] at he
  exact (List.Nodup.getElem_inj hn).mp he

theorem missing_card {D : List ℕ} (hn : D.Nodup) {n : ℕ} (hN : n≤D.length)
    (A : Finset ℕ) : (indexMissing D A n).card = (indexBox D n \ A).card := by
  classical
  have he : (indexMissing D A n).image (den D) = indexBox D n \ A := by
    ext x
    simp only [indexMissing,indexBox,mem_image,mem_filter,mem_sdiff,mem_range]
    constructor
    · rintro ⟨i,⟨hi,hm⟩,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,hm⟩
    · rintro ⟨⟨i,hi,rfl⟩,hm⟩
      exact ⟨i,⟨hi,hm⟩,rfl⟩
  rw [← he,card_image_of_injOn]
  intro i hi j hj h
  have hi' := mem_range.mp (mem_filter.mp hi).1
  have hj' := mem_range.mp (mem_filter.mp hj).1
  exact den_inj hn (hi'.trans_le hN) (hj'.trans_le hN) h

theorem count_missing {D : List ℕ} {A : Finset ℕ} {m n : ℕ} (hm : m≤n) :
    count (indexMissing D A n) m = (indexMissing D A m).card := by
  unfold count indexMissing
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  exact ⟨fun ⟨⟨_,hA⟩,hi⟩ => ⟨hi,hA⟩,fun ⟨hi,hA⟩ => ⟨⟨hi.trans_le hm,hA⟩,hi⟩⟩

/-- Test identities using exact rational arithmetic; every forbidden edge has
one denominator and a nonempty set of different denominators summing to it. -/
def edgeCheck (D : List ℕ) (n : ℕ) (e : List ℕ) : Bool :=
  match e with
  | [] => false
  | i::is => decide (i<n) && is.all (fun j => decide (j<n)) &&
      decide (i∉is) && decide (is ≠ []) && decide is.Nodup &&
      decide ((1:ℚ)/den D i = (is.map (fun j => (1:ℚ)/den D j)).sum)

theorem list_sum_toFinset {L : List ℕ} (h : L.Nodup) (f : ℕ→ℚ) :
    (L.map f).sum = ∑ z∈L.toFinset, f z := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at h
    simp only [List.map_cons,List.sum_cons,List.toFinset_cons]
    rw [sum_insert (by simpa using h.1),ih h.2]

theorem edge_hit {D : List ℕ} (hn : D.Nodup) {n : ℕ} (hN : n ≤ D.length)
    {A : Finset ℕ} (hA : NoUnitFractionSum A)
    {e : List ℕ} (he : edgeCheck D n e = true) :
    ∃ i ∈ e, i<n ∧ i∈indexMissing D A n := by
  classical
  cases e with
  | nil => simp [edgeCheck] at he
  | cons i is =>
    simp only [edgeCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at he
    obtain ⟨⟨⟨⟨⟨hi,hs⟩,hnot⟩,hne⟩,hnd⟩,heq⟩ := he
    by_contra! h
    have ha : den D i∈A := by
      by_contra hh
      exact h i (by simp) hi (mem_filter.mpr ⟨mem_range.mpr hi,hh⟩)
    have ht : ∀ j∈is, den D j∈A := by
      intro j hj
      by_contra hh
      have hh' := hs j hj
      exact h j (by simp [hj]) hh' (mem_filter.mpr ⟨mem_range.mpr hh',hh⟩)
    let B := is.toFinset.image (den D)
    have hB : B⊆A.erase (den D i) := by
      intro b hb
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      have hj' := List.mem_toFinset.mp hj
      exact mem_erase.mpr ⟨fun he => hnot (den_inj hn
        ((hs j hj').trans_le hN) (hi.trans_le hN) he ▸ hj'), ht _ hj'⟩
    have hBn : B.Nonempty := by
      cases is with
      | nil => contradiction
      | cons x xs => exact ⟨den D x,mem_image.mpr ⟨x,by simp,rfl⟩⟩
    apply hA _ ha B hB hBn
    rw [show (∑ b ∈ B, (1:ℚ)/b) = ∑ j ∈ is.toFinset, (1:ℚ)/den D j from
      sum_image (fun x hx y hy hxy => den_inj hn
        ((hs x (List.mem_toFinset.mp hx)).trans_le hN)
        ((hs y (List.mem_toFinset.mp hy)).trans_le hN) hxy)]
    rw [heq,list_sum_toFinset hnd]

/-- Exact statement of each finite threshold, after the preceding thresholds
have been proved. The unsatisfiability receipt is the only certificate input. -/
theorem omission_from_unsat {D : List ℕ} (hD : D.Nodup)
    {n r : ℕ} (hn : n≤D.length) (hr : 0<r)
    (E : List (List ℕ)) (prev : List (ℕ×ℕ))
    (hedges : E.all (edgeCheck D n) = true)
    (hprev : ∀ z∈prev, z.1≤n ∧ 1≤z.2 ∧ z.2≤r)
    (hlast : ∀ z, prev.getLast?=some z → z.2=r-1)
    (hunsat : ∀ s, DatabaseSat s (db n r E prev) → False)
    (A : Finset ℕ) (hfree : NoUnitFractionSum A)
    (hold : ∀ z∈prev, z.2≤(indexBox D z.1 \ A).card) :
    r ≤ (indexBox D n \ A).card := by
  rw [← missing_card hD hn A]
  by_contra! hc
  let S := indexMissing D A n
  have hp : ∀ z∈prev, 1≤z.2 ∧ z.2≤r ∧ z.2≤count S z.1 := by
    intro z hz
    obtain ⟨h1,h2,h3⟩ := hprev z hz
    refine ⟨h2,h3,?_⟩
    rw [show count S z.1 = (indexMissing D A z.1).card from count_missing h1,
      missing_card hD (h1.trans hn)]
    exact hold z hz
  have hlast' : ∀ z, prev.getLast?=some z → r-1≤count S z.1 := by
    intro z hz
    have hm := List.mem_of_getLast? hz
    rw [← hlast z hz]
    exact (hp z hm).2.2
  refine hunsat _ (cnf_sat hr hc E prev ?_ hp hlast')
  intro e he
  exact edge_hit hD hn hfree ((List.all_eq_true.mp hedges) e he)

#print axioms omission_from_unsat
end Erdos301
