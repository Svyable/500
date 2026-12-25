/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import OverloadGeneralCRT

open Filter Topology
open Finset
open scoped BigOperators Classical
open CongruenceCovering Erdos278.CapacityNaturalDensity
namespace Erdos278.Overload

variable {n : ℕ}

/-- The two-bin miss-product inequality, valid for any number of labels.
If one anchor's miss factor is no larger than the product of all other
miss factors, isolating that anchor minimizes the sum of the two products. -/
theorem dominant_partition (q : Fin n → ℚ)
    (hq : ∀ i, 0 < q i ∧ q i ≤ 1) (a : Fin n)
    (hdom : q a ≤ ∏ i ∈ univ.erase a, q i)
    (s t : Finset (Fin n)) (hd : Disjoint s t) (hu : s ∪ t = univ)
    (ha : a ∈ s) :
    q a + (∏ i ∈ univ.erase a, q i) ≤
      (∏ i ∈ s, q i) + (∏ i ∈ t, q i) := by
  have hsub : ({a} : Finset (Fin n)) ⊆ s := by simpa using ha
  have hx0 := Finset.prod_le_prod_of_subset_of_le_one₀ hsub
    (f := q) (fun i _ => (hq i).1.le) (fun i _ _ => (hq i).2)
  have hx : (∏ i ∈ s, q i) ≤ q a := by simpa using hx0
  have htail : t ⊆ univ.erase a := by
    intro i hi
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    intro eq
    subst i
    exact Finset.disjoint_left.mp hd ha hi
  have hy := Finset.prod_le_prod_of_subset_of_le_one₀ htail
    (f := q) (fun i _ => (hq i).1.le) (fun i _ _ => (hq i).2)
  have hxy : (∏ i ∈ s, q i) * (∏ i ∈ t, q i) =
      q a * (∏ i ∈ univ.erase a, q i) := by
    rw [← Finset.prod_union hd,hu]
    rw [← Finset.prod_erase_mul univ q (mem_univ a)]
    exact mul_comm _ _
  have hgap := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (hdom.trans hy))
  apply le_of_mul_le_mul_left _ (hq a).1
  nlinarith only [hxy,hgap]

def anchorValue (w : Fin n → ℚ) (a : Fin n) : ℚ :=
  (w a + 1 - ∏ i ∈ univ.erase a, (1-w i))/2

def isolateAnchor (a : Fin n) (i : Fin n) : Fin 2 :=
  if i = a then 0 else 1

theorem isolateAnchor_attains (w : Fin n → ℚ) (a : Fin n) :
    fiberDensity w (isolateAnchor a) = anchorValue w a := by
  have h0 : fiber (isolateAnchor a) 0 = {a} := by
    ext i
    by_cases hi : i = a <;> simp [fiber,isolateAnchor,hi]
  have h1 : fiber (isolateAnchor a) 1 = univ.erase a := by
    ext i
    by_cases hi : i = a <;> simp [fiber,isolateAnchor,hi]
  unfold fiberDensity anchorValue
  rw [Fin.sum_univ_two,h0,h1]
  simp
  ring

theorem dominant_anchor_optimal (w : Fin n → ℚ)
    (hw : ∀ i, 0 ≤ w i ∧ w i < 1) (a : Fin n)
    (hdom : 1 - w a ≤ ∏ i ∈ univ.erase a, (1-w i))
    (f : Fin n → Fin 2) : fiberDensity w f ≤ anchorValue w a := by
  have casesTwo (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  have hu : fiber f 0 ∪ fiber f 1 = univ := by
    ext i
    rcases casesTwo (f i) with h|h <;> simp [fiber,h]
  have hd : Disjoint (fiber f 0) (fiber f 1) := fiber_disjoint f (by decide)
  have hq (i : Fin n) : 0 < 1-w i ∧ 1-w i ≤ 1 := by constructor <;> linarith [(hw i).1,(hw i).2]
  have hb : (1-w a) + (∏ i ∈ univ.erase a, (1-w i)) ≤
      (∏ i ∈ fiber f 0, (1-w i)) + ∏ i ∈ fiber f 1, (1-w i) := by
    rcases casesTwo (f a) with h|h
    · exact dominant_partition (fun i => 1-w i) hq a hdom _ _ hd hu (by simp [fiber,h])
    · have hh := dominant_partition (fun i => 1-w i) hq a hdom
        (fiber f 1) (fiber f 0) hd.symm (by rw [union_comm,hu]) (by simp [fiber,h])
      linarith
  unfold fiberDensity anchorValue
  rw [Fin.sum_univ_two]
  norm_num
  linarith

/-- An exact maximum natural density for an arbitrary number of distinct
moduli twice their coprime odd cofactors, with the dominant-anchor test.
The result is not restricted to the former fixed-excess range. -/
theorem exact_dominant_anchor_density (m : Fin n → ℕ)
    (hm : ∀ i, 1 < m i)
    (hroot : ∀ i, (2 : ℕ).Coprime (m i))
    (hpair : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (a : Fin n)
    (hdom : 1 - weights m a ≤ ∏ i ∈ univ.erase a, (1 - weights m i)) :
    IsGreatest {δ : ℝ | ∃ b : Fin n → ℤ,
      HasNatDensity {x : ℕ | Covered (fun i => 2*m i) b x} δ}
      (anchorValue (weights m) a : ℝ) := by
  classical
  have hp : 0 < (2:ℕ) := by decide
  have hm' (i : Fin n) : 0 < m i := by have := hm i; omega
  have hw (i : Fin n) : 0 ≤ weights m i ∧ weights m i < 1 := by
    refine ⟨(weight_range m hm' i).1,?_⟩
    unfold weights
    have hi : (1:ℚ) < m i := by exact_mod_cast hm i
    exact (div_lt_one (by linarith : (0:ℚ) < m i)).mpr hi
  let C := commonCRT hp m hm' hroot hpair
  constructor
  · let r (i : Fin n) := C.symm (isolateAnchor a i, fun j => ⟨0,hm' j⟩)
    refine ⟨fun i => ((r i).val : ℤ),?_⟩
    have hfr : (fun i => (C (r i)).1) = isolateAnchor a := by funext i; simp [r]
    have hr : integerDensity 2 m r = anchorValue (weights m) a := by
      rw [integerDensity_eq hp m hm' hroot hpair]
      change fiberDensity (weights m) (fun i => (C (r i)).1) = _
      rw [hfr,isolateAnchor_attains]
    have hd := integerDensity_actual hp m hm' r
    rwa [hr] at hd
  · rintro δ ⟨b,hb⟩
    obtain ⟨r,hr⟩ := normalize_to_period (commonPeriod 2 m)
      (commonPeriod_positive hp m hm') (fun i => 2*m i) (commonPeriod_multiple m) b
    rw [hr] at hb
    have hreal : δ = (integerDensity 2 m r : ℝ) :=
      tendsto_nhds_unique hb (integerDensity_actual hp m hm' r)
    have hrat : integerDensity 2 m r ≤ anchorValue (weights m) a := by
      rw [integerDensity_eq hp m hm' hroot hpair]
      exact dominant_anchor_optimal (weights m) hw a hdom _
    rw [hreal]
    exact_mod_cast hrat

/-- Concrete arithmetic controls: dominance holds for the sparse five-modulus
family, which lies beyond excess <= number of fibers. It fails for a denser
family, where placing the anchor with the lightest item beats isolation. -/
theorem dominant_anchor_controls :
    (2/3 : ℚ) ≤ (16/17 : ℚ)*(18/19)*(22/23)*(28/29) ∧
    (4/5 : ℚ)*(6/7)*(10/11) + (2/3 : ℚ)*(12/13) <
      (2/3 : ℚ) + (4/5 : ℚ)*(6/7)*(10/11)*(12/13) := by
  norm_num

#print axioms dominant_partition
#print axioms isolateAnchor_attains
#print axioms dominant_anchor_optimal
#print axioms exact_dominant_anchor_density
#print axioms dominant_anchor_controls

end Erdos278.Overload
