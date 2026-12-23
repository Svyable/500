/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CapacityCRT
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

open scoped BigOperators Classical
open Erdos278.KraftPacking Erdos278.ProductOptimizer Erdos278.CapacityCRT
namespace Erdos278.CapacityFormula

section Product
variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
variable {X : κ → Type*} [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)]

/-- One event as an actual finite set of product points. -/
noncomputable def eventCell (cells : ∀ k, ι → Finset (X k)) (i : ι) :
    Finset (∀ k, X k) := by
  classical
  exact Finset.univ.filter (fun x => ∀ k, x k ∈ cells k i)

/-- Intersection of a family of events on one coordinate. -/
noncomputable def localInter (cells : ∀ k, ι → Finset (X k))
    (t : Finset ι) (k : κ) : Finset (X k) := by
  classical
  exact Finset.univ.filter (fun x => ∀ i ∈ t, x ∈ cells k i)

/-- Intersection on all coordinates, including the empty intersection. -/
noncomputable def jointInter (cells : ∀ k, ι → Finset (X k))
    (t : Finset ι) : Finset (∀ k, X k) := by
  classical
  exact Finset.univ.filter (fun x => ∀ i ∈ t, ∀ k, x k ∈ cells k i)

omit [DecidableEq ι] in
theorem productScore_union (events : Finset ι) (cells : ∀ k, ι → Finset (X k)) :
    productScore events cells = (events.biUnion (eventCell cells)).card := by
  classical
  unfold productScore
  rw [← Finset.card_filter]
  congr 1
  ext x
  simp [eventCell,Finset.mem_biUnion]

omit [DecidableEq ι] in
theorem jointInter_product (cells : ∀ k, ι → Finset (X k)) (t : Finset ι) :
    (jointInter cells t).card = ∏ k, (localInter cells t k).card := by
  classical
  let eqv : ↥(jointInter cells t) ≃ ∀ k, ↥(localInter cells t k) :=
    { toFun := fun x k => ⟨x.val k, by
        have hx := (Finset.mem_filter.mp x.property).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i hi => hx i hi k⟩⟩
      invFun := fun y => ⟨fun k => (y k).val, by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        intro i hi k
        exact (Finset.mem_filter.mp (y k).property).2 i hi⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun y => by funext k; exact Subtype.ext rfl }
  calc
    _ = Fintype.card ↥(jointInter cells t) := by simp
    _ = Fintype.card (∀ k, ↥(localInter cells t k)) := Fintype.card_congr eqv
    _ = _ := by simp [Fintype.card_pi]

omit [DecidableEq ι] in
theorem productScore_ie (events : Finset ι) (cells : ∀ k, ι → Finset (X k)) :
    (productScore events cells : ℤ) =
      ∑ t : events.powerset.filter (·.Nonempty),
        (-1 : ℤ) ^ (t.val.card+1) * ((jointInter cells t.val).card : ℤ) := by
  classical
  rw [productScore_union,Finset.inclusion_exclusion_card_biUnion]
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  have he : t.val.inf' (Finset.mem_filter.mp t.property).2 (eventCell cells) =
      jointInter cells t.val := by
    ext x
    simp [jointInter,eventCell,Finset.mem_inf']
  rw [he]

end Product

section Arithmetic
variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [DecidableEq ι]
variable (p E : κ → ℕ) (active : κ → Finset ι)
  (e : κ → ℕ → ℕ) (rank : κ → ι → ℕ)

/-- The induced event set has at most one active event at every coordinate. -/
def Compatible (t : Finset ι) : Prop :=
  ∀ k, (t.filter (fun i => i ∈ active k)).card ≤ 1

/-- Product of the coordinate moduli imposed by t at coordinate k. -/
def localModulus (t : Finset ι) (k : κ) : ℕ :=
  ∏ i ∈ t.filter (fun i => i ∈ active k), p k ^ e k (rank k i)

/-- The exact integer inclusion-exclusion formula. This is a weighted
independence polynomial on the graph that joins events sharing a coordinate. -/
noncomputable def capacityFormula (events : Finset ι) : ℤ := by
  classical
  exact ∑ t : events.powerset.filter (·.Nonempty),
    if Compatible active t.val then (-1 : ℤ) ^ (t.val.card+1) *
      ((period p E / ∏ i ∈ t.val, modulus p active e rank i : ℕ) : ℤ) else 0

omit [Fintype κ] [DecidableEq κ] in
/-- Construct mutually disjoint active local cells, retaining the witness
from the packing theorem rather than just its optimizing consequence. -/
theorem exists_separated (n : κ → ℕ) (hp : ∀ k, 0 < p k)
    (he : ∀ k j, e k j ≤ E k) (hm : ∀ k, Monotone (e k))
    (hrank : ∀ k i, i ∈ active k → rank k i < n k)
    (hinj : ∀ k, (active k : Set ι).InjOn (rank k))
    (hcap : ∀ k, (∑ j ∈ Finset.range (n k), p k ^ E k / p k ^ e k j) ≤ p k ^ E k) :
    ∃ r : ∀ k, ι → Fin (p k ^ E k), ∀ k,
      (active k : Set ι).PairwiseDisjoint (primeCells p E active e rank r k) := by
  classical
  choose r hr using fun k => (prime_power_kraft (p k) (E k)
    (hp k) (e k) (he k) (hm k) (n k)).mpr (hcap k)
  refine ⟨fun k i => r k (rank k i),?_⟩
  intro k i hi j hj hij
  have hi' : i ∈ active k := hi
  have hj' : j ∈ active k := hj
  have hri : rank k i ∈ Finset.range (n k) := Finset.mem_range.mpr (hrank k i hi')
  have hrj : rank k j ∈ Finset.range (n k) := Finset.mem_range.mpr (hrank k j hj')
  have hn : rank k i ≠ rank k j := fun h => hij (hinj k hi hj h)
  simpa [Function.onFun,primeCells,hi',hj'] using hr k hri hrj hn

omit [Fintype κ] [DecidableEq κ] in
/-- The local intersection has either full size or the size of a single
active congruence cell when at most one constraint is active. -/
theorem localInter_card_compatible (r : ∀ k, ι → Fin (p k ^ E k))
    (t : Finset ι) (k : κ) (hp : 0 < p k) (he : ∀ j, e k j ≤ E k)
    (hc : (t.filter (fun i => i ∈ active k)).card ≤ 1) :
    (localInter (primeCells p E active e rank r) t k).card =
      p k ^ E k / localModulus p active e rank t k := by
  classical
  let s := t.filter (fun i => i ∈ active k)
  change s.card ≤ 1 at hc
  by_cases hs : s = ∅
  · have hn (i : ι) (hi : i ∈ t) : i ∉ active k := by
      intro ha
      have : i ∈ s := Finset.mem_filter.mpr ⟨hi,ha⟩
      rw [hs] at this
      exact Finset.notMem_empty i this
    have hI : localInter (primeCells p E active e rank r) t k = Finset.univ := by
      ext x
      simp only [localInter,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
      intro i hi
      simp [primeCells,hn i hi]
    have hD : localModulus p active e rank t k = 1 := by
      unfold localModulus
      change (∏ i ∈ s, p k ^ e k (rank k i)) = 1
      rw [hs,Finset.prod_empty]
    simp [hI,hD]
  · have hs1 : s.card = 1 := by
      have hh := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
      omega
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hs1
    have hit : i ∈ t := (Finset.mem_filter.mp (show i ∈ s by rw [hi]; simp)).1
    have hia : i ∈ active k := (Finset.mem_filter.mp (show i ∈ s by rw [hi]; simp)).2
    have hI : localInter (primeCells p E active e rank r) t k =
        cell (p k ^ E k) (p k ^ e k (rank k i)) (r k i) := by
      ext x
      simp only [localInter,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · intro h
        simpa [primeCells,hia] using h i hit
      · intro h j hj
        by_cases hj' : j ∈ active k
        · have hji : j = i := by
            have hjs : j ∈ s := Finset.mem_filter.mpr ⟨hj,hj'⟩
            rw [hi] at hjs
            exact Finset.mem_singleton.mp hjs
          subst j
          simpa [primeCells,hia] using h
        · simp [primeCells,hj']
    have hD : localModulus p active e rank t k =
        p k ^ e k (rank k i) := by
      unfold localModulus
      change (∏ i ∈ s, p k ^ e k (rank k i)) = _
      rw [hi,Finset.prod_singleton]
    rw [hI,hD,card_cell _ _ (pow_pos hp _) (pow_dvd_pow _ (he _))]

omit [Fintype κ] [DecidableEq κ] in
/-- Above one active event the separated intersection is empty. -/
theorem localInter_empty_of_two (r : ∀ k, ι → Fin (p k ^ E k))
    (t : Finset ι) (k : κ)
    (sep : (active k : Set ι).PairwiseDisjoint (primeCells p E active e rank r k))
    (hc : 1 < (t.filter (fun i => i ∈ active k)).card) :
    localInter (primeCells p E active e rank r) t k = ∅ := by
  classical
  let s := t.filter (fun i => i ∈ active k)
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hc
  have hi' := Finset.mem_filter.mp hi
  have hj' := Finset.mem_filter.mp hj
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h := (Finset.mem_filter.mp hx).2
  exact Finset.disjoint_left.mp (sep hi'.2 hj'.2 hij) (h i hi'.1) (h j hj'.1)

omit [DecidableEq κ] in
/-- Swapping the finite products groups factors by event rather than by
coordinate; this is the exact prime-power denominator. -/
theorem localModulus_prod (t : Finset ι) :
    (∏ k, localModulus p active e rank t k) = ∏ i ∈ t, modulus p active e rank i := by
  classical
  simp only [localModulus,modulus,Finset.prod_filter]
  exact Finset.prod_comm

omit [Fintype κ] [DecidableEq κ] in
theorem compatible_divisibility (t : Finset ι) (k : κ)
    (hc : Compatible active t) (he : ∀ j, e k j ≤ E k) :
    localModulus p active e rank t k ∣ p k ^ E k := by
  classical
  let s := t.filter (fun i => i ∈ active k)
  have hs : s.card ≤ 1 := hc k
  unfold localModulus
  change (∏ i ∈ s, p k ^ e k (rank k i)) ∣ _
  by_cases h0 : s = ∅
  · simp [h0]
  · have h1 : s.card = 1 := by
      have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      omega
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h1
    rw [hi,Finset.prod_singleton]
    exact pow_dvd_pow _ (he _)

theorem jointInter_capacity_card (r : ∀ k, ι → Fin (p k ^ E k))
    (t : Finset ι) (hp : ∀ k, 0 < p k) (he : ∀ k j, e k j ≤ E k)
    (sep : ∀ k, (active k : Set ι).PairwiseDisjoint (primeCells p E active e rank r k)) :
    (jointInter (primeCells p E active e rank r) t).card =
      if Compatible active t then period p E / ∏ i ∈ t, modulus p active e rank i else 0 := by
  classical
  rw [jointInter_product]
  by_cases hc : Compatible active t
  · rw [ite_eq_left hc]
    have hprod : (∏ k, (localInter (primeCells p E active e rank r) t k).card) =
        ∏ k, p k ^ E k / localModulus p active e rank t k := by
      apply Finset.prod_congr rfl
      intro k _
      exact localInter_card_compatible p E active e rank r t k (hp k) (he k) (hc k)
    rw [hprod,← localModulus_prod]
    have hpos : 0 < ∏ k, localModulus p active e rank t k := by
      apply Finset.prod_pos
      intro k _
      unfold localModulus
      exact Finset.prod_pos (fun i _ => pow_pos (hp k) _)
    have hmul : (∏ k, p k ^ E k / localModulus p active e rank t k) *
        (∏ k, localModulus p active e rank t k) = period p E := by
      unfold period
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro k _
      exact Nat.div_mul_cancel (compatible_divisibility p E active e rank t k hc (he k))
    exact Nat.eq_div_of_mul_eq_left (ne_of_gt hpos) hmul
  · rw [ite_eq_right hc]
    have hk : ∃ k, 1 < (t.filter (fun i => i ∈ active k)).card := by
      simpa [Compatible,not_le] using hc
    obtain ⟨k,hk⟩ := hk
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    rw [localInter_empty_of_two p E active e rank r t k (sep k) hk,Finset.card_empty]

theorem separated_formula (r : ∀ k, ι → Fin (p k ^ E k))
    (events : Finset ι) (hp : ∀ k, 0 < p k) (he : ∀ k j, e k j ≤ E k)
    (sep : ∀ k, (active k : Set ι).PairwiseDisjoint (primeCells p E active e rank r k)) :
    (productScore events (primeCells p E active e rank r) : ℤ) =
      capacityFormula p E active e rank events := by
  classical
  rw [productScore_ie]
  unfold capacityFormula
  apply Finset.sum_congr rfl
  intro t _
  rw [jointInter_capacity_card p E active e rank r t.val hp he sep]
  split_ifs <;> simp

/-- Exact maximum with an attaining actual integer residue assignment.
This is the capacity-class closed formula, not a theorem for arbitrary moduli. -/
theorem integer_capacity_formula (events : Finset ι) (n : κ → ℕ)
    (hp : ∀ k, 0 < p k) (hc : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (he : ∀ k j, e k j ≤ E k) (hm : ∀ k, Monotone (e k))
    (hrank : ∀ k i, i ∈ active k → rank k i < n k)
    (hinj : ∀ k, (active k : Set ι).InjOn (rank k))
    (hcap : ∀ k, (∑ j ∈ Finset.range (n k), p k ^ E k / p k ^ e k j) ≤ p k ^ E k) :
    (∀ old : ι → Fin (period p E),
      (periodScore p E active e rank events old : ℤ) ≤ capacityFormula p E active e rank events) ∧
    ∃ r : ι → Fin (period p E),
      (periodScore p E active e rank events r : ℤ) = capacityFormula p E active e rank events := by
  classical
  obtain ⟨r,sep⟩ := exists_separated p E active e rank n hp he hm hrank hinj hcap
  have hformula := separated_formula p E active e rank r events hp he sep
  have hmax (old : ∀ k, ι → Fin (p k ^ E k)) :
      productScore events (primeCells p E active e rank old) ≤
        productScore events (primeCells p E active e rank r) := by
    apply product_optimum_of_separated events active
    · intro k i hi
      simp [primeCells,hi]
    · exact sep
    · intro k i
      by_cases hi : i ∈ active k
      · simp only [primeCells,ite_eq_left hi]
        rw [card_cell _ _ (pow_pos (hp k) _) (pow_dvd_pow _ (he k _)),
            card_cell _ _ (pow_pos (hp k) _) (pow_dvd_pow _ (he k _))]
      · simp [primeCells,hi]
  constructor
  · intro old
    rw [periodScore_crt p E active e rank events old hp hc he,← hformula]
    exact_mod_cast hmax _
  · let C := crtEquiv (fun k => p k^E k) (fun k => pow_pos (hp k) _)
      (fun i j h => (hc i j h).pow _ _)
    let opt := fun i => C.symm (fun k => r k i)
    refine ⟨opt,?_⟩
    rw [periodScore_crt p E active e rank events opt hp hc he]
    have hopt : (fun k i => crtMap (fun k => p k ^ E k)
        (fun k => pow_pos (hp k) _) (opt i) k) = r := by
      funext k i
      exact congrFun (C.apply_symm_apply (fun k => r k i)) k
    rw [hopt]
    exact hformula

omit [DecidableEq κ] in
/-- When active exponents are positive and bases are pairwise coprime
and greater than one, no shared active coordinate is precisely pairwise
coprimality of the actual integer moduli. Primality itself is unnecessary. -/
theorem compatible_iff_pairwise_coprime (t : Finset ι)
    (hp : ∀ k, 1 < p k) (hc : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (hpos : ∀ k i, i ∈ active k → 0 < e k (rank k i)) :
    Compatible active t ↔ (t : Set ι).Pairwise (fun i j =>
      (modulus p active e rank i).Coprime (modulus p active e rank j)) := by
  classical
  constructor
  · intro h i hi j hj hij
    unfold modulus
    apply Nat.coprime_prod_left_iff.mpr
    intro k hk
    apply Nat.coprime_prod_right_iff.mpr
    intro l hl
    have hk' := (Finset.mem_filter.mp hk).2
    have hl' := (Finset.mem_filter.mp hl).2
    have hkl : k ≠ l := by
      intro hkl
      subst l
      have htwo : 1 < (t.filter (fun a => a ∈ active k)).card :=
        Finset.one_lt_card.mpr ⟨i, Finset.mem_filter.mpr ⟨hi,hk'⟩,
          j, Finset.mem_filter.mpr ⟨hj,hl'⟩,hij⟩
      exact (not_lt_of_ge (h k)) htwo
    exact (hc k l hkl).pow _ _
  · intro h k
    by_contra! hbad
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hbad
    have hi' := Finset.mem_filter.mp hi
    have hj' := Finset.mem_filter.mp hj
    have hdiv (i : ι) (hi : i ∈ active k) : p k ∣ modulus p active e rank i := by
      unfold modulus
      exact (dvd_pow_self _ (ne_of_gt (hpos k i hi))).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
    have hd := Nat.dvd_gcd (hdiv i hi'.2) (hdiv j hj'.2)
    rw [(h hi'.1 hj'.1 hij).gcd_eq_one] at hd
    exact (not_le_of_gt (hp k)) (Nat.le_of_dvd (by decide) hd)

/-- Actual coprime-subfamily independence polynomial, in covered points
rather than normalized density. -/
noncomputable def coprimeFormula (events : Finset ι) : ℤ := by
  classical
  exact ∑ t : events.powerset.filter (·.Nonempty),
    if (t.val : Set ι).Pairwise (fun i j =>
      (modulus p active e rank i).Coprime (modulus p active e rank j))
    then (-1 : ℤ) ^ (t.val.card+1) *
      ((period p E / ∏ i ∈ t.val, modulus p active e rank i : ℕ) : ℤ) else 0

omit [DecidableEq κ] in
theorem capacityFormula_eq_coprime (events : Finset ι)
    (hp : ∀ k, 1 < p k) (hc : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (hpos : ∀ k i, i ∈ active k → 0 < e k (rank k i)) :
    capacityFormula p E active e rank events = coprimeFormula p E active e rank events := by
  classical
  unfold capacityFormula coprimeFormula
  apply Finset.sum_congr rfl
  intro t _
  simp only [compatible_iff_pairwise_coprime p active e rank t.val hp hc hpos]

/-- Capacity-class independence polynomial: the exact maximal covered
integer-period count, with an actual attaining global residue assignment. -/
theorem integer_capacity_independence_formula (events : Finset ι) (n : κ → ℕ)
    (hp : ∀ k, 1 < p k) (hc : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (he : ∀ k j, e k j ≤ E k) (hm : ∀ k, Monotone (e k))
    (hpos : ∀ k i, i ∈ active k → 0 < e k (rank k i))
    (hrank : ∀ k i, i ∈ active k → rank k i < n k)
    (hinj : ∀ k, (active k : Set ι).InjOn (rank k))
    (hcap : ∀ k, (∑ j ∈ Finset.range (n k), p k ^ E k / p k ^ e k j) ≤ p k ^ E k) :
    (∀ old : ι → Fin (period p E),
      (periodScore p E active e rank events old : ℤ) ≤ coprimeFormula p E active e rank events) ∧
    ∃ r : ι → Fin (period p E),
      (periodScore p E active e rank events r : ℤ) = coprimeFormula p E active e rank events := by
  rw [← capacityFormula_eq_coprime p E active e rank events hp hc hpos]
  exact integer_capacity_formula p E active e rank events n (fun k => by linarith [hp k])
    hc he hm hrank hinj hcap

omit [DecidableEq κ] in
theorem compatible_modulus_dvd (t : Finset ι) (hc : Compatible active t)
    (he : ∀ k j, e k j ≤ E k) :
    (∏ i ∈ t, modulus p active e rank i) ∣ period p E := by
  rw [← localModulus_prod]
  unfold period
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun k _ =>
    compatible_divisibility p E active e rank t k hc (he k))

/-- Normalized periodic density as the alternating reciprocal-product
sum over nonempty coprime subfamilies. -/
noncomputable def coprimeDensity (events : Finset ι) : ℚ := by
  classical
  exact ∑ t : events.powerset.filter (·.Nonempty),
    if (t.val : Set ι).Pairwise (fun i j =>
      (modulus p active e rank i).Coprime (modulus p active e rank j))
    then (-1 : ℚ) ^ (t.val.card+1) / ((∏ i ∈ t.val, modulus p active e rank i : ℕ) : ℚ)
    else 0

omit [DecidableEq κ] in
theorem coprimeFormula_normalized (events : Finset ι)
    (hp : ∀ k, 1 < p k) (hc : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (he : ∀ k j, e k j ≤ E k)
    (hpos : ∀ k i, i ∈ active k → 0 < e k (rank k i)) :
    (coprimeFormula p E active e rank events : ℚ) / (period p E : ℚ) =
      coprimeDensity p active e rank events := by
  classical
  have hp' : ∀ k, 0 < p k := fun k => by have := hp k; omega
  have hL : (period p E : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (show 0 < period p E from Finset.prod_pos (fun k _ => pow_pos (hp' k) _)))
  unfold coprimeFormula coprimeDensity
  rw [Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : (t.val : Set ι).Pairwise (fun i j =>
      (modulus p active e rank i).Coprime (modulus p active e rank j))
  · have hcompat := (compatible_iff_pairwise_coprime p active e rank t.val hp hc hpos).mpr ht
    have hdvd := compatible_modulus_dvd p E active e rank t.val hcompat he
    let D := ∏ i ∈ t.val, modulus p active e rank i
    have hD : (D : ℚ) ≠ 0 := by
      have hDn : 0 < D := Finset.prod_pos (fun i _ => by
        unfold modulus
        exact Finset.prod_pos (fun k _ => pow_pos (hp' k) _))
      exact_mod_cast (ne_of_gt hDn)
    have hmul : ((period p E / D : ℕ) : ℚ) * (D : ℚ) = (period p E : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have heq : ((period p E / D : ℕ) : ℚ) = (period p E : ℚ) / (D : ℚ) :=
      (eq_div_iff hD).mpr hmul
    simp only [ite_eq_left ht, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    change (-1 : ℚ) ^ (t.val.card + 1) * ((period p E / D : ℕ) : ℚ) / (period p E : ℚ) =
      (-1 : ℚ) ^ (t.val.card + 1) / (D : ℚ)
    rw [heq]
    field_simp
  · simp [ht]

/-- The optimum covered *fraction* of the full CRT period is exactly
the coprime independence polynomial evaluated at the reciprocal moduli. -/
theorem integer_capacity_density_formula (events : Finset ι) (n : κ → ℕ)
    (hp : ∀ k, 1 < p k) (hc : ∀ i j, i ≠ j → (p i).Coprime (p j))
    (he : ∀ k j, e k j ≤ E k) (hm : ∀ k, Monotone (e k))
    (hpos : ∀ k i, i ∈ active k → 0 < e k (rank k i))
    (hrank : ∀ k i, i ∈ active k → rank k i < n k)
    (hinj : ∀ k, (active k : Set ι).InjOn (rank k))
    (hcap : ∀ k, (∑ j ∈ Finset.range (n k), p k ^ E k / p k ^ e k j) ≤ p k ^ E k) :
    (∀ old : ι → Fin (period p E),
      (periodScore p E active e rank events old : ℚ) / period p E ≤
        coprimeDensity p active e rank events) ∧
    ∃ r : ι → Fin (period p E),
      (periodScore p E active e rank events r : ℚ) / period p E =
        coprimeDensity p active e rank events := by
  have h := integer_capacity_independence_formula p E active e rank events n hp hc he hm hpos hrank hinj hcap
  rw [← coprimeFormula_normalized p E active e rank events hp hc he hpos]
  constructor
  · intro old
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast h.1 old
  · obtain ⟨r,hr⟩ := h.2
    refine ⟨r,?_⟩
    congr 1
    exact_mod_cast hr

end Arithmetic

#print axioms productScore_union
#print axioms jointInter_product
#print axioms productScore_ie
#print axioms exists_separated
#print axioms localInter_card_compatible
#print axioms localInter_empty_of_two
#print axioms localModulus_prod
#print axioms compatible_divisibility
#print axioms jointInter_capacity_card
#print axioms separated_formula
#print axioms integer_capacity_formula
#print axioms compatible_iff_pairwise_coprime
#print axioms capacityFormula_eq_coprime
#print axioms integer_capacity_independence_formula
#print axioms compatible_modulus_dvd
#print axioms coprimeFormula_normalized
#print axioms integer_capacity_density_formula
end Erdos278.CapacityFormula
