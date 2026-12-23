/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic
import Mathlib.Data.Fintype.Pi
import KraftPacking

open scoped BigOperators
namespace Erdos278.ProductOptimizer

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] {X : κ → Type*} [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)]

/-- Number of points in the union of a family of rectangular cylinders. -/
noncomputable def productScore (events : Finset ι) (cells : ∀ k, ι → Finset (X k)) : ℕ := by
  classical
  exact ∑ x : (∀ k, X k), if ∃ i ∈ events, ∀ k, x k ∈ cells k i then 1 else 0

/-- Freeze every coordinate except c. The surviving eligible events share
one union problem on coordinate c. -/
noncomputable def eligible (events : Finset ι) (cells : ∀ k, ι → Finset (X k))
    (c : κ) (y : ∀ j : {j // j ≠ c}, X j) : Finset ι := by
  classical
  exact events.filter (fun i => ∀ j : {j // j ≠ c}, y j ∈ cells j i)

theorem productScore_split (events : Finset ι) (cells : ∀ k, ι → Finset (X k)) (c : κ) :
    productScore events cells =
      ∑ y : (∀ j : {j // j ≠ c}, X j),
        ((eligible events cells c y).biUnion (cells c)).card := by
  classical
  unfold productScore
  let Y := ∀ j : {j // j ≠ c}, X j
  let f : X c × Y → ℕ := fun z =>
    if ∃ i ∈ events, z.1 ∈ cells c i ∧ ∀ j : {j // j ≠ c}, z.2 j ∈ cells j i then 1 else 0
  calc
    _ = ∑ z, f z := by
      apply Fintype.sum_equiv (Equiv.piSplitAt c X)
      intro x
      have he : (∃ i ∈ events, ∀ k, x k ∈ cells k i) ↔
          (∃ i ∈ events, x c ∈ cells c i ∧ ∀ j : {j // j ≠ c}, x j ∈ cells j i) := by
        constructor
        · rintro ⟨i,hi,h⟩
          exact ⟨i,hi,h c,fun j => h j⟩
        · rintro ⟨i,hi,hc,ho⟩
          refine ⟨i,hi,?_⟩
          intro k
          by_cases hk : k=c
          · subst k; exact hc
          · exact ho ⟨k,hk⟩
      change (if (∃ i ∈ events, ∀ k, x k ∈ cells k i) then (1:ℕ) else 0) = (if (∃ i ∈ events, x c ∈ cells c i ∧ ∀ j : {j // j ≠ c}, x j ∈ cells j i) then 1 else 0)
      simp only [he]
    _ = ∑ x, ∑ y, f (x,y) := Fintype.sum_prod_type _
    _ = ∑ y, ∑ x, f (x,y) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      simp only [f,← Finset.card_filter]
      congr 1
      ext x
      simp [eligible,Finset.mem_biUnion,and_left_comm,and_comm]

/-- Simultaneous domination of *every* local union controls the actual product
union, not just a single marginal or a choice tailored to each fibre. -/
theorem one_coordinate_domination (events : Finset ι)
    (old new : ∀ k, ι → Finset (X k)) (c : κ)
    (outside : ∀ k, k ≠ c → old k = new k)
    (inside : ∀ s : Finset ι, (s.biUnion (old c)).card ≤ (s.biUnion (new c)).card) :
    productScore events old ≤ productScore events new := by
  classical
  rw [productScore_split events old c,productScore_split events new c]
  apply Finset.sum_le_sum
  intro y _
  have he : eligible events old c y = eligible events new c y := by
    unfold eligible
    apply Finset.filter_congr
    intro i _
    constructor <;> intro h j
    · rw [← outside j.val j.property]
      exact h j
    · rw [outside j.val j.property]
      exact h j
  rw [← he]
  exact inside _

/-- Replace all coordinates, allowing each coordinate to have its own
finite carrier and its own class sizes. -/
theorem product_domination (events : Finset ι)
    (old new : ∀ k, ι → Finset (X k))
    (h : ∀ k (s : Finset ι), (s.biUnion (old k)).card ≤ (s.biUnion (new k)).card) :
    productScore events old ≤ productScore events new := by
  classical
  let mix := fun A : Finset κ => fun k => if k ∈ A then new k else old k
  have hm (A : Finset κ) : productScore events old ≤ productScore events (mix A) := by
    induction A using Finset.induction_on with
    | empty => simp [mix]
    | insert c A hc ih =>
      apply ih.trans
      apply one_coordinate_domination events (mix A) (mix (insert c A)) c
      · intro k hk
        simp [mix,hk]
      · intro s
        simpa [mix,hc] using h c s
  simpa [mix] using hm Finset.univ

/-- A coordinate may be unconstrained for some events. A simultaneous
disjoint arrangement of its constrained classes dominates arbitrary choices. -/
theorem separated_dominates {Y : Type*} [Fintype Y] [DecidableEq Y]
    (active : Finset ι) (old new : ι → Finset Y)
    (size : ∀ i, (old i).card = (new i).card)
    (free : ∀ i, i ∉ active → new i = Finset.univ)
    (separated : (active : Set ι).PairwiseDisjoint new) :
    ∀ s : Finset ι, (s.biUnion old).card ≤ (s.biUnion new).card := by
  classical
  intro s
  by_cases hs : s ⊆ active
  · have hsep : (s : Set ι).PairwiseDisjoint new := by
      intro i hi j hj hij
      exact separated (hs hi) (hs hj) hij
    calc
      _ ≤ ∑ i ∈ s, (old i).card := Finset.card_biUnion_le
      _ = ∑ i ∈ s, (new i).card := Finset.sum_congr rfl (fun i _ => size i)
      _ = _ := (Finset.card_biUnion hsep).symm
  · obtain ⟨i,hi,ha⟩ := Finset.not_subset.mp hs
    have hn : s.biUnion new = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro x
      exact Finset.mem_biUnion.mpr ⟨i,hi,by rw [free i ha]; exact Finset.mem_univ _⟩
    rw [hn,Finset.card_univ]
    exact Finset.card_le_univ _

/-- Global optimizer: if each coordinate separately has a simultaneous
disjoint arrangement among the active events, one fixed joint assignment
maximizes the covered product count against all equally-sized alternatives. -/
theorem product_optimum_of_separated
    (events : Finset ι) (active : κ → Finset ι)
    (separated : ∀ k, ι → Finset (X k))
    (free : ∀ k i, i ∉ active k → separated k i = Finset.univ)
    (hsep : ∀ k, (active k : Set ι).PairwiseDisjoint (separated k)) :
    ∀ old : ∀ k, ι → Finset (X k),
      (∀ k i, (old k i).card = (separated k i).card) →
      productScore events old ≤ productScore events separated := by
  intro old hsize
  exact product_domination events old separated
    (fun k => separated_dominates (active k) (old k) (separated k) (hsize k) (free k) (hsep k))

section PrimeCapacity
open Erdos278.KraftPacking

variable (p E : κ → ℕ) (active : κ → Finset ι)
  (e : κ → ℕ → ℕ) (rank : κ → ι → ℕ)

/-- Coordinate congruence cylinders. Inactive labels impose no restriction.
Each coordinate can use a different ordering of the active labels. -/
def primeCells [DecidableEq ι] (r : ∀ k, ι → Fin (p k ^ E k)) (k : κ) (i : ι) :
    Finset (Fin (p k ^ E k)) :=
  if i ∈ active k then cell (p k ^ E k) (p k ^ e k (rank k i)) (r k i) else Finset.univ

/-- The coordinate capacity criterion produces a single joint optimizer
against every competing residue assignment. Local orderings and injective
ranks may vary across coordinates. This is the finite product statement;
the CRT transport from a particular integer-modulus instance is separate. -/
theorem prime_capacity_product [DecidableEq ι] (events : Finset ι) (n : κ → ℕ)
    (hp : ∀ k, 0 < p k)
    (he : ∀ k j, e k j ≤ E k)
    (hm : ∀ k, Monotone (e k))
    (hrank : ∀ k i, i ∈ active k → rank k i < n k)
    (hinj : ∀ k, (active k : Set ι).InjOn (rank k))
    (hcap : ∀ k, (∑ j ∈ Finset.range (n k), p k ^ E k / p k ^ e k j) ≤ p k ^ E k) :
    ∃ r : ∀ k, ι → Fin (p k ^ E k),
      ∀ old : ∀ k, ι → Fin (p k ^ E k),
        productScore events (primeCells p E active e rank old) ≤
          productScore events (primeCells p E active e rank r) := by
  classical
  choose r hr using fun k => (prime_power_kraft (p k) (E k)
    (hp k) (e k) (he k) (hm k) (n k)).mpr (hcap k)
  let opt := fun k i => r k (rank k i)
  refine ⟨opt,?_⟩
  intro old
  apply product_optimum_of_separated events active (primeCells p E active e rank opt)
  · intro k i hi
    simp [primeCells,hi]
  · intro k i hi j hj hij
    have hri : rank k i ∈ Finset.range (n k) := Finset.mem_range.mpr (hrank k i hi)
    have hrj : rank k j ∈ Finset.range (n k) := Finset.mem_range.mpr (hrank k j hj)
    have hn : rank k i ≠ rank k j := fun h => hij (hinj k hi hj h)
    have hi' : i ∈ active k := hi
    have hj' : j ∈ active k := hj
    simpa [Function.onFun,primeCells,hi',hj',opt] using hr k hri hrj hn
  · intro k i
    by_cases hi : i ∈ active k
    · simp only [primeCells,ite_eq_left hi]
      rw [card_cell _ _ (pow_pos (hp k) _) (pow_dvd_pow _ (he k _)),
          card_cell _ _ (pow_pos (hp k) _) (pow_dvd_pow _ (he k _))]
    · simp [primeCells,hi]

#print axioms prime_capacity_product
end PrimeCapacity

#print axioms productScore_split
#print axioms one_coordinate_domination
#print axioms product_domination
#print axioms separated_dominates
#print axioms product_optimum_of_separated
end Erdos278.ProductOptimizer
