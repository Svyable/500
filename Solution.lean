/-
Erdős Problem 241 — Green's upper bound (FC `erdos_241.variants.upper_bound`).

Solution for the Palomar package in this directory. The proof is
`Green241B3Interval.green_b3_counting_bound` from the parent project
`research/erdos241-counting-api` (Svyable/500, merged via PRs #387, #398,
#406, #413), a classical formalization of Green, *Acta Arith.* 100 (2001).

Statement match: this file restates the FC definition `Erdos241.f`
verbatim (same text as `Challenge.lean`, adapted from
`google-deepmind/formal-conjectures`, Apache-2.0) and discharges the FC
statement by the counting-api theorem. The bridge is definitional:
`Erdos241Counting.f` unfolds through `Erdos241Counting.IsBr` to exactly
the FC filter predicate, so the two extremal functions are definitionally
equal and `exact` closes the goal. No new mathematics is claimed; White's
improved constant is out of scope and remains open.

License: Apache-2.0 (see the package README).
-/

module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
public import GreenB3IntervalAssembly

@[expose] public section

open Filter Finset
open scoped Asymptotics Topology

namespace Erdos241

/-- FC-exact extremal function `f N r` (verbatim from Formal Conjectures,
`FormalConjectures/ErdosProblems/241.lean`). -/
noncomputable def f (N r : ℕ) : ℕ :=
  open scoped Classical in
  letI candidates := (Icc 1 N).powerset.filter (fun A ↦
    ∀ m₁ m₂ : Multiset ℕ,
      m₁.card = r → m₂.card = r →
      (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
      m₁.sum = m₂.sum → m₁ = m₂)
  candidates.sup card

/-- Green's upper bound `f(N) ≤ ((7/2)^{1/3} + o(1)) N^{1/3}`, i.e. FC
`erdos_241.variants.upper_bound`, proved by the §6 interval assembly
`Green241B3Interval.green_b3_counting_bound`. -/
theorem erdos_241.variants.upper_bound :
    ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
    ∀ᶠ N in atTop, (f N 3 : ℝ) ≤ ((7 / 2 : ℝ) ^ ((1 : ℝ) / 3) + ε N) * (N : ℝ) ^ ((1 : ℝ) / 3) :=
  Green241B3Interval.green_b3_counting_bound

theorem block_cubes {F : ℕ → ℕ}
    (green : ∃ e : ℕ → ℝ, e =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
      ∀ᶠ n in atTop, (F n : ℝ) ≤ ((7 / 2 : ℝ) ^ ((1 : ℝ) / 3) + e n) * (n : ℝ) ^ ((1 : ℝ) / 3))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℕ, ∀ {ι : Type} (s : Finset ι) (n m : ι → ℕ),
      (∀ i ∈ s, K ≤ n i) → (∀ i ∈ s, m i ≤ F (n i)) →
      ∑ i ∈ s, (m i : ℝ)^3 ≤ (7/2 + δ) * ∑ i ∈ s, (n i : ℝ) := by
  obtain ⟨e,he,hg⟩ := green
  have root (x : ℝ) (hx : 0 ≤ x) : (x ^ ((1:ℝ)/3))^3 = x := by
    simpa using Real.rpow_inv_natCast_pow hx (show (3:ℕ) ≠ 0 by decide)
  have he' := (Asymptotics.isLittleO_one_iff ℝ).mp he
  have hc : Tendsto (fun n => ((7/2:ℝ)^((1:ℝ)/3) + e n)^3) atTop (𝓝 (7/2)) := by
    simpa only [add_zero, root _ (by norm_num : (0:ℝ) ≤ 7/2)] using
      ((tendsto_const_nhds (x := (7/2:ℝ)^((1:ℝ)/3))).add he').pow 3
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    (hg.and (hc.eventually_lt_const (show (7/2:ℝ) < 7/2+δ by linarith)))
  refine ⟨K,?_⟩
  intro ι s n m hn hm
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨ha,hb⟩ := hK _ (hn i hi)
  have hu := (show (m i:ℝ) ≤ F (n i) by exact_mod_cast hm i hi).trans ha
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 3).trans ?_
  rw [mul_pow, root _ (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_right hb.le (Nat.cast_nonneg _)
#print axioms block_cubes
theorem green_blocks {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℕ, ∀ {ι : Type} (s : Finset ι) (n m : ι → ℕ),
      (∀ i ∈ s, K ≤ n i) → (∀ i ∈ s, m i ≤ f (n i) 3) →
      ∑ i ∈ s, (m i : ℝ)^3 ≤ (7/2 + δ) * ∑ i ∈ s, (n i : ℝ) :=
  block_cubes (F := fun n => f n 3) erdos_241.variants.upper_bound hd
#print axioms green_blocks

end Erdos241

#print axioms Erdos241.erdos_241.variants.upper_bound
