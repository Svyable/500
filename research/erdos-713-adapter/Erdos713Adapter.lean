import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Erdős 713(ii) snipe adapter (transport core, ours; donor theorem not ours)

FC main (checked 2026-12-22) still tags both `erdos_713.parts.i` and
`erdos_713.parts.ii` `research open`. Kang–Wang–Zhao (Hexagon
2612.04865v1, arXiv:2612.24129 for part (i)) claim, with Lean 4.36
formalization asserted by the authors and no independent replay by us,
infinitely many bipartite `F` with `ex(n,F) ~ c n^α`, `α` irrational in
`(4/3, 3/2)`, e.g. for large primes `k ≡ 1 [MOD 117]`,
`α = 2 - k / (2k - 117 - √2 / (10000 k))`.

This file is the adapter that composition needs, proved here:
1. exponent/constant uniqueness for `c n^α` asymptotics;
2. the donor's displayed `α(k)` is irrational and in `(4/3, 3/2)` for
   `k ≥ 235`;
3. any single bipartite witness graph with an irrational-exponent
   asymptotic negates the exact FC `parts.ii` statement shape
   (restated with Mathlib `extremalNumber`, as in FC).

Label: conditional-on-donor-interface transport. The donor construction
itself is NOT reproved, replayed, or claimed here.
-/

open Filter Asymptotics SimpleGraph
open scoped Classical Topology

namespace Erdos713Adapter

/-- Donor exponent formula (Kang–Wang–Zhao, Hexagon 2612.04865v1). -/
noncomputable def alpha (k : ℕ) : ℝ :=
  2 - k / (2 * k - 117 - Real.sqrt 2 / (10000 * k))

theorem sqrt_two_lt : Real.sqrt 2 < 2 := by
  rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 2)]; norm_num

theorem denom_pos {k : ℕ} (hk : 235 ≤ k) :
    0 < 2 * (k : ℝ) - 117 - Real.sqrt 2 / (10000 * k) := by
  have hk' : (235 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : Real.sqrt 2 / (10000 * k) < 1 := by
    rw [div_lt_one (by positivity)]
    calc Real.sqrt 2 < 2 := sqrt_two_lt
      _ ≤ 10000 * (k : ℝ) := by nlinarith
  linarith

/-- The donor exponent is irrational for every `k ≥ 235`
(in fact whenever the denominator is nonzero and `k ≠ 0`). -/
theorem alpha_irrational {k : ℕ} (hk : 235 ≤ k) : Irrational (alpha k) := by
  intro hrat
  obtain ⟨r, hr⟩ := hrat
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hd := denom_pos hk
  have hd' : (2 * (k : ℝ) - 117 - Real.sqrt 2 / (10000 * k)) ≠ 0 := ne_of_gt hd
  -- k / d = 2 - r is rational and nonzero, so d = k / (2 - r) is rational.
  have hkr : (k : ℝ) / (2 * k - 117 - Real.sqrt 2 / (10000 * k)) = 2 - r := by
    have := hr
    unfold alpha at this
    linarith [this.symm]
  have h2r : (2 : ℝ) - r ≠ 0 := by
    intro h
    rw [h] at hkr
    exact (div_ne_zero hk0 hd') hkr
  have hdrat : ∃ q : ℚ, (2 * (k : ℝ) - 117 - Real.sqrt 2 / (10000 * k)) = q := by
    refine ⟨k / (2 - r), ?_⟩
    push_cast
    rw [eq_div_iff h2r]
    have hkd : (k : ℝ) = (2 - r) * (2 * k - 117 - Real.sqrt 2 / (10000 * k)) :=
      (div_eq_iff hd').mp hkr
    rw [mul_comm]; exact hkd.symm
  obtain ⟨q, hq⟩ := hdrat
  -- Hence √2 = 10000 k (2k - 117 - q) is rational: contradiction.
  apply irrational_sqrt_two
  refine ⟨10000 * k * (2 * k - 117 - q), ?_⟩
  push_cast
  have hk0' : (10000 : ℝ) * k ≠ 0 := by positivity
  have hsqrt : Real.sqrt 2 / (10000 * k) = 2 * k - 117 - q := by linarith [hq]
  rw [div_eq_iff hk0'] at hsqrt
  rw [hsqrt]; ring

/-- Donor exponent lies in `(4/3, 3/2)`, hence in FC's `Set.Ico 1 2`. -/
theorem alpha_mem {k : ℕ} (hk : 235 ≤ k) : alpha k ∈ Set.Ico (1 : ℝ) 2 := by
  have hk' : (235 : ℝ) ≤ k := by exact_mod_cast hk
  have hd := denom_pos hk
  have hsmall : 0 < Real.sqrt 2 / (10000 * k) := by positivity
  have hsmall1 : Real.sqrt 2 / (10000 * k) < 1 := by
    rw [div_lt_one (by positivity)]
    calc Real.sqrt 2 < 2 := sqrt_two_lt
      _ ≤ 10000 * (k : ℝ) := by nlinarith
  constructor
  · -- alpha > 4/3 > 1: k/d < 2/3 since 3k < 2d for k ≥ 235.
    have h : (k : ℝ) / (2 * k - 117 - Real.sqrt 2 / (10000 * k)) < 2 / 3 := by
      rw [div_lt_iff₀ hd]
      have hexp : (2:ℝ)/3 * (2 * k - 117 - Real.sqrt 2 / (10000 * k))
          = 4 * k / 3 - 78 - 2 / 3 * (Real.sqrt 2 / (10000 * k)) := by ring
      rw [hexp]
      have htiny : Real.sqrt 2 / (10000 * k) < 1 / 1000 := by
        rw [div_lt_iff₀ (by positivity : (0:ℝ) < 10000 * k)]
        calc Real.sqrt 2 < 2 := sqrt_two_lt
          _ ≤ 1 / 1000 * (10000 * (k : ℝ)) := by nlinarith [hk']
      linarith [hk', htiny]
    unfold alpha
    linarith
  · -- alpha < 3/2 < 2: k/d > 1/2 since d < 2k.
    have h : (1 : ℝ) / 2 < (k : ℝ) / (2 * k - 117 - Real.sqrt 2 / (10000 * k)) := by
      rw [lt_div_iff₀ hd]
      nlinarith
    unfold alpha
    linarith

/-- Exponent and constant in `c n^α` asymptotics are unique.
This is the lemma that makes one irrational-exponent witness fatal to
FC `parts.ii`: no second, rational, exponent can describe the same `ex`. -/
theorem exponent_unique {c c' α β : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (h : (fun n : ℕ => c * (n : ℝ) ^ α) ~[atTop] (fun n : ℕ => c' * (n : ℝ) ^ β)) :
    α = β ∧ c = c' := by
  have hne : ∀ᶠ n : ℕ in atTop, c' * (n : ℝ) ^ β ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne] at h
  have hratio : Tendsto (fun n : ℕ => (c / c') * (n : ℝ) ^ (α - β)) atTop (𝓝 1) := by
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Pi.div_apply]
    rw [mul_div_mul_comm, ← Real.rpow_sub hn']
  have hαβ : α = β := by
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · -- α - β < 0: ratio → 0, contradicting → 1.
      have h0 : Tendsto (fun n : ℕ => (c / c') * (n : ℝ) ^ (α - β)) atTop (𝓝 0) := by
        have hpow : Tendsto (fun x : ℝ => x ^ (α - β)) atTop (𝓝 0) := by
          have := tendsto_rpow_neg_atTop (show 0 < β - α by linarith)
          simpa [neg_sub] using this
        have := (hpow.comp tendsto_natCast_atTop_atTop).const_mul (c / c')
        simpa using this
      have := tendsto_nhds_unique hratio h0
      norm_num at this
    · -- α - β > 0: ratio → ∞, contradicting → 1.
      have htop : Tendsto (fun n : ℕ => (c / c') * (n : ℝ) ^ (α - β)) atTop atTop := by
        have hpow : Tendsto (fun x : ℝ => x ^ (α - β)) atTop atTop :=
          tendsto_rpow_atTop (by linarith)
        exact Tendsto.const_mul_atTop' (by positivity) (hpow.comp tendsto_natCast_atTop_atTop)
      exact not_tendsto_nhds_of_tendsto_atTop htop 1 hratio
  refine ⟨hαβ, ?_⟩
  subst hαβ
  have : Tendsto (fun _ : ℕ => c / c') atTop (𝓝 1) := by
    refine hratio.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp
  have hcc : c / c' = 1 := (tendsto_nhds_unique this (tendsto_const_nhds (x := c / c'))).symm
  exact (div_eq_one_iff_eq (ne_of_gt hc')).mp hcc

/-- FC `erdos_713.parts.ii` statement shape, restated verbatim in
quantifiers with Mathlib `extremalNumber` (FC main, checked 2026-12-22). -/
def PartsII : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
    ∀ α c : ℝ, α ∈ Set.Ico 1 2 → 0 < c →
      Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ α) →
      α ∈ Set.range ((↑) : ℚ → ℝ)

/-- Adapter: ONE bipartite witness graph with an irrational-exponent
asymptotic negates FC `parts.ii`. Donor interface as hypothesis,
never as a postulate. -/
theorem not_partsII_of_witness
    (q : ℕ) (G : SimpleGraph (Fin q)) (hbip : G.IsBipartite)
    (hedge : 2 ≤ G.edgeFinset.card)
    (α c : ℝ) (hα : α ∈ Set.Ico 1 2) (hc : 0 < c) (hirr : Irrational α)
    (hasymp : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α)) :
    ¬ PartsII := by
  intro hII
  exact hirr (hII q G hbip hedge α c hα hc hasymp)

/-- Falsifier control: rational exponent does NOT negate parts.ii via
this route — the irrationality hypothesis is load-bearing. -/
theorem rational_alpha_not_irrational (r : ℚ) : ¬ Irrational (r : ℝ) :=
  fun h => h ⟨r, rfl⟩

/-- Boundary control: `alpha 235` is a concrete irrational in range. -/
theorem alpha_235 : Irrational (alpha 235) ∧ alpha 235 ∈ Set.Ico (1 : ℝ) 2 :=
  ⟨alpha_irrational (by norm_num), alpha_mem (by norm_num)⟩

end Erdos713Adapter

#print axioms Erdos713Adapter.alpha_irrational
#print axioms Erdos713Adapter.alpha_mem
#print axioms Erdos713Adapter.exponent_unique
#print axioms Erdos713Adapter.not_partsII_of_witness
