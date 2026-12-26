import TypeClassTransfer
import TypeClassAsymptotics
import LemmEntropy
import Mathlib.Tactic.Linarith

/-! Exact type amplification of the rational seven-point entropy witness.
All words use the same source type, and each projection's entire pushed
type is attained. This module concerns integer-valued vectors; scalar
radix encoding and the precise FC problem statement are separate. -/

open scoped Topology BigOperators
open Filter Finset
open LemmEntropy TypeClassTransfer

namespace LemmTypeAmplification

def projection (j : Fin 3) (i : Fin 7) : projectionRange j :=
  ⟨project j i, mem_image_of_mem _ (mem_univ i)⟩

theorem projection_counts (j : Fin 3) (z : projectionRange j) :
    ∑ i : {i : Fin 7 // projection j i = z}, mass i.val = projectionMass j z.val := by
  classical
  rw [← Finset.sum_subtype (univ.filter (fun i => projection j i = z)) (by simp) mass]
  rw [Finset.sum_filter]
  unfold projectionMass
  refine sum_congr rfl fun i _ => ?_
  have he : projection j i = z ↔ project j i = z.val := Subtype.ext_iff
  simp only [he]

theorem source_cost : TypeClassAsymptotics.cost mass = sourceCost := by
  rw [TypeClassAsymptotics.cost_eq_logRatio, mass_sum]
  rfl

theorem projected_cost (j : Fin 3) :
    TypeClassAsymptotics.cost (fun z : projectionRange j => projectionMass j z.val) =
      projectionCost j := by
  have hsum : ∑ z : projectionRange j, projectionMass j z.val = 1000000 := by
    rw [Finset.sum_coe_sort]
    exact projection_mass_sum j
  rw [TypeClassAsymptotics.cost_eq_logRatio, hsum]
  unfold projectionCost
  change (∑ z : projectionRange j, logCost (projectionMass j z.val)) =
    ∑ z ∈ projectionRange j, logCost (projectionMass j z)
  exact Finset.sum_coe_sort (projectionRange j) (fun z : ℤ => logCost (projectionMass j z))

private theorem eventual_gap_generic {A B : Type*} [Fintype A] [Fintype B]
    (c : A → ℕ) (d : B → ℕ) (r : ℝ)
    (h : r * TypeClassAsymptotics.cost d < TypeClassAsymptotics.cost c) :
    ∀ᶠ n : ℕ in atTop,
      r * (Real.log (Nat.multinomial univ (fun b => d b*n) : ℝ) / n) <
        Real.log (Nat.multinomial univ (fun a => c a*n) : ℝ) / n :=
  ((tendsto_const_nhds (x := r)).mul (TypeClassAsymptotics.tendsto_log_multinomial d)).eventually_lt
    (TypeClassAsymptotics.tendsto_log_multinomial c) h

theorem eventual_log_gap (j : Fin 3) :
    ∀ᶠ n : ℕ in atTop,
      (1778988 : ℝ)/1000000 *
        (Real.log (Nat.multinomial univ (fun z : projectionRange j => projectionMass j z.val*n) : ℝ) / n)
      < Real.log (Nat.multinomial univ (fun i : Fin 7 => mass i*n) : ℝ) / n := by
  have h : (1778988 : ℝ)/1000000 * TypeClassAsymptotics.cost
      (fun z : projectionRange j => projectionMass j z.val) < TypeClassAsymptotics.cost mass := by
    rw [source_cost, projected_cost]
    exact cost_ratio_certificate j
  exact eventual_gap_generic mass (fun z : projectionRange j => projectionMass j z.val)
    ((1778988 : ℝ)/1000000) h

theorem eventual_log_source_gt (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, B < Real.log (Nat.multinomial univ (fun i : Fin 7 => mass i*n) : ℝ) := by
  have hs := TypeClassAsymptotics.tendsto_log_multinomial mass
  rw [source_cost] at hs
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp : 0 < sourceCost := by linarith only [sourceCost_lower]
  have h := (Filter.Tendsto.const_div_atTop hn B).eventually_lt hs hp
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with n hn' hnpos
  exact (div_lt_div_iff_of_pos_right (by exact_mod_cast hnpos : (0 : ℝ) < n)).mp hn'

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def projectionWords (w : I → Fin 7) (j : Fin 3) : Finset (I → ℤ) :=
  univ.image (fun v : TypeClass w => project j ∘ v.val)

noncomputable def differenceWords (w : I → Fin 7) : Finset (I → ℤ) :=
  univ.image (fun v : TypeClass w => delta ∘ v.val)

theorem card_differenceWords (w : I → Fin 7) :
    (differenceWords w).card = Fintype.card (TypeClass w) := by
  classical
  unfold differenceWords
  rw [card_image_of_injective, card_univ]
  intro v u he
  exact Subtype.ext (coordinate_injection delta delta_injective he)

theorem card_projectionWords (w : I → Fin 7) (j : Fin 3) :
    (projectionWords w j).card = Fintype.card (TypeClass (projection j ∘ w)) := by
  classical
  let g : TypeClass (projection j ∘ w) → I → ℤ := fun v => Subtype.val ∘ v.val
  have hg : Function.Injective g := by
    intro v u he
    apply Subtype.ext
    exact coordinate_injection Subtype.val Subtype.val_injective he
  have h : projectionWords w j = univ.image g := by
    ext u
    simp only [projectionWords, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨⟨projection j ∘ v.val, project_preserves (projection j) v.property⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨u, hu, he⟩ := project_lifts (projection j) w v.val v.property
      refine ⟨⟨u, hu⟩, ?_⟩
      exact congrArg (fun z : I → projectionRange j => Subtype.val ∘ z) he
  rw [h, card_image_of_injective _ hg, card_univ]

omit [DecidableEq I] in
theorem projected_histogram (w : I → Fin 7) (n : ℕ)
    (hw : ∀ i, count w i = mass i*n) (j : Fin 3) (z : projectionRange j) :
    count (projection j ∘ w) z = projectionMass j z.val*n := by
  rw [count_projection]
  simp_rw [hw]
  rw [← sum_mul, projection_counts]

/-- One common type attains all three existential image counts simultaneously.
Every source difference word is distinct. The exact strict coefficient is
transferred from the entropy witness into actual finite cardinalities. -/
theorem eventual_vector_card_gap (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ w : Fin (1000000*n) → Fin 7,
      (∀ i, count w i = mass i*n) ∧ B < Real.log ((differenceWords w).card : ℝ) ∧
      ∀ j : Fin 3, (1778988 : ℝ)/1000000 * Real.log ((projectionWords w j).card : ℝ) <
        Real.log ((differenceWords w).card : ℝ) := by
  filter_upwards [eventual_log_gap 0, eventual_log_gap 1, eventual_log_gap 2,
    eventual_log_source_gt B, eventually_gt_atTop (0 : ℕ)] with n h0 h1 h2 hB hn
  have hsum : ∑ i, mass i*n = 1000000*n := by rw [← sum_mul, mass_sum]
  obtain ⟨w, hw⟩ := exists_word_of_counts (1000000*n) (fun i => mass i*n) hsum
  have hcount : count w = fun i => mass i*n := funext hw
  refine ⟨w, hw, ?_, fun j => ?_⟩
  · rw [card_differenceWords, card_multinomial, hcount]
    exact hB
  have hgap (j : Fin 3) : (1778988 : ℝ)/1000000 *
      (Real.log (Nat.multinomial univ (fun z : projectionRange j => projectionMass j z.val*n) : ℝ) / n)
      < Real.log (Nat.multinomial univ (fun i : Fin 7 => mass i*n) : ℝ) / n := by
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  have hh := hgap j
  rw [← mul_div_assoc] at hh
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh' := (div_lt_div_iff_of_pos_right hn').mp hh
  have hpcount : count (projection j ∘ w) = fun z => projectionMass j z.val*n :=
    funext (projected_histogram w n hw j)
  rw [card_differenceWords, card_projectionWords, card_multinomial, card_multinomial, hcount, hpcount]
  exact hh'

#print axioms projection_counts
#print axioms source_cost
#print axioms projected_cost
#print axioms eventual_log_gap
#print axioms eventual_log_source_gt
#print axioms card_differenceWords
#print axioms card_projectionWords
#print axioms projected_histogram
#print axioms eventual_vector_card_gap

end LemmTypeAmplification
