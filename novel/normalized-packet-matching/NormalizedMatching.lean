import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Capacity matching with heterogeneous resource degrees

Wu and Peng's two-phase Brown–Erdős–Sós construction motivates matching already
closed objects, without recursively merging their matches. The following finite
normalization lemma is independent of their particular clusters or certificate.
In particular, equal left row mass can follow from symmetry even when the right
degrees differ.
-/
open Finset
open scoped BigOperators

namespace NormalizedMatching

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- A nonnegative fractional allocation of one unit per left object, with at
most one unit per compatible right resource, implies an actual distinct
compatible matching. -/
theorem injective_of_fractional (N : A → Finset B) (w : A → B → ℝ)
    (hn : ∀ a b, 0 ≤ w a b) (hz : ∀ a b, b ∉ N a → w a b = 0)
    (hr : ∀ a, 1 ≤ ∑ b, w a b) (hc : ∀ b, ∑ a, w a b ≤ 1) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a, f a ∈ N a := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp
  intro S
  have hrow : (S.card : ℝ) ≤ ∑ a ∈ S, ∑ b, w a b := by
    simpa using (Finset.sum_le_sum (s := S) fun a _ => hr a)
  have hcol (b : B) : (∑ a ∈ S, w a b) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun a _ _ => hn a b)).trans
      (hc b)
  have hs : (∑ b ∈ S.biUnion N, ∑ a ∈ S, w a b) = ∑ b, ∑ a ∈ S, w a b := by
    apply Finset.sum_subset (subset_univ _)
    intro b _ hb
    apply Finset.sum_eq_zero
    intro a ha
    exact hz a b (fun h => hb (mem_biUnion.mpr ⟨a, ha, h⟩))
  have hsum : (∑ b ∈ S.biUnion N, ∑ a ∈ S, w a b) ≤ ((S.biUnion N).card : ℝ) := by
    simpa using (Finset.sum_le_sum (s := S.biUnion N) fun b _ => hcol b)
  rw [Finset.sum_comm, ← hs] at hrow
  exact_mod_cast hrow.trans hsum

variable (R : A → B → Prop) [DecidableRel R]

/-- Number of left objects compatible with a right resource. -/
def degree (b : B) : ℕ := (univ.filter fun a => R a b).card

/-- Every covered resource contributes precisely one unit of fractional
capacity, shared among its compatible objects. -/
noncomputable def normalizedWeight (a : A) (b : B) : ℝ :=
  if R a b then ((degree R b : ℕ) : ℝ)⁻¹ else 0

theorem normalizedWeight_nonneg (a : A) (b : B) :
    0 ≤ normalizedWeight R a b := by
  unfold normalizedWeight
  split <;> positivity

theorem column_sum (b : B) (hd : 0 < degree R b) :
    ∑ a, normalizedWeight R a b = 1 := by
  unfold normalizedWeight
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  change (degree R b : ℝ) * (degree R b : ℝ)⁻¹ = 1
  exact mul_inv_cancel₀ (by exact_mod_cast hd.ne')

/-- Exact normalized capacity budget. Uncovered resources may not be counted;
otherwise all columns contribute one unit, and constant row mass implies Hall
whenever the number of resources is at least the number of objects. -/
theorem matching_of_equal_normalized_rows (hcovered : ∀ b, 0 < degree R b)
    (heq : ∀ a a', (∑ b, normalizedWeight R a b) = ∑ b, normalizedWeight R a' b)
    (hcap : Fintype.card A ≤ Fintype.card B) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a, R a (f a) := by
  have hsum : ∑ a : A, ∑ b : B, normalizedWeight R a b = (Fintype.card B : ℝ) := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ _ : B, (1 : ℝ) := Finset.sum_congr rfl (fun b _ => column_sum R b (hcovered b))
      _ = _ := by simp
  have hrow (a : A) : 1 ≤ ∑ b, normalizedWeight R a b := by
    have h : (Fintype.card A : ℝ) * (∑ b, normalizedWeight R a b) =
        (Fintype.card B : ℝ) := by
      rw [← hsum]
      calc
        _ = ∑ a' : A, ∑ b, normalizedWeight R a b := by simp
        _ = _ := Finset.sum_congr rfl (fun a' _ => heq a a')
    have hpos : 0 < (Fintype.card A : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨a⟩
    have hc : (Fintype.card A : ℝ) ≤ Fintype.card B := by exact_mod_cast hcap
    by_contra! hn
    have hlt := mul_lt_mul_of_pos_left hn hpos
    rw [mul_one, h] at hlt
    exact (not_lt_of_ge hc) hlt
  obtain ⟨f, hi, hf⟩ := injective_of_fractional
    (fun a => univ.filter (R a)) (normalizedWeight R)
    (normalizedWeight_nonneg R)
    (fun a b hb => by
      simp only [mem_filter, mem_univ, true_and] at hb
      simp [normalizedWeight, hb]) hrow
    (fun b => (column_sum R b (hcovered b)).le)
  exact ⟨f, hi, fun a => (mem_filter.mp (hf a)).2⟩

/-- Transitivity on the left is sufficient even though the right degrees can
be different: each compatible symmetry carries predecessor sets bijectively. -/
theorem matching_of_transitive_left (hcovered : ∀ b, 0 < degree R b)
    (htrans : ∀ a a', ∃ e : A ≃ A, ∃ g : B ≃ B,
      e a = a' ∧ ∀ x y, R (e x) (g y) ↔ R x y)
    (hcap : Fintype.card A ≤ Fintype.card B) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a, R a (f a) := by
  apply matching_of_equal_normalized_rows R hcovered _ hcap
  intro a a'
  obtain ⟨e, g, he, hg⟩ := htrans a a'
  have hd (b : B) : degree R (g b) = degree R b := by
    unfold degree
    have hmap : (univ.filter fun x => R x b).map e.toEmbedding =
        univ.filter fun x => R x (g b) := by
      ext x
      simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (hg y b).mpr hy
      · intro hx
        exact ⟨e.symm x, (hg (e.symm x) b).mp (by simpa using hx), e.apply_symm_apply x⟩
    rw [← hmap, Finset.card_map]
  calc
    _ = ∑ b : B, normalizedWeight R (e a) (g b) := by
      apply Finset.sum_congr rfl
      intro b _
      simp [normalizedWeight, hd, hg]
    _ = ∑ b : B, normalizedWeight R (e a) b := Equiv.sum_comp g _
    _ = _ := by rw [he]

/-- Global capacity is necessary as well as sufficient under the symmetry
and coverage interface. -/
theorem matching_iff_capacity (hcovered : ∀ b, 0 < degree R b)
    (htrans : ∀ a a', ∃ e : A ≃ A, ∃ g : B ≃ B,
      e a = a' ∧ ∀ x y, R (e x) (g y) ↔ R x y) :
    (∃ f : A → B, Function.Injective f ∧ ∀ a, R a (f a)) ↔
      Fintype.card A ≤ Fintype.card B := by
  constructor
  · rintro ⟨f, hi, _⟩
    exact Fintype.card_le_of_injective f hi
  · exact matching_of_transitive_left R hcovered htrans

/-! ## Small controls at the hypothesis boundary -/

def mixed (a : Fin 2) (b : Fin 3) : Prop :=
  b = 0 ∨ b.val = a.val + 1

instance : DecidableRel mixed := fun a b =>
  inferInstanceAs (Decidable (b = 0 ∨ b.val = a.val + 1))

/-- One column has degree two, the other two have degree one. Row transitivity
still certifies a matching, even though the resource side is not regular. -/
theorem mixed_control :
    degree mixed 0 = 2 ∧ degree mixed 1 = 1 ∧ degree mixed 2 = 1 ∧
      ∃ f : Fin 2 → Fin 3, Function.Injective f ∧ ∀ a, mixed a (f a) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  apply matching_of_transitive_left mixed (by decide) _ (by decide)
  intro a a'
  fin_cases a <;> fin_cases a' <;>
    first
    | exact ⟨Equiv.refl _, Equiv.refl _, by decide, by decide⟩
    | exact ⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide, by decide⟩

def bottleneck (a b : Fin 3) : Prop :=
  (a.val < 2 ∧ b = 0) ∨ (a = 2 ∧ b ≠ 0)

instance : DecidableRel bottleneck := fun a b =>
  inferInstanceAs (Decidable ((a.val < 2 ∧ b = 0) ∨ (a = 2 ∧ b ≠ 0)))

/-- Equal totals and every object and resource locally covered are not enough:
the two-object family has only one shared compatible resource. -/
theorem bottleneck_control :
    (∀ a, ∃ b, bottleneck a b) ∧ (∀ b, 0 < degree bottleneck b) ∧
      ¬ ∃ f : Fin 3 → Fin 3, Function.Injective f ∧ ∀ a, bottleneck a (f a) := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨f, hi, hf⟩
  have h0 := hf 0
  have h1 := hf 1
  have he0 : f 0 = 0 := by simpa [bottleneck] using h0
  have he1 : f 1 = 0 := by simpa [bottleneck] using h1
  exact (by decide : (0 : Fin 3) ≠ 1) (hi (he0.trans he1.symm))

end NormalizedMatching

#print axioms NormalizedMatching.injective_of_fractional
#print axioms NormalizedMatching.column_sum
#print axioms NormalizedMatching.matching_of_equal_normalized_rows
#print axioms NormalizedMatching.matching_of_transitive_left
#print axioms NormalizedMatching.matching_iff_capacity
#print axioms NormalizedMatching.mixed_control
#print axioms NormalizedMatching.bottleneck_control
