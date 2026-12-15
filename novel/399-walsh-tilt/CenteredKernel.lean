import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# A signed factorization of the centered ternary distance kernel

This file concerns the distance-tilt expansion in Girardi, Della Fiore, Lami
and Dalai, *Trifferent codes have exponential growth strictly below 3/2*,
DOI 10.5281/zenodo.25136973, Section 2. The three nonconstant rows are
restrictions of the nontrivial binary characters to the three letters.

The proved bound is local. It does not certify the preprint or a new rate.
-/

namespace TrifferenceTilt

/-- Restricted Walsh characters on the three nonzero binary vectors. -/
def walsh (j : Fin 3) (x : Fin 3) : ℝ := if j = x then 1 else -1

theorem abs_walsh (j x : Fin 3) : |walsh j x| = 1 := by
  unfold walsh
  split <;> norm_num

theorem entry (a : ℝ) (x y : Fin 3) :
    (if x = y then 1 else a) =
      (1 + 3*a)/4 - ((a - 1)/4) *
        (walsh 0 x * walsh 0 y + walsh 1 x * walsh 1 y + walsh 2 x * walsh 2 y) := by
  fin_cases x <;> fin_cases y <;> norm_num [walsh, Fin.ext_iff] <;> ring

theorem centered_coefficient_cost {a : ℝ} (ha : 1 ≤ a) :
    ((|(1+3*a)/4| + 3*|(a-1)/4|)^2)/a ≤ a^2 := by
  have hpos : 0 < a := by linarith
  rw [abs_of_nonneg (by positivity : 0 ≤ (1+3*a)/4),
      abs_of_nonneg (by linarith : 0 ≤ (a-1)/4), div_le_iff₀ hpos]
  have hf : 0 ≤ (a-1)^2 * (4*a-1) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  nlinarith only [hf]

/-- Rational exponent margins for the proposed retuning, using
`log (27/16) ≥ 22/43` and the preprint's upper slope `a < 0.242`.
These inequalities alone do not prove the asymptotic bound. -/
theorem retuning_margins :
    let L : ℚ := 530
    let t : ℚ := 23 / 20000000
    let delta : ℚ := 1 / 10^9
    let beta : ℚ := 22 / 43
    let u := 2*L*t
    let v := 4*L*t
    let w := 2*t + v/2 + v^2/8
    delta < t/2 ∧ u < 1/2 ∧ w < 1/2 ∧
    3*delta < ((1/4 - 242/1000 - u/8)*L - (2 + 21/10))*t ∧
    2*delta < 2*beta*t/L - t^2 - t^4/2 ∧
    2*delta < beta*t - v^2/16 - w^2/8 := by
  norm_num

end TrifferenceTilt

#print axioms TrifferenceTilt.abs_walsh
#print axioms TrifferenceTilt.entry
#print axioms TrifferenceTilt.centered_coefficient_cost

#print axioms TrifferenceTilt.retuning_margins

namespace TrifferenceTilt
open Finset

variable {ι α : Type}

def letter (a : ℝ) (x y : Fin 3) : ℝ := if x = y then 1 else a

/-- One signed expansion against an arbitrary functional given by a finite sum. -/
theorem pair_step (S : Finset ι) (w : ι → ℝ) (x y : ι → Fin 3)
    (a B : ℝ) (h : |∑ i ∈ S, w i| ≤ B)
    (hw : ∀ j, |∑ i ∈ S, w i * (walsh j (x i) * walsh j (y i))| ≤ B) :
    |∑ i ∈ S, w i * letter a (x i) (y i)| ≤
      (|(1+3*a)/4| + 3*|(a-1)/4|)*B := by
  let t := fun j => ∑ i ∈ S, w i * (walsh j (x i) * walsh j (y i))
  have e : (∑ i ∈ S, w i * letter a (x i) (y i)) =
      (1+3*a)/4 * (∑ i ∈ S, w i) - (a-1)/4 * (t 0 + t 1 + t 2) := by
    unfold t
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold letter
    rw [entry]
    ring
  have b : |t 0 + t 1 + t 2| ≤ 3*B := by
    linarith only [abs_add_le (t 0 + t 1) (t 2), abs_add_le (t 0) (t 1),
      show |t 0| ≤ B from hw 0, show |t 1| ≤ B from hw 1, show |t 2| ≤ B from hw 2]
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg ((1+3*a)/4)),
    mul_le_mul_of_nonneg_left b (abs_nonneg ((a-1)/4))]

/-- Tensor transfer for arbitrary signed triple measures. The three maps
may repeat indices, and no independence or positivity of the weights is needed. -/
theorem triple_transfer {n : ℕ} (S : Finset ι) (w : ι → ℝ)
    (x y z : ι → α) (v : α → Fin n → Fin 3) {a B : ℝ} (ha : 1 ≤ a)
    (hB : 0 ≤ B)
    (h : ∀ f g k : α → ℝ, (∀ u, |f u| = 1) → (∀ u, |g u| = 1) →
      (∀ u, |k u| = 1) → |∑ i ∈ S, w i * f (x i) * g (y i) * k (z i)| ≤ B)
    (J : Finset (Fin n)) (f g k : α → ℝ)
    (hf : ∀ u, |f u| = 1) (hg : ∀ u, |g u| = 1) (hk : ∀ u, |k u| = 1) :
    |∑ i ∈ S, w i * f (x i) * g (y i) * k (z i) *
      ∏ j ∈ J, (letter a (v (x i) j) (v (y i) j) *
        letter a (v (x i) j) (v (z i) j) / a)| ≤ (a^2)^J.card * B := by
  induction J using Finset.induction_on generalizing f g k with
  | empty => simpa using h f g k hf hg hk
  | @insert j J hj ih =>
    let X := fun i => v (x i) j
    let Y := fun i => v (y i) j
    let Z := fun i => v (z i) j
    let W := fun (f g k : α → ℝ) i => w i * f (x i) * g (y i) * k (z i) *
      ∏ l ∈ J, (letter a (v (x i) l) (v (y i) l) *
        letter a (v (x i) l) (v (z i) l) / a)
    let twist := fun (f : α → ℝ) t u => f u * walsh t (v u j)
    have unit (f : α → ℝ) (hf : ∀ u, |f u| = 1) (t : Fin 3) :
        ∀ u, |twist f t u| = 1 := fun u => by simp [twist, abs_mul, hf, abs_walsh]
    let L := |(1+3*a)/4| + 3*|(a-1)/4|
    let R := (a^2)^J.card * B
    have first (p r : α → ℝ) (hp : ∀ u, |p u| = 1) (hr : ∀ u, |r u| = 1) :
        |∑ i ∈ S, W p g r i * letter a (X i) (Y i)| ≤ L*R := by
      apply pair_step S (W p g r) X Y a R (ih p g r hp hg hr)
      intro t
      convert ih (twist p t) (twist g t) r (unit p hp t) (unit g hg t) hr using 2
      apply sum_congr rfl
      intro i _
      unfold W twist X Y
      ring
    have second : |∑ i ∈ S, W f g k i * letter a (X i) (Y i) *
        letter a (X i) (Z i)| ≤ L*(L*R) := by
      apply pair_step S (fun i => W f g k i * letter a (X i) (Y i)) X Z a (L*R)
        (first f k hf hk)
      intro t
      convert first (twist f t) (twist k t) (unit f hf t) (unit k hk t) using 2
      apply sum_congr rfl
      intro i _
      unfold W twist X Y Z
      ring
    have pos : 0 < a := by linarith
    simp only [prod_insert hj, card_insert_of_notMem hj]
    rw [pow_succ (a^2) J.card]
    have eq (i : ι) : w i * f (x i) * g (y i) * k (z i) *
        (letter a (v (x i) j) (v (y i) j) * letter a (v (x i) j) (v (z i) j) / a *
        ∏ l ∈ J, (letter a (v (x i) l) (v (y i) l) *
          letter a (v (x i) l) (v (z i) l) / a)) =
        W f g k i * letter a (X i) (Y i) * letter a (X i) (Z i) / a := by
      unfold W X Y Z
      ring
    simp only [eq]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, abs_div, abs_of_pos pos]
    apply (div_le_iff₀ pos).mpr
    have cost : L^2 ≤ a^2*a := (div_le_iff₀ pos).mp (centered_coefficient_cost ha)
    have bound := mul_le_mul_of_nonneg_right cost
      (show 0 ≤ R from mul_nonneg (pow_nonneg (sq_nonneg _) _) hB)
    unfold R at second bound
    linarith only [second,bound]

end TrifferenceTilt
#print axioms TrifferenceTilt.pair_step
#print axioms TrifferenceTilt.triple_transfer
