import MathEconLib.Probability.FinDist.Pinsker
import MathEconLib.Probability.FinDist.KullbackLeiblerChainRule
import MathEconLib.Probability.FinDist.Map
import Mathlib.Tactic

/-!
# Finite selected-pair information charge

Use the native finite-law Pinsker theorem, not a new divergence. The entropy
drop at each dyadic stage is a separate premise; stationarity and scaling are
not inferred from a finite block or from a greedy selection.
-/

open MathEconLib.Probability
open scoped BigOperators
open Finset
namespace SelectedPairEntropy

noncomputable section

variable {W R : Type*} [Fintype W] [Fintype R] [DecidableEq W] [DecidableEq R]

/-- The independent law with precisely the two marginals of the joint law. -/
def independent (P : FinDist (W × R)) : FinDist (W × R) :=
  FinDist.compProd (P.map Prod.fst) (fun _ => P.map Prod.snd)

/-- Joint support is always contained in the support of the product of its marginals. -/
theorem support_independent (P : FinDist (W × R)) :
    P.support ⊆ (independent P).support := by
  classical
  intro x hx
  rcases x with ⟨w, r⟩
  rw [FinDist.mem_support] at hx ⊢
  rw [independent, FinDist.compProd_pmf]
  apply mul_pos
  · change 0 < (P.map Prod.fst) w
    rw [FinDist.map_apply]
    exact hx.trans_le (single_le_sum (fun a _ => P.nonneg a) (by simp))
  · change 0 < (P.map Prod.snd) r
    rw [FinDist.map_apply]
    exact hx.trans_le (single_le_sum (fun a _ => P.nonneg a) (by simp))

/-- Mutual information in natural-log units, using the native support-safe KL. -/
def information (P : FinDist (W × R)) : ℝ :=
  FinDist.klDivReal P (independent P) (support_independent P)

theorem information_nonneg (P : FinDist (W × R)) : 0 ≤ information P :=
  FinDist.klDivReal_nonneg _ _ _

/-- If each fixed selector has the same expected payoff under the block marginal,
the product-law payoff is precisely that shared expectation. -/
theorem independent_expect_eq (P : FinDist (W × R)) (F : W × R → ℝ) (a : ℝ)
    (hf : ∀ r, (P.map Prod.fst).expect (fun w => F (w,r)) = a) :
    (independent P).expect F = a := by
  classical
  simp only [FinDist.expect_eq_sum, smul_eq_mul, Fintype.sum_prod_type,
    independent, FinDist.compProd_pmf]
  calc
    ∑ w, ∑ r, ((P.map Prod.fst).pmf w * (P.map Prod.snd).pmf r) * F (w, r) =
        ∑ r, ∑ w, (P.map Prod.snd).pmf r * ((P.map Prod.fst).pmf w * F (w, r)) := by
      rw [sum_comm]
      exact sum_congr rfl fun r _ => sum_congr rfl fun w _ => by ring
    _ = ∑ r, (P.map Prod.snd).pmf r * a := by
      apply sum_congr rfl
      intro r _
      rw [← mul_sum]
      have H := hf r
      rw [FinDist.expect_eq_sum] at H
      simp only [smul_eq_mul] at H
      rw [H]
    _ = a := by rw [← sum_mul, FinDist.sum_one, one_mul]

/-- One selected pair, not a sum of all pairs: the span is independent of the selector count.
The factor is exactly the one in Hong's single-pair Pinsker estimate. -/
theorem selected_pair_square (P : FinDist (W × R)) (B : ℝ)
    (left right : W × R → ℝ) (hl : ∀ x, |left x| ≤ B) (hr : ∀ x, |right x| ≤ B) :
    (P.expect (fun x => left x * right x) -
      (independent P).expect (fun x => left x * right x)) ^ 2 ≤
        2 * B ^ 4 * information P := by
  let F : W × R → ℝ := fun x => left x * right x
  have hB : 0 ≤ B := by
    obtain ⟨x, _⟩ := P.exists_pmf_pos
    exact (abs_nonneg _).trans (hl x)
  have hF (x : W × R) : |F x| ≤ B ^ 2 := by
    change |left x * right x| ≤ B ^ 2
    rw [abs_mul, pow_two]
    exact mul_le_mul (hl x) (hr x) (abs_nonneg _) hB
  have hspan : ∀ x y, F x - F y ≤ 2 * B ^ 2 := by
    intro x y
    have hx := (abs_le.mp (hF x)).2
    have hy := (abs_le.mp (hF y)).1
    linarith
  have hpin := FinDist.abs_expect_sub_le_mul_sqrt_klDivReal
    P (independent P) (support_independent P) hspan
  change |P.expect F - (independent P).expect F| ≤
    2 * B ^ 2 * Real.sqrt (information P / 2) at hpin
  have hnon : 0 ≤ 2 * B ^ 2 * Real.sqrt (information P / 2) := by positivity
  have hs := mul_le_mul hpin hpin (abs_nonneg _) hnon
  calc
    (P.expect F - (independent P).expect F) ^ 2 =
        |P.expect F - (independent P).expect F| *
          |P.expect F - (independent P).expect F| := by rw [← pow_two, sq_abs]
    _ ≤ (2 * B ^ 2 * Real.sqrt (information P / 2)) *
        (2 * B ^ 2 * Real.sqrt (information P / 2)) := hs
    _ = 2 * B ^ 4 * information P := by
      rw [← pow_two, mul_pow, Real.sq_sqrt (div_nonneg (information_nonneg P) (by norm_num))]
      ring

/-- Concrete consumer: conditional scaling identifies the joint correlation with `near`,
and fixed-selector stationarity identifies the independent correlation with `far`. -/
theorem correlation_charge (P : FinDist (W × R)) (B near far : ℝ)
    (left right : W × R → ℝ) (hl : ∀ x, |left x| ≤ B) (hr : ∀ x, |right x| ≤ B)
    (hjoint : P.expect (fun x => left x * right x) = near)
    (hfixed : ∀ r, (P.map Prod.fst).expect (fun w => left (w,r) * right (w,r)) = far) :
    (near - far) ^ 2 ≤ 2 * B ^ 4 * information P := by
  have h := selected_pair_square P B left right hl hr
  rw [hjoint, independent_expect_eq P _ far hfixed] at h
  exact h

/-- Actual dyadic partition of a finite label set. -/
def shell (P : Finset ℕ) (k : ℕ) : Finset ℕ :=
  P.filter (fun p => 2 ^ k ≤ p ∧ p < 2 ^ (k + 1))

/-- No label can spend the same information budget in two dyadic bands. -/
theorem shell_unique {P : Finset ℕ} {k l p : ℕ}
    (hk : p ∈ shell P k) (hl : p ∈ shell P l) : k = l := by
  have hk' := (mem_filter.mp hk).2
  have hl' := (mem_filter.mp hl).2
  rcases lt_trichotomy k l with h | h | h
  · have hpow : 2 ^ (k + 1) ≤ 2 ^ l :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · exact h
  · have hpow : 2 ^ (l + 1) ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- A finite single-band charge. The entropy drop is supplied, not assumed to follow
from an arithmetic shell. -/
theorem shell_square_charge (P : Finset ℕ) (k h : ℕ) (B : ℝ)
    (gap info : ℕ → ℝ) (b : ℕ → ℝ)
    (hi : ∀ p ∈ shell P k, 0 ≤ info p)
    (hlocal : ∀ p ∈ shell P k, gap p ^ 2 ≤ 2 * B ^ 4 * info p)
    (hdrop : ∑ p ∈ shell P k, info p ≤
      2 * ((h : ℝ) + 1) * (2 : ℝ) ^ k * (b k - b (k+1))) :
    ∑ p ∈ shell P k, gap p ^ 2 / (p : ℝ) ≤
      4 * B ^ 4 * ((h : ℝ) + 1) * (b k - b (k+1)) := by
  have hs : 0 < (2 : ℝ) ^ k := by positivity
  calc
    ∑ p ∈ shell P k, gap p ^ 2 / (p : ℝ) ≤
        ∑ p ∈ shell P k, (2 * B ^ 4 / (2 : ℝ) ^ k) * info p := by
      apply sum_le_sum
      intro p hp
      have hp' : (2 : ℝ) ^ k ≤ (p : ℝ) := by
        exact_mod_cast (mem_filter.mp hp).2.1
      calc
        gap p ^ 2 / (p : ℝ) ≤ (2 * B ^ 4 * info p) / (p : ℝ) :=
          div_le_div_of_nonneg_right (hlocal p hp) (Nat.cast_nonneg _)
        _ ≤ (2 * B ^ 4 * info p) / (2 : ℝ) ^ k :=
          div_le_div_of_nonneg_left (by have := hi p hp; positivity) hs hp'
        _ = (2 * B ^ 4 / (2 : ℝ) ^ k) * info p := by ring
    _ = (2 * B ^ 4 / (2 : ℝ) ^ k) * ∑ p ∈ shell P k, info p := by rw [mul_sum]
    _ ≤ (2 * B ^ 4 / (2 : ℝ) ^ k) *
        (2 * ((h : ℝ) + 1) * (2 : ℝ) ^ k * (b k - b (k+1))) :=
      mul_le_mul_of_nonneg_left hdrop (by positivity)
    _ = _ := by field_simp; ring

/-- Hong's finite weighted square sum, with a retained endpoint entropy rebate. -/
theorem weighted_square_charge (P : Finset ℕ) (K h : ℕ) (B : ℝ)
    (gap info : ℕ → ℝ) (b : ℕ → ℝ)
    (hi : ∀ k ∈ range K, ∀ p ∈ shell P k, 0 ≤ info p)
    (hlocal : ∀ k ∈ range K, ∀ p ∈ shell P k, gap p ^ 2 ≤ 2 * B ^ 4 * info p)
    (hdrop : ∀ k ∈ range K, ∑ p ∈ shell P k, info p ≤
      2 * ((h : ℝ) + 1) * (2 : ℝ) ^ k * (b k - b (k+1))) :
    ∑ k ∈ range K, ∑ p ∈ shell P k, gap p ^ 2 / (p : ℝ) ≤
      4 * B ^ 4 * ((h : ℝ) + 1) * (b 0 - b K) := by
  calc
    ∑ k ∈ range K, ∑ p ∈ shell P k, gap p ^ 2 / (p : ℝ) ≤
        ∑ k ∈ range K, 4 * B ^ 4 * ((h : ℝ) + 1) * (b k - b (k+1)) :=
      sum_le_sum fun k hk => shell_square_charge P k h B gap info b
        (hi k hk) (hlocal k hk) (hdrop k hk)
    _ = _ := by rw [← mul_sum, sum_range_sub']

/-- Bad correlations have a finite reciprocal budget, uniform in the number of labels,
provided the stage entropy inequality is supplied. -/
theorem bad_reciprocal_charge (P : Finset ℕ) (K h : ℕ) (B ε : ℝ)
    (hε : 0 < ε) (gap info : ℕ → ℝ) (b : ℕ → ℝ)
    (hi : ∀ k ∈ range K, ∀ p ∈ shell P k, 0 ≤ info p)
    (hlocal : ∀ k ∈ range K, ∀ p ∈ shell P k, gap p ^ 2 ≤ 2 * B ^ 4 * info p)
    (hdrop : ∀ k ∈ range K, ∑ p ∈ shell P k, info p ≤
      2 * ((h : ℝ) + 1) * (2 : ℝ) ^ k * (b k - b (k+1))) :
    ε ^ 2 * (∑ k ∈ range K, ∑ p ∈ (shell P k).filter (fun p => ε ≤ |gap p|),
      (p : ℝ)⁻¹) ≤ 4 * B ^ 4 * ((h : ℝ) + 1) * (b 0 - b K) := by
  classical
  calc
    ε ^ 2 * (∑ k ∈ range K, ∑ p ∈ (shell P k).filter (fun p => ε ≤ |gap p|),
        (p : ℝ)⁻¹) =
      ∑ k ∈ range K, ∑ p ∈ (shell P k).filter (fun p => ε ≤ |gap p|),
        ε ^ 2 / (p : ℝ) := by simp only [mul_sum, div_eq_mul_inv]
    _ ≤ ∑ k ∈ range K, ∑ p ∈ shell P k, gap p ^ 2 / (p : ℝ) := by
      apply sum_le_sum
      intro k _
      calc
        ∑ p ∈ (shell P k).filter (fun p => ε ≤ |gap p|), ε ^ 2 / (p : ℝ) ≤
          ∑ p ∈ (shell P k).filter (fun p => ε ≤ |gap p|), gap p ^ 2 / (p : ℝ) := by
            apply sum_le_sum
            intro p hp
            have h := (mem_filter.mp hp).2
            have hs := mul_le_mul h h hε.le (abs_nonneg _)
            rw [← pow_two, ← pow_two, sq_abs] at hs
            exact div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => by positivity
    _ ≤ _ := weighted_square_charge P K h B gap info b hi hlocal hdrop

/-- Exact local finite-law and multiscale ledger composition. The required
joint/independent correlation identities and each entropy-drop inequality are visible. -/
theorem selected_pair_bad_reciprocal (labels : Finset ℕ) (K h : ℕ) (B ε : ℝ)
    (hε : 0 < ε) (P : ℕ → FinDist (W × R)) (near far : ℕ → ℝ)
    (left right : ℕ → W × R → ℝ) (b : ℕ → ℝ)
    (hl : ∀ p x, |left p x| ≤ B) (hr : ∀ p x, |right p x| ≤ B)
    (hjoint : ∀ p, (P p).expect (fun x => left p x * right p x) = near p)
    (hfixed : ∀ p r, ((P p).map Prod.fst).expect (fun w => left p (w,r) * right p (w,r)) = far p)
    (hdrop : ∀ k ∈ range K, ∑ p ∈ shell labels k, information (P p) ≤
      2 * ((h : ℝ) + 1) * (2 : ℝ) ^ k * (b k - b (k+1))) :
    ε ^ 2 * (∑ k ∈ range K, ∑ p ∈ (shell labels k).filter (fun p => ε ≤ |near p - far p|),
      (p : ℝ)⁻¹) ≤ 4 * B ^ 4 * ((h : ℝ) + 1) * (b 0 - b K) := by
  apply bad_reciprocal_charge labels K h B ε hε (fun p => near p - far p)
      (fun p => information (P p)) b
  · exact fun _ _ p _ => information_nonneg (P p)
  · exact fun _ _ p _ => correlation_charge (P p) B (near p) (far p)
      (left p) (right p) (hl p) (hr p) (hjoint p) (hfixed p)
  · exact hdrop

/-- A perfectly coupled two-site law: selecting the correlated sign changes the expected
pair product from zero under the independent law to one under the joint law. -/
def diagonal : FinDist (Bool × Bool) :=
  (FinDist.uniform (α := Bool)).map (fun x => (x,x))

def sign (x : Bool) : ℝ := if x then 1 else -1

theorem diagonal_joint_expect :
    diagonal.expect (fun x => sign x.1 * sign x.2) = 1 := by
  rw [diagonal, FinDist.expect_map]
  have h : (fun x : Bool => (sign x * sign x : ℝ)) = fun _ => 1 := by
    funext x
    cases x <;> norm_num [sign]
  change (FinDist.uniform (α := Bool)).expect (fun x => sign x * sign x) = 1
  rw [h, FinDist.expect_const]

theorem diagonal_independent_expect :
    (independent diagonal).expect (fun x => sign x.1 * sign x.2) = 0 := by
  apply independent_expect_eq
  intro r
  rw [diagonal, FinDist.expect_map, FinDist.expect_map, FinDist.expect_eq_sum]
  cases r <;> norm_num [Function.comp_def, sign, FinDist.uniform_pmf, Fintype.sum_bool, smul_eq_mul]

theorem diagonal_gap : diagonal.expect (fun x => sign x.1 * sign x.2) -
    (independent diagonal).expect (fun x => sign x.1 * sign x.2) = 1 := by
  rw [diagonal_joint_expect, diagonal_independent_expect, sub_zero]

end
end SelectedPairEntropy

#print axioms SelectedPairEntropy.support_independent
#print axioms SelectedPairEntropy.information_nonneg
#print axioms SelectedPairEntropy.independent_expect_eq
#print axioms SelectedPairEntropy.selected_pair_square
#print axioms SelectedPairEntropy.correlation_charge
#print axioms SelectedPairEntropy.shell_unique
#print axioms SelectedPairEntropy.shell_square_charge
#print axioms SelectedPairEntropy.weighted_square_charge
#print axioms SelectedPairEntropy.bad_reciprocal_charge
#print axioms SelectedPairEntropy.selected_pair_bad_reciprocal
#print axioms SelectedPairEntropy.diagonal_joint_expect
#print axioms SelectedPairEntropy.diagonal_independent_expect
#print axioms SelectedPairEntropy.diagonal_gap
