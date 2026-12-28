import SelectedPairEntropy

/-!
# Price approximate selected-pair stationarity

For the fixed-selector stationarity premise used in the existing Pinsker
charge, retain an explicit approximation error instead of imposing false
pointwise shift invariance. At the arithmetic boundary a fixed endpoint's
preliminary wheel is preserved by translations divisible by its moduli.
This does not infer any entropy drop or full greedy-mask preservation.
-/

open MathEconLib.Probability
open scoped BigOperators
open Finset
namespace SelectedPairApprox
noncomputable section
variable {W R : Type*} [Fintype W] [Fintype R] [DecidableEq W] [DecidableEq R]

/-- Expand the independent expectation as a mixture of fixed-selector means. -/
theorem independent_expect_mix (P : FinDist (W × R)) (F : W × R → ℝ) :
    (SelectedPairEntropy.independent P).expect F =
      ∑ r, (P.map Prod.snd).pmf r * (P.map Prod.fst).expect (fun w => F (w,r)) := by
  classical
  simp only [FinDist.expect_eq_sum, smul_eq_mul, Fintype.sum_prod_type,
    SelectedPairEntropy.independent, FinDist.compProd_pmf]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  ring

/-- A uniformly approximate fixed-selector mean gives the same
approximation for the product-law expectation. -/
theorem independent_expect_near (P : FinDist (W × R))
    (F : W × R → ℝ) (far ε : ℝ)
    (hf : ∀ r, |(P.map Prod.fst).expect (fun w => F (w,r)) - far| ≤ ε) :
    |(SelectedPairEntropy.independent P).expect F - far| ≤ ε := by
  classical
  have he : (SelectedPairEntropy.independent P).expect F - far =
      ∑ r, (P.map Prod.snd).pmf r * ((P.map Prod.fst).expect (fun w => F (w,r)) - far) := by
    rw [independent_expect_mix]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, FinDist.sum_one, one_mul]
  rw [he]
  calc
    |∑ r, (P.map Prod.snd).pmf r * ((P.map Prod.fst).expect (fun w => F (w,r)) - far)| ≤
        ∑ r, |(P.map Prod.snd).pmf r * ((P.map Prod.fst).expect (fun w => F (w,r)) - far)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r, (P.map Prod.snd).pmf r * ε := by
      apply Finset.sum_le_sum
      intro r _
      rw [abs_mul, abs_of_nonneg ((P.map Prod.snd).nonneg r)]
      exact mul_le_mul_of_nonneg_left (hf r) ((P.map Prod.snd).nonneg r)
    _ = ε := by rw [← Finset.sum_mul, FinDist.sum_one, one_mul]

/-- The positive-part excess of the pair discrepancy over the certified
stationarity error, not the raw pointwise difference, is charged to KL. -/
theorem robust_correlation_charge (P : FinDist (W × R)) (B near far ε : ℝ)
    (left right : W × R → ℝ) (hl : ∀ x, |left x| ≤ B) (hr : ∀ x, |right x| ≤ B)
    (hjoint : P.expect (fun x => left x * right x) = near)
    (hfixed : ∀ r, |(P.map Prod.fst).expect (fun w => left (w,r) * right (w,r)) - far| ≤ ε) :
    (max 0 (|near-far| - ε))^2 ≤ 2*B^4*SelectedPairEntropy.information P := by
  let F : W × R → ℝ := fun x => left x * right x
  let u := (SelectedPairEntropy.independent P).expect F
  have hε : |u-far| ≤ ε := independent_expect_near P F far ε hfixed
  have ht : |near-far| ≤ |near-u|+ε := (abs_sub_le near u far).trans
    (add_le_add (le_refl |near-u|) hε)
  have hmax : max 0 (|near-far|-ε) ≤ |near-u| :=
    max_le (abs_nonneg _) (by linarith)
  have hs := SelectedPairEntropy.selected_pair_square P B left right hl hr
  change (P.expect F-u)^2 ≤ _ at hs
  rw [show P.expect F = near from hjoint] at hs
  calc
    (max 0 (|near-far|-ε))^2 ≤ |near-u|^2 := by
      exact pow_le_pow_left₀ (le_max_left _ _) hmax _
    _ = (near-u)^2 := sq_abs _
    _ ≤ _ := hs

/-- Use the existing dyadic telescope on positive-part discrepancies. -/
theorem weighted_robust_charge (P : Finset ℕ) (K h : ℕ) (B : ℝ)
    (gap err info : ℕ → ℝ) (b : ℕ → ℝ)
    (hi : ∀ k ∈ range K, ∀ p ∈ SelectedPairEntropy.shell P k, 0 ≤ info p)
    (hlocal : ∀ k ∈ range K, ∀ p ∈ SelectedPairEntropy.shell P k,
      (max 0 (|gap p| - err p))^2 ≤ 2*B^4*info p)
    (hdrop : ∀ k ∈ range K, ∑ p ∈ SelectedPairEntropy.shell P k, info p ≤
      2*((h : ℝ)+1)*(2 : ℝ)^k*(b k-b (k+1))) :
    ∑ k ∈ range K, ∑ p ∈ SelectedPairEntropy.shell P k,
      (max 0 (|gap p| - err p))^2 / (p : ℝ) ≤ 4*B^4*((h : ℝ)+1)*(b 0-b K) :=
  SelectedPairEntropy.weighted_square_charge P K h B
    (fun p => max 0 (|gap p|-err p)) info b hi hlocal hdrop

/-- Preliminary wheel eligibility is invariant under shifts divisible by
each prime modulus, for the same actual integer endpoint. -/
theorem fixed_endpoint_wheel_shift (Q : Finset ℕ) {n a h : ℕ}
    (han : a+h ≤ n) (hQ : ∀ q ∈ Q, q ∣ h) :
    (∀ q ∈ Q, ¬ q ∣ n-a) ↔ ∀ q ∈ Q, ¬ q ∣ n-(a+h) := by
  constructor
  · intro h0 q hq hd
    apply h0 q hq
    have hd' := Nat.dvd_add hd (hQ q hq)
    rwa [show n-(a+h)+h = n-a by omega] at hd'
  · intro h0 q hq hd
    apply h0 q hq
    have hd' := Nat.dvd_sub hd (hQ q hq)
    rwa [show n-a-h = n-(a+h) by omega] at hd'

end
end SelectedPairApprox
#print axioms SelectedPairApprox.independent_expect_mix
#print axioms SelectedPairApprox.independent_expect_near
#print axioms SelectedPairApprox.robust_correlation_charge
#print axioms SelectedPairApprox.weighted_robust_charge
#print axioms SelectedPairApprox.fixed_endpoint_wheel_shift
