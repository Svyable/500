import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace WaveTest
open MeasureTheory

variable {X I : Type*} [MeasurableSpace X] [MeasurableSpace I]
    {μ : Measure X} {ν : Measure I}

/-- A nonzero test pairing gives a strictly positive lower bound by scaling
the test. The inequality comes from the energy of w - t φ. -/
theorem positive_from_test (E L B : ℝ) (hL : L ≠ 0) (hB : 0 ≤ B)
    (test : ∀ t : ℝ, 0 ≤ E - 2 * t * L + t ^ 2 * B) : 0 < E := by
  have hp : 0 < B + 1 := by linarith
  let t := L / (B + 1)
  have he : t * (B + 1) = L := div_mul_cancel₀ L hp.ne'
  have ht : t ≠ 0 := div_ne_zero hL hp.ne'
  have hx : t * (t * (B + 1)) = t * L := congrArg (t * ·) he
  nlinarith only [test t, hx, sq_pos_of_ne_zero ht, mul_nonneg (sq_nonneg t) hB]

/-- Subtract the mixed scattering integral before using coercivity. -/
theorem tangent_positive (p u v : X → ℝ)
    (hu : Integrable (fun x => p x * (u x) ^ 2) μ)
    (hv : Integrable (fun x => p x * u x * v x) μ)
    (data : (∫ x, p x * u x * v x ∂μ) = 0)
    (L B : ℝ) (hL : L ≠ 0) (hB : 0 ≤ B)
    (test : ∀ t : ℝ, 0 ≤ (∫ x, p x * u x * (u x - v x) ∂μ) -
      2 * t * L + t ^ 2 * B) :
    0 < ∫ x, p x * (u x) ^ 2 ∂μ := by
  have id : (∫ x, p x * u x * (u x - v x) ∂μ) = ∫ x, p x * (u x) ^ 2 ∂μ := by
    calc
      _ = ∫ x, p x * (u x) ^ 2 - p x * u x * v x ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by ring
      _ = _ := by rw [integral_sub hu hv, data, sub_zero]
  rw [← id]
  exact positive_from_test _ L B hL hB test

/-- Average over incident directions. Any nonpositive projection against
the averaged squared incident solution is incompatible with the tests. -/
theorem averaged_tangent [SFinite μ] [IsProbabilityMeasure ν]
    (p : X → ℝ) (u v : I → X → ℝ) (L B : I → ℝ)
    (hu : ∀ i, Integrable (fun x => p x * (u i x) ^ 2) μ)
    (hv : ∀ i, Integrable (fun x => p x * u i x * v i x) μ)
    (joint : Integrable (Function.uncurry (fun i x => p x * (u i x) ^ 2)) (ν.prod μ))
    (data : ∀ i, (∫ x, p x * u i x * v i x ∂μ) = 0)
    (hL : ∀ i, L i ≠ 0) (hB : ∀ i, 0 ≤ B i)
    (test : ∀ i (t : ℝ), 0 ≤ (∫ x, p x * u i x * (u i x - v i x) ∂μ) -
      2 * t * L i + t ^ 2 * B i) :
    0 < ∫ x, p x * (∫ i, (u i x) ^ 2 ∂ν) ∂μ := by
  let F := fun i => ∫ x, p x * (u i x) ^ 2 ∂μ
  have pos (i : I) : 0 < F i :=
    tangent_positive p (u i) (v i) (hu i) (hv i) (data i) (L i) (B i) (hL i) (hB i) (test i)
  have hi : Integrable F ν := joint.integral_prod_left
  have hs : Function.support F = Set.univ :=
    Set.eq_univ_of_forall fun i => (pos i).ne'
  have hp : 0 < ∫ i, F i ∂ν := by
    apply (integral_pos_iff_support_of_nonneg (fun i => (pos i).le) hi).2
    rw [hs, measure_univ]
    exact zero_lt_one
  unfold F at hp
  rw [integral_integral_swap (f := fun i x => p x * (u i x) ^ 2) joint] at hp
  simp only [integral_const_mul] at hp
  exact hp

/-- One fixed spatial test can be averaged before optimizing the scalar.
In the application B is its Yukawa energy, independent of direction. -/
theorem averaged_lower_bound [IsProbabilityMeasure ν]
    (E L : I → ℝ) (B : ℝ) (hp : 0 < B)
    (hi : Integrable E ν) (hl : Integrable L ν)
    (test : ∀ i (t : ℝ), 0 ≤ E i - 2 * t * L i + t ^ 2 * B) :
    (∫ i, L i ∂ν) ^ 2 ≤ B * (∫ i, E i ∂ν) := by
  let t := (∫ i, L i ∂ν) / B
  have eq : t * B = ∫ i, L i ∂ν := div_mul_cancel₀ _ hp.ne'
  have h : 0 ≤ ∫ i, E i - 2 * t * L i + t ^ 2 * B ∂ν :=
    integral_nonneg (fun i => test i t)
  have hg : Integrable (fun i => E i - 2 * t * L i) ν := hi.sub (hl.const_mul (2 * t))
  rw [integral_add hg (integrable_const (t ^ 2 * B)),
    integral_sub hi (hl.const_mul (2 * t)), integral_const_mul,
    integral_const, probReal_univ, one_smul, ← eq] at h
  rw [← eq]
  linarith only [mul_nonneg hp.le h]

#print axioms averaged_lower_bound

#print axioms positive_from_test
#print axioms tangent_positive
#print axioms averaged_tangent
end WaveTest

namespace MellinBand

/-- Squared moduli of normalized Mellin multipliers. Each parity follows
a separate recurrence, but the two sequences interlace. -/
theorem interlace (a u : ℕ → ℝ) (N : ℕ)
    (base : a 0 = 1) (one : a 1 = u 0)
    (recurs : ∀ n, a (n+2) = u (n+1) * a n)
    (pos : ∀ i < N, 0 ≤ u i) (bound : u 0 ≤ 1)
    (decr : ∀ i, i+1 < N → u (i+1) ≤ u i) (n : ℕ) (hn : n < N) :
    0 ≤ a n ∧ u n * a n ≤ a (n+1) ∧ a (n+1) ≤ a n := by
  induction n with
  | zero => simp [base, one, bound]
  | succ n ih =>
    obtain ⟨ha, hb, hc⟩ := ih (Nat.lt_of_succ_lt hn)
    have hu := pos (n+1) hn
    refine ⟨(mul_nonneg (pos n (Nat.lt_of_succ_lt hn)) ha).trans hb, ?_, ?_⟩
    · rw [recurs n]
      exact mul_le_mul_of_nonneg_left hc hu
    · rw [recurs n]
      exact (mul_le_mul_of_nonneg_right (decr n hn) ha).trans hb

/-- A short degree shift costs at most a factor two, with no dependence
on the total attenuation from degree zero. -/
theorem short_shift (a : ℕ → ℝ) (δ : ℝ) (j d : ℕ)
    (hd : 0 ≤ δ) (ha : 0 ≤ a j)
    (step : ∀ k < d, (1 - δ) * a (j+k) ≤ a (j+k+1) ∧ a (j+k+1) ≤ a (j+k))
    (budget : (d : ℝ) * δ ≤ 1 / 2) : a j ≤ 2 * a (j+d) := by
  have aux (k : ℕ) (hk : k ≤ d) :
      (1 - (k : ℝ) * δ) * a j ≤ a (j+k) ∧ a (j+k) ≤ a j := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨lo, hi⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨h₁,h₂⟩ := step k hk
      rw [Nat.cast_succ]
      change (1 - ((k : ℝ) + 1) * δ) * a j ≤ a (j+k+1) ∧ a (j+k+1) ≤ a j
      exact ⟨by linarith only [lo, h₁, mul_le_mul_of_nonneg_left hi hd], h₂.trans hi⟩
  linarith only [(aux d (le_refl d)).1, mul_le_mul_of_nonneg_right budget ha]

#print axioms interlace
#print axioms short_shift
end MellinBand
