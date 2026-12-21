import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SpectralShell

/-- Pay for the square-root growth of the inverse by a radial exponential weight.
Here u is the square root of the radial increment. -/
theorem exponent_budget (L u lam B : ℝ) (hlam : 0 < lam)
    (h : L ^ 2 ≤ 4 * lam * B) : L * u - lam * u ^ 2 ≤ B := by
  apply le_of_mul_le_mul_left _ (show 0 < 4 * lam by linarith)
  nlinarith [sq_nonneg (2 * lam * u - L)]

/-- Iteration with leakage. Only a fixed finite set of cutoffs is needed. -/
theorem cutoff_iteration (X : ℕ → ℝ) (a b : ℝ) (ha : 0 ≤ a)
    (ha' : 2 * a ≤ 1) (hb : 0 ≤ b) (n : ℕ)
    (step : ∀ j < n, X j ≤ a * X (j + 1) + b) :
    X 0 ≤ a ^ n * X n + 2 * b := by
  induction n generalizing X with
  | zero =>
      rw [pow_zero, one_mul]
      linarith
  | succ n ih =>
      have tail : X 1 ≤ a ^ n * X (n + 1) + 2 * b :=
        ih (fun j => X (j + 1)) (fun j hj => step (j + 1) (Nat.succ_lt_succ hj))
      have err := mul_le_mul_of_nonneg_right ha' hb
      have first := step 0 (Nat.succ_pos n)
      rw [pow_succ]
      nlinarith only [first, err, mul_le_mul_of_nonneg_left tail ha]

/-- Remove the radial weight once, after all cutoff comparisons.
M is the full shell maximum and low is the unweighted low-mode maximum. -/
theorem shell_escape (X : ℕ → ℝ) (a b M W low ε : ℝ) (n : ℕ)
    (ha : 0 ≤ a) (ha' : 2 * a ≤ 1) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hW : 0 ≤ W) (hend : X n ≤ M) (hstart : low ≤ W * X 0)
    (step : ∀ j < n, X j ≤ a * X (j + 1) + b * M)
    (budget : W * (a ^ n + 2 * b) ≤ ε) : low ≤ ε * M := by
  have h := cutoff_iteration X a (b * M) ha ha' (mul_nonneg hb hM) n step
  calc
    low ≤ W * X 0 := hstart
    _ ≤ W * (a ^ n * M + 2 * (b * M)) :=
      mul_le_mul_of_nonneg_left (h.trans
        (add_le_add (mul_le_mul_of_nonneg_left hend (pow_nonneg ha n)) (le_refl _))) hW
    _ = W * (a ^ n + 2 * b) * M := by ring
    _ ≤ ε * M := mul_le_mul_of_nonneg_right budget hM

/-- At a shell maximum, the orthogonal complement must carry the remaining
energy. The spectral gap on that complement then forces angular energy. -/
theorem record_energy (M low tail G gap ε : ℝ)
    (hl : 0 ≤ low) (he : low ≤ ε * M)
    (split : M ^ 2 = low ^ 2 + tail ^ 2)
    (hgap : 0 ≤ gap) (spectral : gap * tail ^ 2 ≤ G ^ 2) :
    gap * (1 - ε ^ 2) * M ^ 2 ≤ G ^ 2 := by
  have bound : (1 - ε ^ 2) * M ^ 2 ≤ tail ^ 2 := by
    nlinarith only [split, mul_self_le_mul_self hl he]
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left bound hgap).trans spectral

#print axioms exponent_budget
#print axioms cutoff_iteration
#print axioms shell_escape
#print axioms record_energy

/-- The adjacent inequality follows from optimality across the selected
points, including ties. S is minus log amplitude up to a constant. -/
theorem compare_minimizers (S D h lam : ℕ → ℝ)
    (pos : ∀ n, 0 < lam n)
    (doubling : ∀ n, lam (n+1) = 2 * lam n)
    (norm : ∀ n, S n = lam n * D n)
    (opt : ∀ n i, S n + lam n * h n ≤ S i + lam n * h i)
    (n : ℕ) : D (n+1) + h (n+1) ≤ D n / 2 + h n := by
  have ht := opt (n+1) n
  rw [norm (n+1), norm n, doubling n] at ht
  apply le_of_mul_le_mul_left _ (pos n)
  linarith only [ht]

#print axioms compare_minimizers

/-- At scale n, D is log inverse amplitude divided by the radial penalty,
h is depth. Testing the preceding maximizer after doubling the penalty gives
the comparison below. The charge can be any proposed lower bound on D. -/
def partialCharge (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => partialCharge w n + w n

theorem record_budget (D h w : ℕ → ℝ)
    (hd : ∀ n, 0 ≤ D n) (hh : ∀ n, 0 ≤ h n)
    (compare : ∀ n, D (n+1) + h (n+1) ≤ D n / 2 + h n)
    (pay : ∀ n, w n ≤ D n) (N : ℕ) :
    partialCharge w N ≤ 2 * (D 0 + h 0) := by
  have aux (n : ℕ) :
      partialCharge w n + 2 * (D n + h n) ≤ 2 * (D 0 + h 0) := by
    induction n with
    | zero => rw [partialCharge, zero_add]
    | succ n ih =>
      rw [partialCharge]
      linarith only [ih, compare n, pay n]
  linarith only [aux N, hd N, hh N]

/-- Normalized low projection, complementary norm and angular norm divided
by the square root of the spectral gap. A divergent positive charge cannot
be paid at all weighted maxima. -/
theorem escape_charge (D h w low tail G : ℕ → ℝ)
    (hd : ∀ n, 0 ≤ D n) (hh : ∀ n, 0 ≤ h n)
    (compare : ∀ n, D (n+1) + h (n+1) ≤ D n / 2 + h n)
    (hw : ∀ n, 0 ≤ w n)
    (small : ∀ n, 0 ≤ low n ∧ low n ≤ 1 / 2)
    (split : ∀ n, 1 = low n ^ 2 + tail n ^ 2)
    (gap : ∀ n, tail n ^ 2 ≤ G n ^ 2)
    (diverge : ∀ B : ℝ, ∃ N, B < partialCharge w N) :
    ∃ n, D n < 2 * w n * G n ^ 2 := by
  by_contra no
  have pay (n : ℕ) : w n ≤ D n := by
    have upper : 2 * w n * G n ^ 2 ≤ D n :=
      le_of_not_gt (fun hn => no ⟨n, hn⟩)
    have e : 1 / 2 ≤ G n ^ 2 := by
      nlinarith only [split n, gap n, mul_self_le_mul_self (small n).1 (small n).2]
    nlinarith only [upper, mul_le_mul_of_nonneg_left e (hw n)]
  obtain ⟨N, hN⟩ := diverge (2 * (D 0 + h 0))
  exact (not_lt_of_ge (record_budget D h w hd hh compare pay N)) hN

/-- Each block [N,2N) contributes at least one half. -/
theorem harmonic_block (N : ℕ) (pos : 0 < N) :
    let w := fun i : ℕ => 1 / ((i : ℝ) + 1)
    partialCharge w N + 1 / 2 ≤ partialCharge w (N + N) := by
  let w := fun i : ℕ => 1 / ((i : ℝ) + 1)
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr pos
  have aux (k : ℕ) (hk : k ≤ N) :
      2 * (N : ℝ) * partialCharge w N + k ≤
        2 * (N : ℝ) * partialCharge w (N + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have bound : (k : ℝ) + 1 ≤ (N : ℝ) := by
        rw [← Nat.cast_succ]
        exact Nat.cast_le.mpr hk
      have denom : 0 < ((N + k : ℕ) : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) (N + k)]
      have cost : 1 ≤ 2 * (N : ℝ) * w (N + k) := by
        unfold w
        rw [← mul_div_assoc, mul_one, le_div_iff₀ denom, one_mul, Nat.cast_add]
        linarith
      have step : partialCharge w (N + k.succ) =
          partialCharge w (N + k) + w (N + k) := by
        change partialCharge w ((N + k) + 1) = _
        rw [partialCharge]
      rw [step, Nat.cast_succ]
      linarith only [ih (Nat.le_of_succ_le hk), cost]
  change partialCharge w N + 1 / 2 ≤ partialCharge w (N + N)
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (N : ℝ) by linarith)
  linarith only [aux N (le_refl N)]

theorem harmonic_unbounded (B : ℝ) :
    ∃ N, B < partialCharge (fun i : ℕ => 1 / ((i : ℝ) + 1)) N := by
  let w := fun i : ℕ => 1 / ((i : ℝ) + 1)
  have aux (k : ℕ) : ∃ N : ℕ, 0 < N ∧ (k : ℝ) ≤ 2 * partialCharge w N := by
    induction k with
    | zero =>
      refine ⟨1, Nat.zero_lt_one, ?_⟩
      norm_num [partialCharge, w]
    | succ k ih =>
      obtain ⟨N, hp, hb⟩ := ih
      refine ⟨N + N, lt_of_lt_of_le hp (Nat.le_add_right N N), ?_⟩
      rw [Nat.cast_succ]
      have block : partialCharge w N + 1 / 2 ≤ partialCharge w (N + N) :=
        harmonic_block N hp
      linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (2 * B)
  obtain ⟨N,_,hb⟩ := aux k
  exact ⟨N, show B < partialCharge w N by linarith⟩

/-- No fixed multiple of (n+1) times normalized log loss controls
normalized angular energy throughout the dyadic sequence. -/
theorem harmonic_escape (D h low tail G : ℕ → ℝ)
    (hd : ∀ n, 0 ≤ D n) (hh : ∀ n, 0 ≤ h n)
    (compare : ∀ n, D (n+1) + h (n+1) ≤ D n / 2 + h n)
    (small : ∀ n, 0 ≤ low n ∧ low n ≤ 1 / 2)
    (split : ∀ n, 1 = low n ^ 2 + tail n ^ 2)
    (gap : ∀ n, tail n ^ 2 ≤ G n ^ 2)
    (K : ℝ) (hk : 0 ≤ K) :
    ∃ n : ℕ, K * ((n : ℝ) + 1) * D n < G n ^ 2 := by
  have scale : 0 ≤ 2 * K := by linarith
  obtain ⟨n, hn⟩ := escape_charge (fun i => 2 * K * D i) (fun i => 2 * K * h i)
    (fun i => 1 / ((i : ℝ) + 1)) low tail G
    (fun i => mul_nonneg scale (hd i)) (fun i => mul_nonneg scale (hh i))
    (fun i => by linarith only [mul_le_mul_of_nonneg_left (compare i) scale])
    (fun i => div_nonneg zero_le_one (add_nonneg (Nat.cast_nonneg i) zero_le_one))
    small split gap harmonic_unbounded
  have pos : 0 < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [← mul_div_assoc, div_mul_eq_mul_div, lt_div_iff₀ pos] at hn
  exact ⟨n, by linarith only [hn]⟩

#print axioms harmonic_escape
#print axioms record_budget
#print axioms escape_charge
#print axioms harmonic_block
#print axioms harmonic_unbounded

end SpectralShell
