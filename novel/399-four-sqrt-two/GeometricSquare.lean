module

public import SharpDecay
public import FiniteBound

@[expose] public section
namespace Contact399
variable {n : ℕ} {C : Finset (W n)}

/-- Geometric control of the square-completion remainder, with the best
starting length obtainable from the scalar zero-defect inequality alone. -/
theorem geometric_square (h : Trifferent C) (hn : 534 ≤ n) :
    (n:ℚ) * ((((n:ℚ)-16)*density C+16)^2 - 32*((n:ℚ)-8)) <
      (35/36:ℚ)^(n-534) := by
  apply scaled_square n hn _ (density_bounds h).1
  unfold errA errB
  linarith only [finite_bound h, defect_nonneg C]

theorem square_bound_534 (h : Trifferent C) (hn : 534 ≤ n) :
    (n:ℚ) * ((((n:ℚ)-16)*density C+16)^2 - 32*((n:ℚ)-8)) ≤ 1 :=
  (geometric_square h hn).le.trans
    (pow_le_one₀ (by norm_num) (by norm_num))

end Contact399
