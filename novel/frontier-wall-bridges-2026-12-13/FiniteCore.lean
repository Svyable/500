import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

namespace WallBridges

/-- Integer shortening recurrence starting from length eight. -/
def upper : ℕ → ℕ → ℕ
  | seed, 0 => seed
  | seed, k+1 => 3 * upper seed k / 2

/-- The weaker seed 23 already bridges lengths 8 through 38.
This does not certify the small-code upper bound itself. -/
theorem shortening_table :
    ∀ k : Fin 31,
      (k.val+8) * (upper 23 k.val * 2^(k.val+8))^2 <
        32 * 3^(2*(k.val+8)) := by
  decide +kernel

theorem shortening_transfer (T : ℕ → ℕ)
    (h₈ : T 8 ≤ 23) (step : ∀ n, 2*T (n+1) ≤ 3*T n) :
    ∀ k, T (8+k) ≤ upper 23 k := by
  intro k
  induction k with
  | zero => simpa [upper] using h₈
  | succ k ih =>
    have h := step (8+k)
    have he : 8+(k+1) = 8+k+1 := by omega
    rw [he]
    change T (8+k+1) ≤ 3 * upper 23 k / 2
    omega

theorem pareto_lower (x y k : ℕ)
    (hx : 2*x ≤ k) (hy : 2*y ≤ k)
    (h : 3*x+2*y ≤ 2*k) :
    max (2*x) (max (2*y) ((3*x+2*y+1)/2)) ≤ k := by
  exact max_le hx (max_le hy (by omega))

/-- Allocate the y-count among m blocks, each supplying two gap-two pairs. -/
theorem even_middle (m y : ℕ) (h₁ : m ≤ y) (h₂ : y ≤ 3*m) :
    ∃ a b c : ℕ, a+b+c=m ∧ a+2*b+3*c=y := by
  let c := (y-m)/2
  let b := (y-m)%2
  let a := m-c-b
  refine ⟨a,b,c,?_,?_⟩ <;> dsimp [a,b,c] <;> omega

/-- Scalar estimate for the nearest quadratic concentration factor. -/
theorem angular_coefficient (u : ℝ) (hu : 1/4 ≤ u) (hU : u ≤ 4) :
    16/25 ≤ 4*u/(1+u)^2 := by
  have hpos : 0 < 1+u := by linarith
  apply (le_div_iff₀ (pow_pos hpos 2)).2
  have h := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hU)
  nlinarith

/-- For u in [0,1], the half-circle loss is bounded by the
reciprocal of the exponent plus one. -/
theorem power_loss (u : ℝ) (hu : 0 ≤ u) (hU : u ≤ 1) (j : ℕ) :
    (j+1:ℝ) * (1-u) * u^j ≤ 1 := by
  have hp : ∀ k : ℕ, u^k ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right ih hu]
  have hstrong : ∀ k : ℕ, (k+1:ℝ)*(1-u)*u^k + u^(k+1) ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := mul_le_mul_of_nonneg_left ih hu
      have h₂ := mul_le_mul_of_nonneg_left (hp (k+1)) (sub_nonneg.mpr hU)
      calc
        _ = u * ((k+1:ℝ)*(1-u)*u^k + u^(k+1)) +
            (1-u)*u^(k+1) := by
          push_cast
          rw [pow_succ u (k+1), pow_succ u k]
          ring
        _ ≤ u*1 + (1-u)*1 := add_le_add h₁ h₂
        _ = 1 := by ring
  have hnon := pow_nonneg hu (j+1)
  linarith [hstrong j]

end WallBridges

#print axioms WallBridges.shortening_table
#print axioms WallBridges.shortening_transfer
#print axioms WallBridges.pareto_lower
#print axioms WallBridges.even_middle
#print axioms WallBridges.angular_coefficient
#print axioms WallBridges.power_loss
