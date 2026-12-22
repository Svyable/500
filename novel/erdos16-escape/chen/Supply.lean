import Bridge

open Nat Filter Finset
open scoped Classical Topology
namespace Escape

def IntervalPNT : Prop :=
  ∀ q a : ℕ, 1 ≤ q → a < q → a.Coprime q →
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      ∀ u v : ℝ, x ≤ u → u < v → v ≤ 2 * x → δ * x ≤ v - u →
        |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter
            (fun p => p.Prime ∧ p % q = a)).card : ℝ)
          - (v - u) / ((Nat.totient q : ℝ) * Real.log x)|
        ≤ ε * (v - u) / ((Nat.totient q : ℝ) * Real.log x)

theorem supply_of_pnt (h : IntervalPNT) : Supply := by
  intro d r hd hr
  have hc : (r%d).Coprime d := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hr
  obtain ⟨x₀,_,h₀⟩ := h d (r%d) hd (mod_lt _ hd) hc (1/3) (by norm_num) (1/2) (by norm_num)
  have hp : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 / (12 * d.totient * Real.log 2),by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x₀),
    eventually_ge_atTop 3] with X hx hX
  have h₁ : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have h₃ : (X:ℝ) ≤ 3 * ((X/2:ℕ):ℝ) := by exact_mod_cast (by omega : X ≤ 3*(X/2))
  have h₂ : ((X/2:ℕ):ℝ) ≤ X := by exact_mod_cast (by omega : X/2 ≤ X)
  have hxr : 0 < (X:ℝ) := by positivity
  have hw := h₀ X hx X (↑(X+X/2 : ℕ)) le_rfl (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith)
  rw [Nat.floor_natCast, Nat.floor_natCast, Nat.cast_add, add_sub_cancel_left] at hw
  let P : ℝ := (primeWindow d r X).card
  have hlow : ((X/2:ℕ):ℝ) / (d.totient * Real.log (X:ℝ)) ≤ 2 * P := by
    have hlower := (abs_le.mp hw).1
    rw [mul_div_assoc] at hlower
    unfold P primeWindow
    linarith
  have hb := (div_le_iff₀ (by positivity)).mp hlow
  have hj : 1 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) (by simp; omega)
  have hjr : (1:ℝ) ≤ Nat.log 2 X := by exact_mod_cast hj
  have ht := Real.log_le_log hxr (show (X:ℝ) ≤ 2^(Nat.log 2 X+1) by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le)
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at ht
  have hu : Real.log X ≤ 2 * (Nat.log 2 X:ℝ) * Real.log 2 := by nlinarith
  have pp : 0 ≤ P := by unfold P; positivity
  have step := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*P*d.totient by positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  change 1 * (X:ℝ) ≤ (Nat.log 2 X : ℝ) * P * _
  linarith only [h₃,hb,step]

end Escape
