module
public import JointModularBudget
@[expose] public section

/-!
# Normalized information escape from finite modular tests
A finite, budget-uniform analogue motivated by OpenAI's invisible-cokernel
example. No synthetic category, rank completion or limit identification is assumed.
-/

namespace JointModularBudget

noncomputable section

theorem normalized_log_bound {N B n : ℕ} (hN : 0 < N) (hn : 0 < n)
    (ms : List ℕ) (hp : 0 < ms.prod) (hB : ms.prod ≤ B) :
    0 ≤ Real.log (combined N ms : ℝ)/(n:ℝ) ∧
      Real.log (combined N ms : ℝ)/(n:ℝ) ≤ Real.log (B:ℝ)/(n:ℝ) := by
  have hM := Nat.pos_of_dvd_of_pos (combined_dvd_order N ms) hN
  have hm : 1 ≤ (combined N ms : ℝ) := by exact_mod_cast hM
  have hle : combined N ms ≤ B := (Nat.le_of_dvd hp (combined_dvd_product N ms)).trans hB
  have hle' : (combined N ms : ℝ) ≤ B := by exact_mod_cast hle
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  exact ⟨div_nonneg (Real.log_nonneg hm) hn'.le,
    div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hle') hn'.le⟩

/-- The normalized full information in the ordinary finite cyclic model of
order a^n is constant log a, independently of n. -/
theorem normalized_full {a n : ℕ} (hn : 0 < n) :
    Real.log ((a^n:ℕ):ℝ)/(n:ℝ) = Real.log (a:ℝ) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Nat.cast_pow,Real.log_pow]
  field_simp

/-- What cannot be observed under a finite product budget is explicitly lower bounded. -/
theorem unseen_lower {a n B : ℕ} (ha : 0 < a) (hn : 0 < n)
    (ms : List ℕ) (hp : 0 < ms.prod) (hB : ms.prod ≤ B) :
    Real.log (a:ℝ)-Real.log (B:ℝ)/(n:ℝ) ≤
      Real.log ((a^n:ℕ):ℝ)/(n:ℝ) -
        Real.log (combined (a^n) ms : ℝ)/(n:ℝ) := by
  rw [normalized_full hn]
  linarith only [(normalized_log_bound (pow_pos ha n) hn ms hp hB).2]

/-- A fixed finite budget becomes arbitrarily uninformative per unit of
normalization, uniformly over all schedules of tests satisfying the budget.
The schedule may change with n. -/
theorem fixed_budget_uniform {a B : ℕ} (ha : 0 < a) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ms : List ℕ, 0 < ms.prod → ms.prod ≤ B →
      Real.log (combined (a^n) ms : ℝ)/(n:ℝ) < ε := by
  obtain ⟨n₀,h₀⟩ := exists_nat_gt (max 0 (Real.log (B:ℝ)/ε))
  refine ⟨n₀,?_⟩
  intro n hn ms hp hb
  have hn' : (n₀:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ) := (lt_of_le_of_lt (le_max_left _ _) h₀).trans_le hn'
  have hn0 : 0 < n := by exact_mod_cast hpos
  have hlarge := (lt_of_le_of_lt (le_max_right _ _) h₀).trans_le hn'
  have hineq : Real.log (B:ℝ) < ε*(n:ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ hε).mp hlarge
  exact ((normalized_log_bound (pow_pos ha n) hn0 ms hp hb).2).trans_lt
    ((div_lt_iff₀ hpos).mpr hineq)

end
end JointModularBudget

#print axioms JointModularBudget.normalized_log_bound
#print axioms JointModularBudget.normalized_full
#print axioms JointModularBudget.unseen_lower
#print axioms JointModularBudget.fixed_budget_uniform
