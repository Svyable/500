module

public import TaylorShadow

@[expose] public section

namespace WirsingCubic

abbrev RowBound (S : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) (M E D H : ℝ) :=
  |S i 0| ≤ E ∧ |S i 1| ≤ D ∧ |S i 2| ≤ M*H ∧ |S i 3| ≤ H

theorem det_shadow_three_plus_one {S : Matrix (Fin 4) (Fin 4) ℝ}
    {M E D H F B K : ℝ} (hm : 0 ≤ M)
    (h : ∀ i, i ≠ 3 → RowBound S i M E D H) (k : RowBound S 3 M F B K) :
    |S.det| ≤ 6*M*(F*D*H^2 + E*B*H^2 + 2*E*D*H*K) := by
  have he := (abs_nonneg _).trans (h 0 (by decide)).1
  have hd := (abs_nonneg _).trans (h 0 (by decide)).2.1
  have hh := (abs_nonneg _).trans (h 0 (by decide)).2.2.2
  have hh' := (abs_nonneg _).trans k.2.2.2
  let N (j : Fin 4) := S.submatrix (3 : Fin 4).succAbove j.succAbove
  have n0 := minor_bound (N 0) D (M*H) H (by
    intro i; have hi : (3 : Fin 4).succAbove i ≠ 3 := by fin_cases i <;> decide
    exact ⟨(h _ hi).2.1, (h _ hi).2.2.1, (h _ hi).2.2.2⟩)
  have n1 := minor_bound (N 1) E (M*H) H (by
    intro i; have hi : (3 : Fin 4).succAbove i ≠ 3 := by fin_cases i <;> decide
    exact ⟨(h _ hi).1, (h _ hi).2.2.1, (h _ hi).2.2.2⟩)
  have n2 := minor_bound (N 2) E D H (by
    intro i; have hi : (3 : Fin 4).succAbove i ≠ 3 := by fin_cases i <;> decide
    exact ⟨(h _ hi).1, (h _ hi).2.1, (h _ hi).2.2.2⟩)
  have n3 := minor_bound (N 3) E D (M*H) (by
    intro i; have hi : (3 : Fin 4).succAbove i ≠ 3 := by fin_cases i <;> decide
    exact ⟨(h _ hi).1, (h _ hi).2.1, (h _ hi).2.2.1⟩)
  rw [Matrix.det_succ_row S 3, Fin.sum_univ_four]
  grw [abs_add_le, abs_add_le, abs_add_le]
  norm_num [abs_mul]
  unfold N at *
  obtain ⟨k0,k1,k2,k3⟩ := k
  have hF := (abs_nonneg _).trans k0
  have hB := (abs_nonneg _).trans k1
  simp only [Fin.succAbove_zero] at n0
  calc
    _ ≤ F*(6*D*(M*H)*H) + B*(6*E*(M*H)*H) +
        M*K*(6*E*D*H) + K*(6*E*D*(M*H)) := by gcongr
    _ = _ := by ring

theorem det_shadow_bound {S : Matrix (Fin 4) (Fin 4) ℝ} {M E D H : ℝ}
    (hm : 0 ≤ M) (h : ∀ i, RowBound S i M E D H) :
    |S.det| ≤ 24*M*E*D*H^2 := by
  apply (det_shadow_three_plus_one hm (fun i _ => h i) (h 3)).trans
  exact le_of_eq (by ring)

theorem dirichlet_slope_budget_collapse {C η H K : ℝ}
    (hc : 0 < C) (hp : 0 ≤ η) (hh : 0 < H) (hk : H ≤ K) :
    C/K^3*H^(1-η)*H^2 + C/H^3*K^(1-η)*H^2 + 2*(C/H^3)*H^(1-η)*H*K ≤
      4*C*K/H^(1+η) := by
  have hK := hh.trans_le hk
  rw [Real.rpow_sub hh, Real.rpow_sub hK, Real.rpow_add hh, Real.rpow_one, Real.rpow_one]
  calc
    _ ≤ C/H^3*(K/H^η)*H^2 + C/H^3*(K/H^η)*H^2 + 2*(C/H^3)*(H/H^η)*H*K := by
      gcongr
    _ = _ := by field_simp; ring

theorem rank_three_trapping_interval (A : Matrix (Fin 4) (Fin 4) ℤ) (x : ℝ)
    {C η H K : ℝ} (hc : 0 < C) (hp : 0 ≤ η) (hh : 0 < H) (hk : H ≤ K)
    (h : ∀ i, i ≠ 3 → RowBound ((Int.castRingHom ℝ).mapMatrix A * taylorMatrix x)
      i (1+3* |x|) (C/H^3) (H^(1-η)) H)
    (k : RowBound ((Int.castRingHom ℝ).mapMatrix A * taylorMatrix x)
      3 (1+3* |x|) (C/K^3) (K^(1-η)) K)
    (hs : 24*(1+3* |x|)*C*K < H^(1+η)) : A.det = 0 := by
  have b := det_shadow_three_plus_one (by positivity : 0 ≤ 1+3* |x|) h k
  rw [shadow_det] at b
  by_contra hn
  have hl : (1 : ℝ) ≤ |(A.det : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have hu := (hl.trans b).trans (mul_le_mul_of_nonneg_left
    (dirichlet_slope_budget_collapse hc hp hh hk) (by positivity))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at hu
  linarith

end WirsingCubic
