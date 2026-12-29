import Model

namespace Fair
open Finset

/-- The private variables of each large clause buy one copy of its square-root
mass each. The small clauses together contribute at most nine in total
in the denominator. -/
theorem lower {m k : ℕ} {p : Idx m k → ℝ} (hp : ∀ c, 0 ≤ p c) (hn : p none ≤ 1)
    (a : Fin m → ℝ) (u : Fin k → ℝ) (an : ∀ i, 0 ≤ a i)
    (hu : (∑ j, Real.sqrt (u j)) ≤ 3) (ha : (∑ i, Real.sqrt (a i)) ≤ 3)
    (he : ∀ i j, p (edge i j) ≤ a i * u j) (t : ℕ) (hk : k = 2*t)
    (hb : ∀ i, (1/2 : ℝ)^k / 2 ≤ p (big i)) (hm : 2 * 10 * k * 2^t ≤ m)
    (ht : 0 < t) : (k : ℝ) - 1 ≤ score (blocks m k) p := by
  let D := ∑ i : Fin m, Real.sqrt (p (big i))
  let Z := ∑ c, Real.sqrt (p c)
  let E := ∑ i : Fin m, ∑ j : Fin k, Real.sqrt (p (edge i j))
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hD : 10 * k ≤ D := by
    have hmi : (2:ℝ) * 10 * k * 2^t ≤ m := by exact_mod_cast hm
    calc
      _ ≤ (m:ℝ) / (2 * 2^t) := by
        rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * 2^t)]
        linarith only [hmi]
      _ = ∑ _i : Fin m, 1 / (2 * (2:ℝ)^t) := by
        simp [div_eq_mul_inv]
      _ ≤ D := by
        apply sum_le_sum
        intro i _
        apply Real.le_sqrt_of_sq_le
        refine le_trans ?_ (hb i)
        rw [hk, Nat.mul_comm 2 t, pow_mul, div_pow (1:ℝ) 2 t, one_pow]
        field_simp
        norm_num
  have hE : E ≤ 9 := by
    calc
      E ≤ ∑ i : Fin m, ∑ j : Fin k, Real.sqrt (a i * u j) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => Real.sqrt_le_sqrt (he i j)
      _ = (∑ i, Real.sqrt (a i)) * ∑ j, Real.sqrt (u j) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        simp only [Real.sqrt_mul (an i), mul_sum]
      _ ≤ 3 * 3 := mul_le_mul ha hu (sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by norm_num)
      _ = 9 := by norm_num
  have hZ : Z = Real.sqrt (p none) + (D + E) := by
    unfold Z
    rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hZpos : 0 < Z := by
    have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD
    have hEn : 0 ≤ E := sum_nonneg fun _ _ => sum_nonneg fun _ _ => Real.sqrt_nonneg _
    rw [hZ]
    positivity
  have hZu : Z ≤ D + 10 := by
    have h := Real.sqrt_le_sqrt hn
    rw [Real.sqrt_one] at h
    rw [hZ]
    linarith only [h,hE]
  let r (v : Var m k) :=
    Real.sqrt (∑ c, if v ∈ supp (blocks m k c) then p c else 0)
  have hX (i : Fin m) (j : Fin k) : Real.sqrt (p (big i)) ≤ r (x i j) := by
    have hi : x i j ∈ supp (blocks m k (big i)) := by
      apply mem_image.mpr
      refine ⟨(x i j, true), ?_, rfl⟩
      exact mem_image.mpr ⟨j, mem_univ j, rfl⟩
    apply Real.sqrt_le_sqrt
    let f (c : Idx m k) := if x i j ∈ supp (blocks m k c) then p c else 0
    have hf (c : Idx m k) (_ : c ∈ univ) : 0 ≤ f c := by
      unfold f
      split
      · exact hp c
      · exact le_rfl
    have h := single_le_sum (f := f) hf (mem_univ (big i))
    have heq : f (big i) = p (big i) := ite_eq_left hi
    rw [heq] at h
    exact h
  have hNum : (k:ℝ) * D ≤ ∑ v, r v := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    apply le_add_of_nonneg_of_le (sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    unfold D
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    calc
      _ = ∑ _j : Fin k, Real.sqrt (p (big i)) := by simp
      _ ≤ _ := sum_le_sum fun j _ => hX i j
  change (k:ℝ) - 1 ≤ (1 + ∑ v, r v) / Z
  apply (le_div_iff₀ hZpos).mpr
  refine le_trans (mul_le_mul_of_nonneg_left hZu (sub_nonneg.mpr hk1)) ?_
  linarith only [hNum,hD,hk1]

end Fair
