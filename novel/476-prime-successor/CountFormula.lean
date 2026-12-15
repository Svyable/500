import Count
import Mathlib.Data.Nat.Factorial.Basic

/-! Closed form for the number of guaranteed alternatives in a round. -/
namespace Branching

private lemma quota_tail {k : ℕ} (hk : 0 < k) (q r : ℕ) (hr : r ≤ k) :
    quota k (k * q + r) = quota k (k * q) * (q + 1) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have lo : q ≤ (k * q + r) / k := by
      rw [Nat.le_div_iff_mul_le hk, Nat.mul_comm q k]
      exact Nat.le_add_right _ _
    have hi : (k * q + r) / k < q + 1 := by
      rw [Nat.div_lt_iff_lt_mul hk, Nat.mul_comm _ k, Nat.mul_succ]
      exact Nat.add_lt_add_left hr _
    have d : (k * q + r) / k = q := by omega
    rw [← Nat.add_assoc, quota, d, ih (by omega), pow_succ]
    ac_rfl

private lemma quota_multiple {k : ℕ} (hk : 0 < k) (q : ℕ) :
    quota k (k * q) = q.factorial ^ k := by
  induction q with
  | zero => simp [quota]
  | succ q ih =>
    rw [Nat.mul_succ, quota_tail hk q k le_rfl, ih, Nat.factorial_succ, mul_pow,
      Nat.mul_comm]

/-- With n = kq + r and 0 ≤ r ≤ k, the quota equals (q!)^k (q+1)^r. -/
theorem quota_formula {k : ℕ} (hk : 0 < k) (q r : ℕ) (hr : r ≤ k) :
    quota k (k * q + r) = q.factorial ^ k * (q + 1) ^ r := by
  rw [quota_tail hk q r hr, quota_multiple hk]

/-- The balanced factorial guarantee at round two in even dimension. -/
theorem quota_two (m : ℕ) : quota 2 (2 * m) = m.factorial ^ 2 :=
  quota_multiple (by decide) m

end Branching

#print axioms Branching.quota_formula
#print axioms Branching.quota_two
