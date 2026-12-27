import TriWall.Defs

/-!
# Elementary facts about triangular numbers

`t k = k (k + 1) / 2`. The two classical identities used throughout are
`8 t k + 1 = (2 k + 1)²` (odd squares are eight triangular numbers plus one) and the
residues of `t k` modulo `9`, which lie in `{0, 1, 3, 6}`.
-/

namespace Erdos338

/-- The `k`-th triangular number. -/
def tri (k : ℕ) : ℕ := k * (k + 1) / 2

lemma mem_Tri {x : ℕ} : x ∈ Tri ↔ ∃ k, tri k = x := Iff.rfl

lemma tri_mem (k : ℕ) : tri k ∈ Tri := ⟨k, rfl⟩

/-- Odd squares are eight triangular numbers plus one. -/
lemma eight_tri_add_one (k : ℕ) : 8 * tri k + 1 = (2 * k + 1) ^ 2 := by
  obtain ⟨j, hj⟩ := Nat.even_mul_succ_self k
  have h2 : tri k = j := by unfold tri; omega
  rw [h2]
  nlinarith [hj]

lemma tri_strictMono : StrictMono tri := by
  intro a b hab
  have h1 := eight_tri_add_one a
  have h2 := eight_tri_add_one b
  have : (2 * a + 1) ^ 2 < (2 * b + 1) ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
  omega

lemma tri_injective : Function.Injective tri := tri_strictMono.injective

lemma tri_eq_zero_iff {k : ℕ} : tri k = 0 ↔ k = 0 := by
  constructor
  · intro h
    by_contra hk
    have := tri_strictMono (Nat.pos_of_ne_zero hk)
    rw [show tri 0 = 0 from rfl] at this
    omega
  · rintro rfl; rfl

/-- Triangular numbers are `0, 1, 3` or `6` modulo `9`. -/
lemma tri_mod_nine (k : ℕ) :
    tri k % 9 = 0 ∨ tri k % 9 = 1 ∨ tri k % 9 = 3 ∨ tri k % 9 = 6 := by
  have hk : k = 18 * (k / 18) + k % 18 := (Nat.div_add_mod k 18).symm
  set q := k / 18
  set r := k % 18 with hr
  have hr18 : r < 18 := Nat.mod_lt _ (by norm_num)
  obtain ⟨j, hj⟩ := Nat.even_mul_succ_self r
  have hprod : k * (k + 1) = 2 * (9 * (18 * q * q + q * (2 * r + 1)) + j) := by
    rw [hk]; nlinarith [hj]
  have htri : tri k = 9 * (18 * q * q + q * (2 * r + 1)) + j := by
    unfold tri; rw [hprod]; omega
  have hjr : j = r * (r + 1) / 2 := by omega
  rw [htri, Nat.mul_add_mod, hjr]
  interval_cases r <;> simp

/-- No sum of two triangular numbers is `5` modulo `9`. -/
lemma tri_add_tri_mod_nine (a b : ℕ) : (tri a + tri b) % 9 ≠ 5 := by
  rcases tri_mod_nine a with ha | ha | ha | ha <;>
    rcases tri_mod_nine b with hb | hb | hb | hb <;> omega

/-- Squares modulo `8`: odd squares are `1`, even squares are `0` or `4`. -/
lemma sq_mod_eight (x : ℕ) :
    (x % 2 = 1 ∧ x ^ 2 % 8 = 1) ∨ (x % 2 = 0 ∧ (x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 4)) := by
  have h : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := Nat.pow_mod x 2 8
  have h2 : x % 2 = x % 8 % 2 := (Nat.mod_mod_of_dvd x (by norm_num)).symm
  have : x % 8 < 8 := Nat.mod_lt _ (by norm_num)
  rw [h, h2]
  interval_cases (x % 8) <;> simp

/-- A sum of three squares that is `3` modulo `8` has all three terms odd. -/
lemma odd_of_sum_three_sq_mod_eight {x y z : ℕ} (h : (x ^ 2 + y ^ 2 + z ^ 2) % 8 = 3) :
    x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 := by
  rcases sq_mod_eight x with hx | hx <;> rcases sq_mod_eight y with hy | hy <;>
    rcases sq_mod_eight z with hz | hz <;> omega

/-- An odd number is `2 k + 1` for its half `k`, and its square is `8 tri k + 1`. -/
lemma odd_sq_eq (x : ℕ) (hx : x % 2 = 1) : x ^ 2 = 8 * tri (x / 2) + 1 := by
  rw [eight_tri_add_one]; congr 1; omega

/-- Three distinct numbers can be listed in increasing order. -/
lemma sort_three {p q r : ℕ} (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) :
    ∃ x y z : ℕ, x < y ∧ y < z ∧ x ^ 2 + y ^ 2 + z ^ 2 = p ^ 2 + q ^ 2 + r ^ 2 := by
  rcases Nat.lt_or_gt_of_ne hpq with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hqr with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hpr with h3 | h3
  all_goals first
    | exact ⟨p, q, r, by omega, by omega, by ring⟩
    | exact ⟨p, r, q, by omega, by omega, by ring⟩
    | exact ⟨q, p, r, by omega, by omega, by ring⟩
    | exact ⟨q, r, p, by omega, by omega, by ring⟩
    | exact ⟨r, p, q, by omega, by omega, by ring⟩
    | exact ⟨r, q, p, by omega, by omega, by ring⟩

end Erdos338
