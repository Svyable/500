/- Atlas 482 Zaremba bound 5, seed c = 57 for 11^57: search-tree wall.
   PR #28: residual is exactly odd c >= 57.  This packet proves the
   continuant spacing law that prunes the seed search: positions n
   with 11 | K_n (prefix continuant) are isolated with gaps >= 3,
   and a gap of exactly 3 forces the last two digits to be (2,5) or
   (5,2).  Hence a Hensel/beam search that lifts one power of 11 per
   block must use blocks of >= 3 digits with forced middle pairs at
   every exact return -- the naive 2-digits-per-level beam is empty
   (checker: 0 candidates at level 2).  NOT SOLVED: no c=57 seed is
   exhibited; flip is a seed word (then tower c*2^j) or a uniform
   odd-step invariant passing the PR #28 offset test. -/
namespace FrontierNext.ZarembaC57

/-- Continuant recurrence, mod 11 core.  K_n = 11*a, K_{n-1} = b
    with b % 11 ≠ 0 (consecutive continuants are coprime). -/
theorem gap_one_not_divisible (a b x : Nat) (hb : b % 11 ≠ 0) :
    (x * (11 * a) + b) % 11 ≠ 0 := by
  have h : (x * (11 * a) + b) % 11 = b % 11 := by
    rw [Nat.add_mod, Nat.mul_mod]
    simp
  rw [h]; exact hb

theorem gap_two_not_divisible (a b x y : Nat)
    (hb : b % 11 ≠ 0) (hy1 : 1 ≤ y) (hy5 : y ≤ 5) :
    ((x * y + 1) * (11 * a) + y * b) % 11 ≠ 0 := by
  have h : ((x * y + 1) * (11 * a) + y * b) % 11 = (y * (b % 11)) % 11 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod]
    simp [Nat.mul_mod]
  rw [h]
  have hr : b % 11 < 11 := Nat.mod_lt _ (by decide)
  have hy : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by omega
  have hrr : b % 11 = 1 ∨ b % 11 = 2 ∨ b % 11 = 3 ∨ b % 11 = 4 ∨
      b % 11 = 5 ∨ b % 11 = 6 ∨ b % 11 = 7 ∨ b % 11 = 8 ∨
      b % 11 = 9 ∨ b % 11 = 10 := by omega
  rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    rcases hrr with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    rw [h1] <;> decide

theorem gap_three_forces_pair (y z : Nat)
    (hy1 : 1 ≤ y) (hy5 : y ≤ 5) (hz1 : 1 ≤ z) (hz5 : z ≤ 5)
    (h : (y * z + 1) % 11 = 0) :
    (y = 2 ∧ z = 5) ∨ (y = 5 ∧ z = 2) := by
  have hy : y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by omega
  have hz : z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by omega
  rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    simp_all

theorem forced_pairs_work : (2 * 5 + 1) % 11 = 0 ∧ (5 * 2 + 1) % 11 = 0 := by
  decide

/-- Stable end (last digit 2..4) plus gap exactly 3 forces (5,2). -/
theorem stable_end_forces_52 (y z : Nat)
    (hy1 : 1 ≤ y) (hy5 : y ≤ 5) (hz2 : 2 ≤ z) (hz4 : z ≤ 4)
    (h : (y * z + 1) % 11 = 0) : y = 5 ∧ z = 2 := by
  rcases gap_three_forces_pair y z hy1 hy5 (by omega) (by omega) h with
    (⟨-, hz⟩ | h52)
  · omega
  · exact h52

#print axioms gap_one_not_divisible
#print axioms gap_two_not_divisible
#print axioms gap_three_forces_pair
#print axioms stable_end_forces_52
end FrontierNext.ZarembaC57
