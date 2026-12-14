import Bitmap

/-!
Check one omitted residue per prime. The list of primes is untrusted.
Bitwise union of the checked positions and a sieve of composites must
cover every index through the cardinality of the pattern.
-/
namespace PrimePatterns.Bitmap
open Finset

def Safe (n x mask : ℕ) : Prop :=
  ∀ p, Nat.Prime p → mask.testBit p = true → ∃ r, Avoids (points (2^n) x) p r

theorem Safe.join {n x a b : ℕ} (ha : Safe n x a) (hb : Safe n x b) :
    Safe n x (a ||| b) := by
  intro p hp he
  rw [Nat.testBit_or, Bool.or_eq_true] at he
  exact he.elim (ha p hp) (hb p hp)

def marks (n x : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (p,c) :: cs => if accepts n x p c then 2^p ||| marks n x cs else marks n x cs

theorem marks_safe (n x : ℕ) (cs : List (ℕ × ℕ)) : Safe n x (marks n x cs) := by
  induction cs with
  | nil =>
    intro p _ he
    simp [marks] at he
  | cons v cs ih =>
    obtain ⟨p,c⟩ := v
    rw [marks]
    split
    next hc =>
      apply Safe.join _ ih
      intro q hq he
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at he
      subst q
      exact ⟨_, omitted hq hc⟩
    next => exact ih

theorem from_mask {n x m mask : ℕ} (size : (points (2^n) x).card = m)
    (hc : Safe n x mask) (ds : List (ℕ × ℕ))
    (he : (cover ds ||| mask) % 2^(m+1) = 2^(m+1)-1) :
    Admissible (points (2^n) x) := by
  intro p hp
  by_cases h : p ≤ m
  · apply hc _ hp
    have ht := congrArg (fun b : ℕ => b.testBit p) he
    have hl : p < m+1 := Nat.lt_succ_of_le h
    simpa [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, prime_clear ds hp, hl] using ht
  · exact large_prime (by omega)

private theorem empty_weight (n : ℕ) : weight n 0 = 0 := by
  cases n <;> simp [weight]

/-- Check two halves independently to bound the reduction's working set. -/
theorem weight_join {n l r L R : ℕ} (x : ℕ)
    (hl : weight n l = L) (hr : weight n r = R)
    (lo : x % 2^(2^n) = l) (hi : x >>> 2^n = r) :
    weight (n+1) x = L + R := by
  subst l r
  rw [weight]
  split
  · subst x
    simp only [Nat.zero_mod, Nat.zero_shiftRight, empty_weight] at hl hr
    omega
  · rw [hl,hr]

end PrimePatterns.Bitmap
