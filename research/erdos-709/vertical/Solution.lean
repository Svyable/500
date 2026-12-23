module
public import Hall709

/-! Explicit and iterated upper bounds for Erdős 709 on arbitrary inputs. -/
@[expose] public section
namespace Erdos709
open Vertical

theorem five_twelfths (n k : ℕ) (h : n^5 ≤ k^12) : Works n (11*k) := by
  refine transfer (L := 11) (n := n) (k := k) (r := 10) (q := 24) eleven (by decide) (by decide) (by decide) ?_
  simpa only [← pow_mul] using Nat.pow_le_pow_left h 2

theorem seventeen_forty_firsts (n k : ℕ) (h : n^17 ≤ k^41) : Works n (121*k) := by
  refine transfer (L := 121) (n := n) (k := k) (r := 34) (q := 82) long (by decide) (by decide) (by decide) ?_
  simpa only [← pow_mul] using Nat.pow_le_pow_left h 2

/-- Every rational exponent strictly above √2 − 1, with one constant
uniform in the set, its maximum and the starting point. -/
theorem vertical_limit (a b : ℕ) (hb : 0 < b) (cut : b^2 < a^2 + 2*a*b) :
    ∃ L : ℕ, 0 < L ∧ ∀ n k : ℕ, n^a ≤ k^b → Works n (L*k) := by
  obtain ⟨r,q,hr,hq,ratio,L,S,span,sd⟩ := approximate a b cut
  refine ⟨L+1, by omega, ?_⟩
  intro n k h
  refine transfer (L := L+1) (n := n) (k := k) (T := S) (r := r) (q := q) sd
    (fun i hi => by have := span i hi; omega) hq.le (by omega) ?_
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [hn, zero_pow hr.ne']
    exact Nat.zero_le _
  apply (Nat.pow_le_pow_iff_left hb.ne').mp
  calc
    (n^r)^b = n^(r*b) := (pow_mul _ _ _).symm
    _ ≤ n^(a*q) := Nat.pow_le_pow_right hn ratio
    _ = (n^a)^q := pow_mul _ _ _
    _ ≤ (k^b)^q := Nat.pow_le_pow_left h q
    _ = (k^q)^b := by rw [← pow_mul, mul_comm b q, pow_mul]

#print axioms Vertical.liftSD
#print axioms transfer
#print axioms five_twelfths
#print axioms seventeen_forty_firsts
#print axioms vertical_limit
end Erdos709
