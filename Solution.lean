module
public import Development
public section
open Finset
namespace CoinStability

/-- With k² ordered nonnegative integer piles and weak monotonicity, this is
the least achievable upper bound on all monotone subsequence sums.
The last term is the ceiling of the square root of the remainder. -/
theorem integer_piles (k r : ℕ) (B : ℤ) (hk : 0 < k) (hr : r < k*k)
    (big : (2*(k:ℤ)*(k+1)+3)*(↑(k*(k-1)/2 : ℕ)+k) ≤ B) :
    IsLeast {S : ℤ | ∃ x : Fin (k*k) → ℤ, (∀ i, 0 ≤ x i) ∧
      (∑ i, x i) = k*k*B+r ∧ ∀ u : Finset (Fin (k*k)),
        MonotoneOn x ↑u ∨ AntitoneOn x ↑u → ∑ i ∈ u, x i ≤ S}
      (k*B+↑(k*(k-1)/2 : ℕ)+↑(if r = 0 then 0 else Nat.sqrt (r-1)+1 : ℕ)) :=
  Piles.game k r B hk hr big

/-- Exact optimum for every total, including the four exceptional totals. -/
theorem four_piles (N : ℤ) (hn : 0 ≤ N) :
    IsLeast {S : ℤ | ∃ x : Fin 4 → ℤ, (∀ i, 0 ≤ x i) ∧
      (∑ i, x i) = N ∧ ∀ u : Finset (Fin 4),
        MonotoneOn x ↑u ∨ AntitoneOn x ↑u → ∑ i ∈ u, x i ≤ S}
      (if N ≤ 2 then N else if N = 6 then 4 else
        2*(N/4)+1+(if N%4 = 0 then 0 else if N%4 = 1 then 1 else 2)) :=
  Four.all4 N hn

/-- The uncorrected formula holds for all totals from 4B onward exactly when B ≥ 2. -/
theorem uniform_threshold (B : ℤ) (hb : 0 ≤ B) :
    (∀ N : ℤ, 4*B ≤ N →
      IsLeast {S : ℤ | ∃ x : Fin 4 → ℤ, (∀ i, 0 ≤ x i) ∧
        (∑ i, x i) = N ∧ ∀ u : Finset (Fin 4),
          MonotoneOn x ↑u ∨ AntitoneOn x ↑u → ∑ i ∈ u, x i ≤ S}
        (2*(N/4)+1+(if N%4 = 0 then 0 else if N%4 = 1 then 1 else 2))) ↔ 2 ≤ B :=
  Four.threshold B hb

/-- Maximum total when some weakly monotone triple is present and all weakly
monotone subsequences have sum at most the positive integer S. -/
theorem triple_capacity (S : ℤ) (hs : 0 < S) :
    IsGreatest {N : ℤ | ∃ x : Fin 4 → ℤ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = N ∧
      (∃ i j l : Fin 4, i < j ∧ j < l ∧
        (x i ≤ x j ∧ x j ≤ x l ∨ x l ≤ x j ∧ x j ≤ x i)) ∧
      ∀ u : Finset (Fin 4), MonotoneOn x ↑u ∨ AntitoneOn x ↑u → ∑ i ∈ u, x i ≤ S}
      ((5*S-2)/3) := by
  simp_rw [← Four.has_iff]
  exact Four.tight hs

end CoinStability

#print axioms CoinStability.integer_piles
#print axioms CoinStability.four_piles
#print axioms CoinStability.uniform_threshold
#print axioms CoinStability.triple_capacity
