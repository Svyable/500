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

/-- The sum of squared deviations of the sides of k² axis-parallel squares
from the uniform side is bounded by 4k times the squared perimeter deficit
in side-length units. The coordinates give lower left corners. Touching is allowed. -/
theorem axis_parallel (k : ℕ) (hk : 0 < k)
    (w x y : Fin (k*k) → ℝ) (D : ℝ) (hd : 0 ≤ D) (hw : ∀ i, 0 < w i)
    (hx : ∀ i, 0 ≤ x i ∧ x i+w i ≤ D) (hy : ∀ i, 0 ≤ y i ∧ y i+w i ≤ D)
    (dis : ∀ i j, i ≠ j → x i+w i ≤ x j ∨ x j+w j ≤ x i ∨
      y i+w i ≤ y j ∨ y j+w j ≤ y i) :
    ∑ i, (w i-D/k)^2 ≤ 4*(k:ℝ)*(k*D-∑ i, w i)^2 :=
  Piles.square_packing_stability hk (Fintype.card_fin _) w x y D hd hw hx hy dis

end CoinStability

#print axioms CoinStability.integer_piles
#print axioms CoinStability.axis_parallel
