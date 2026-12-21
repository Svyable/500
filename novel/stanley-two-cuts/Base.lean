import Init

namespace Fringe
set_option maxHeartbeats 6000000
abbrev Table := Nat → Nat → Int

/-- Occupancy inequalities at orders 5, 6, 7 in a 15-vertex tree.
The two counts m and r are fixed by the one-edge deck. -/
structure Packing (t : Table) (m r : Int) : Prop where
  nonneg : 0 ≤ t 5 6
  count_nonneg : 0 ≤ r
  inside : t 6 7 ≤ r
  outside : 5 * (m - t 5 7) + 7 * r ≤ 14
  overlap : t 5 6 + t 5 7 - t 6 7 ≤ m

/-- If a difference follows the exceptional direction, packing kills it. -/
theorem capacity {t u : Table} {m r : Int} (ht : Packing t m r) (hu : Packing u m r)
    (k : Int) (a : t 5 6 - u 5 6 = -k) (b : t 5 7 - u 5 7 = -k)
    (c : t 6 7 - u 6 7 = k) : k = 0 := by
  cases ht
  cases hu
  omega

def col (d : Table) (b : Nat) : Nat → Int
  | 0 => 0
  | i+1 => col d b i + d (i+1) b

/-- d records differences in strict nesting counts, including leaves.
Only the upper triangle is used. B is an upper bound on fringe order. -/
structure Kernel (n B : Nat) (d : Table) : Prop where
  absent : ∀ i j, B < j → d i j = 0
  diag : ∀ i, d i i = 0
  mass : ∀ j, col d j (j-1) = 0
  split : ∀ a b, 1 ≤ a → a ≤ b → 2*(a+b) < n →
    d a (a+b) + d b (a+b) = d a b
  rim : ∀ a b c, 1 ≤ a → a ≤ b → b ≤ c → 2*c ≤ n → a+b+c = n →
    d a b + d a c + d b c = 0

end Fringe
