# Erdős 338, triangular variant: both lower bounds and the exact wall

**Verdict: EXACT WALL.** This project is about FC's `erdos_338.variants.triangular`: the
triangular numbers `{k(k+1)/2 : k ∈ ℕ}` (0 included) have basis order `3` and restricted
order `3`. FC marks it solved (Schinzel 1954) but links no formal proof, and it is the one
item in `FormalConjectures/ErdosProblems/338.lean` without one. The Lean here proves
everything about it except two classical inputs, and pins the restricted half to one
exact statement about sums of three distinct squares.

## What is proved, with no hypotheses

The four definitions are copied verbatim from FC's `338.lean` (`TriWall/Defs.lean`).
`Tri` is FC's set, `Set.range fun k : ℕ ↦ k * (k + 1) / 2`.

| Declaration | Statement |
| --- | --- |
| `not_hasOrder_two` | `¬ HasOrder Tri 2`. Every `m ≡ 5 (mod 9)` fails, because triangular numbers are `0, 1, 3, 6 (mod 9)`. |
| `three_le_basisOrder`, `three_le_restrictedOrder` | `3 ≤ basisOrder Tri` and `3 ≤ restrictedOrder Tri`. |
| `restrictedOrder_tri_eq_three_iff` | `restrictedOrder Tri = 3 ↔ wallSet.Finite`. |
| `hasRestrictedOrder_three_iff` | `HasRestrictedOrder Tri 3 ↔ wallSet.Finite`. |
| `thirty_three_not_rep` | `33` is not a sum of at most three distinct triangular numbers (`267 ∈ wallSet`). |
| `wallSet_finite_of_halterKochPair` | Halter-Koch's theorem, in Lopez's pairwise form, makes the wall finite. |

The wall is

```lean
def ThreeDistinctSquares (n : ℕ) : Prop :=
  ∃ x y z : ℕ, x < y ∧ y < z ∧ x ^ 2 + y ^ 2 + z ^ 2 = n

def wallSet : Set ℕ :=
  {n | n % 8 = 3 ∧ ¬ ThreeDistinctSquares n ∧ ¬ ∃ s : ℕ, s ^ 2 + 2 = n}
```

The equivalence is exact in both directions. Distinct triangular numbers
`tri a < tri b < tri c` are distinct odd squares `(2a+1)² < (2b+1)² < (2c+1)²`, and a sum of
three squares that is `3 (mod 8)` uses odd squares only. A representation by one or two
triangular numbers is padded with `tri 0 = 0 = (1² − 1)/8`; the single case where padding
collides is `m = tri a`, which is exactly `8m + 3 = s² + 2`. So the `s² + 2` clause is not a
convenience: without it the equivalence is false at `n = 11` (`11 = 3² + 2`, and `11` is not
a sum of three distinct squares).

A search to `4·10⁵` (not part of the proof) finds `wallSet ∩ [0, 4·10⁵] = {19, 43, 67, 99,
163, 187, 267}`. Only `267 ∈ wallSet` is checked in Lean. `627` fails three distinct squares
but `627 − 2 = 25²`, so it is not on the wall.

## The two classical inputs

```lean
theorem erdos_338_triangular_of (hG : GaussEureka) (hW : wallSet.Finite) :
    basisOrder (Set.range fun k : ℕ ↦ k * (k + 1) / 2) = 3 ∧
      restrictedOrder (Set.range fun k : ℕ ↦ k * (k + 1) / 2) = 3
```

* **`GaussEureka`** (Gauss 1796, from Legendre's three-square theorem): every natural number
  is a sum of three triangular numbers. The statement is written to match
  `Nat.sum_three_triangular` in
  [dumdave-tech/lean-three-squares](https://github.com/dumdave-tech/lean-three-squares/tree/4258a9b9eafa0b8b852fd9c9c8b7c999d3cf2a59)
  (David Thomas McAll, Apache-2.0, following Nathanson, *Additive Number Theory: The
  Classical Bases*, Ch. 1). That repository is pinned to Lean v4.37.0-rc1; composing it here
  is a one-line application once it builds against this Mathlib pin. It is not vendored in
  this commit.
* **Finiteness of the wall.** This is the genuine wall. It follows from F. Halter-Koch, Acta Arith.
  42 (1982), Corollary 1(c), which rests on the growth of class numbers of imaginary quadratic fields
  (Heilbronn, Siegel) and is ineffective: it leaves one possible exception unlocated.
  `erdos_338_triangular_of_halterKoch` takes that input as `halterKochPair`, copied verbatim
  from Javi Lopez's
  [Javilop/erdos-338-restricted-order](https://github.com/Javilop/erdos-338-restricted-order/blob/cbc48674a03e498ebbbf0df733c602459eb9f52c/TrianglePair.lean).
  Lopez's conditional `triangular_orders` is stated for the *positive* triangular numbers;
  FC's set includes `0`, which is the set treated here.

## Credits

Gauss (Eureka theorem), Legendre (three squares), Halter-Koch (three distinct squares),
Heilbronn and Siegel (class-number growth), Schinzel (the triangular statement, as cited by
FC). Javi Lopez isolated the pairwise Halter-Koch input in Lean; David Thomas McAll
formalized the three-square and three-triangular theorems.

## Replay

Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (FC's pin).

```bash
lake exe cache get Mathlib.Order.Filter.AtTopBot.Basic Mathlib.Data.ENat.Lattice Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Order.Interval.Finset.Nat Mathlib.Algebra.Group.Nat.Even Mathlib.Tactic.IntervalCases Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake build TriWall
for f in Defs Basic Orders Wall Bridge; do lake env lean -DwarningAsError=true TriWall/$f.lean; done
lake env lean Audit.lean            # 12 declarations, [propext, Classical.choice, Quot.sound]
lake env leanchecker --fresh TriWall.Bridge
```
