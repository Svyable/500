# Erdős #106: squares in the unit square

[Erdős #106](https://www.erdosproblems.com/106) asks: if `n` squares with disjoint
interiors lie in the unit square and `f(n)` is the largest possible total side
length, is `f(k² + 1) = k`? The universal conjecture is false: the formal counterexample at k=4 is available as [Erdos106.not_erdos_106 and four_lt_f_seventeen](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos106.lean#L610). An independent exact 17-square witness is [Sprite143's construction](https://github.com/Sprite143/erdos-106-counterexample/tree/edbfb534e78d4f1f9b1a5a7298b9b022285b4962). The smaller case f(10)=3 remains open as far as our audit found. This package states the original universal formulation and develops the still-valid restricted results.

## What is proved

| Statement | Declaration |
| --- | --- |
| Original universal question (false elsewhere; statement retained for reference) | `Erdos106.Conjecture` |
| Lower bound `f(k² + 1) ≥ k` (grid with one cell split in half) | `Erdos106.k_mem_totals` |
| Axis-parallel case, every packing of at most `k² + 1` squares has total ≤ `k` | `Erdos106.axis_total_le` |
| Hence `g(k² + 1) = k` exactly for axis-parallel squares | `Erdos106.axis_isGreatest` |
| Area bound, `∑ dᵢ² ≤ 1` in any orientation | `Erdos106.Packing.sum_sq_le_one` |
| Cauchy–Schwarz bound, `(∑ dᵢ)² ≤ n` | `Erdos106.Packing.total_sq_le` |
| `f(k²) = k` in any orientation | `Erdos106.isGreatest_sq` |
| The wall: #106 is equivalent to the upper bound alone | `Erdos106.conjecture_iff` |
| Best unconditional bound here for `k² + 1` squares, `√(k² + 1)` | `Erdos106.total_le_sqrt_succ` |

`conjecture_iff` says #106 holds exactly when no packing of `k² + 1` squares (any
orientation) has total above `k`. That universal upper bound is false; the ten-square upper bound of 3 is the remaining target treated here.

## Model

A square has a centre, a unit orientation `(c, s)` and a side `d ≥ 0`. A packing
puts each closed square inside `[0,1]²` with pairwise disjoint open squares.
Degenerate squares change nothing: by the area bound, a packing of `k² + 1`
squares with a side `0` has total at most `k` already (a remark, not formalized).

## Credits

* The axis-parallel case is due to Baek, Koizumi and Ueoro,
  [arXiv:2411.07274](https://arxiv.org/abs/2411.07274) (2024). `axis_core` follows
  Baek's lattice-counting argument, with the shift averaging done on a fine
  discrete grid of shifts, so no measure theory is needed there.
* The problem, the lower bound and `f(k²) = k` (area plus Cauchy–Schwarz) are
  classical: Erdős; Newman (`f(5) = 2`); Halász; Erdős–Soifer and Campbell–Staton
  (the general conjecture `f(k² + 2c + 1) = k + c/k`); Praton (reduction to `c = 0`).
  None of the rotated-case statements here is new.

## New boundary rigidity candidate

If every subset of the side lengths avoids a fixed interval about 1, the bottom boundary cannot be covered without a positive strip deficit. The proof divides the squares into near-axis squares (whose inscribed axis-parallel boxes share a common horizontal slice) and tilted squares (whose bottom shadows are short). This uses the actual rotated square geometry, including closed containment and pairwise disjoint strict interiors.

For ten squares, the classical Stromquist equal-square theorem gives a square with side at most 1/(3+1/√2)<0.26975215. Given the explicit rational min-side premise, the new supporting-plane certificate targets total <3.158541505, below the classical area/min-side bound 3.1585415144. This minute numerical improvement is of secondary interest; the general boundary-deficit mechanism is the mathematical contribution. No claim about priority or closure of f(10)=3 is made. The min-side theorem itself is not imported. Exact-head build and independent replay are required before treating the formal candidate as a theorem.

## Replay

CI pins Lean v4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, compiles
every file with fatal warnings, rejects `sorry`, `admit`, `native_decide` and new
axioms, replays the library with `leanchecker --fresh`, and checks that eleven named
declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

```
lake update && lake build SquarePacking && lake env lean SquarePacking/Audit.lean
```
