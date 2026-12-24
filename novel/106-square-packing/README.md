# Erdős #106: squares in the unit square

[Erdős #106](https://www.erdosproblems.com/106) asks: if `n` squares with disjoint
interiors lie in the unit square and `f(n)` is the largest possible total side
length, is `f(k² + 1) = k`? It is open. This package states it in Lean for squares
in any orientation and lands the pieces around it.

## What is proved

| Statement | Declaration |
| --- | --- |
| Erdős #106 itself (open, stated, not proved) | `Erdos106.Conjecture` |
| Lower bound `f(k² + 1) ≥ k` (grid with one cell split in half) | `Erdos106.k_mem_totals` |
| Axis-parallel case, every packing of at most `k² + 1` squares has total ≤ `k` | `Erdos106.axis_total_le` |
| Hence `g(k² + 1) = k` exactly for axis-parallel squares | `Erdos106.axis_isGreatest` |
| Area bound, `∑ dᵢ² ≤ 1` in any orientation | `Erdos106.Packing.sum_sq_le_one` |
| Cauchy–Schwarz bound, `(∑ dᵢ)² ≤ n` | `Erdos106.Packing.total_sq_le` |
| `f(k²) = k` in any orientation | `Erdos106.isGreatest_sq` |
| The wall: #106 is equivalent to the upper bound alone | `Erdos106.conjecture_iff` |
| Best unconditional bound here for `k² + 1` squares, `√(k² + 1)` | `Erdos106.total_le_sqrt_succ` |

`conjecture_iff` says #106 holds exactly when no packing of `k² + 1` squares (any
orientation) has total above `k`. That upper bound is the open step.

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

## Replay

CI pins Lean v4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, compiles
every file with fatal warnings, rejects `sorry`, `admit`, `native_decide` and new
axioms, replays the library with `leanchecker --fresh`, and checks that eleven named
declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.

```
lake update && lake build SquarePacking && lake env lean SquarePacking/Audit.lean
```
