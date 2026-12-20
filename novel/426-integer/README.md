# A quadratic obstruction for exact common periods

Write ω(m) for the number of distinct prime factors. Fix coprime positive m,N with ω(m),ω(N) ≥ 2. At P=mN there exists a family of floor(ω(m)²/4) distinct m-element subsets of ℤ such that every proper subfamily has a common translation complement of least period P, while the whole family has none of that least period. More generally one can use a×b when a,b are positive and a+b=ω(m). For N=m+1 every support size w≥2 occurs on an odd square. Thus no constant times ω(m) bounds these minimal obstructions.

## What the statement measures

[Helly.lean](Helly.lean) defines Works using unique representations on **all integers** and the exact period subgroup Pℤ. Minimal means deletion-critical. In the one-cell case the sole tile does tile ℤ, but cannot have a complement of this prescribed least period. The common shorter-period complement mℤ works for the entire family since each tile is a complete residue system modulo m. This distinction rules out interpreting the result as an obstruction to ordinary simultaneous tiling. There is no matching upper bound here.

## Proof

Split the prime powers of m into rows and columns, and N into coprime factors q,r>1. In CRT coordinates a tile is the graph of the two nonzero indicators at one row and one column. Deleting that cell permits the crossed graph sending each vertical coordinate into the opposite horizontal axis. The inverse tiling equation stabilizes after three iterations because the missing cell breaks the cycle. Multiplying a period by a CRT selector kills both vertical components and preserves the horizontal one. The two isolated spikes then detect the vertical components separately.

Conversely, coprime dilation with selector (1,0,0) gives a point of the complement over every vertical pair. A second selector with the prescribed vertical differences turns any forbidden pair into two representations of the same integer. Hence the complement is a graph satisfying every cell separation condition. The [three-corner argument](../426-rectangle/Rectangle.lean) makes one vertical direction redundant, giving the stronger period_drop dichotomy. Every common complement having period mqr already has period mq or mr. This loses a whole coprime block even when q or r is composite. Finally, coincident tiles would allow the deleted one to be restored, contradicting the obstruction.

## Origin and limits of the novelty check

The successor-period construction was already written in [Integer.md](../426-rectangle/Integer.md), with a [specific integer predecessor](../426-period-spectrum/Grid.lean). This development uses the existing [coprime dilation proof](../426-period-spectrum/Dilation.lean). The additional generality is that **any** coprime multiplier with at least two prime factors works. The proof does not use that N is close to m.

Compare [Kolountzakis on simultaneous tiling](https://eigen-space.org/ps/gatz.pdf), [Greenfeld and Tao on translational tilings](https://arxiv.org/abs/2010.03254), and [Łaba and Zakharov on the minimal period of integer tilings](https://arxiv.org/abs/2406.14824). The latter minimizes over tilings of one tile. Here a single complement must serve a family and its least period is fixed in advance. Searches for common complements, simultaneous integer tilings and Helly bounds did not identify this quantitative result. This is a limited literature check, with no priority claim or resolution of a broader tiling problem.

See [the workflow](../../.github/workflows/integer-helly.yml) for the pinned toolchain, compiler checks, kernel replay and axiom audit. Consult the check for the exact commit before treating any statement as verified.
