# Prime windows and the exact cost of prescribing gaps

All seven ProofAtlas ranks below remain open here. This directory proves
finite theorems and implications in Lean 4.36.0. No prime distribution
hypothesis is assumed for the completion, packing or separation results.

## A larger admissible pattern

[Window capacities and near hits](FRONTIER.md) gives a general interval
min–max theorem and a 12,173-offset admissible pattern inside a 12,464-point set.
The strongest deletion rate here is 229/12,173. The same rate applies to actual misses under
#391. The note separates the formal phase restriction through 97 from a
written counting argument with integer checks through 599.

## Sharp packing for the 447 offsets

Write H for the 447-element admissible set in [1,3159] reproduced in
[Window.lean](Window.lean). Admissibility means missing at least one
residue modulo each prime. For every k and cutoff N, the largest number
of distinct translates of H with starts above N that fit inside a single
admissible k-element set is exactly

    floor(k / 447).

[Window.packing_iff](Rigid.lean) quantifies over all finite ambient sets.
For the lower bound, choose a step W greater than N and the span of H,
divisible by every prime up to k. The copies preserve admissibility and
extra offsets can be added by CRT. For the upper bound, each of 36 primes
has exactly one missing class in H. Every copy has to miss the same class
as the ambient set at each such prime. Thus any two starts agree modulo

    P = 264223627364521452551144665505940260576702745525641127244470.

Since P exceeds 3158, intersecting translates are identical. This limits
the strategy of overlapping translates of this fixed H. It leaves open
other dense patterns and joint constraints, studied in [the sequel](FRONTIER.md).

In addition, every x ≥ 0 with x+H entirely prime satisfies x mod P = B, where

    B = 226869188698870760778384337119124029399468630472000601300260.

The first representative fails because 139 divides B+9. Hence x ≥ B+P.
This excludes small starts for this specific pattern only. It gives no
lower bound for other counterexamples to #391. See `progression` and
`first_exclusion` in [Rigid.lean](Rigid.lean).

## What one successful test would buy

Let D(A,x) count offsets a in A with x+a nonprime. For every N and k,
[Window.many_windows](Atlas.lean) constructs one admissible k-set A
and W > N such that for **every** x ≥ 0,

    floor(k/447) ≤ D(A,x) + number of violating starts among
                           x+W, x+2W, ..., x+floor(k/447) W.

A violating start z means π(z+3159) > π(z)+π(3159). Each failed
window costs a distinct nonprime test. Taking N ≥ 1 respects the
lower cutoff of #391. In particular, a shift with fewer than m misses
for the constructed 447m-set suffices. Existence of that shift remains
unproved. The width stays fixed, so this does not establish failures
with both arguments tending to infinity.

Conversely `beats_iff` shows that whenever y ≤ x, a violation at (x,y)
is equivalent to the existence of an admissible subset of [1,y] of
size greater than π(y) whose translate by x is entirely prime. The
small-prime step uses x ≥ y. The universal statement is symmetric, so
pairs can be put in this order.

## General results

* [Completion.lean](Completion.lean) proves `completion_iff`. Start with
  an admissible H, a finite set of primes P, and a missing class r(p)
  for each p in P. For every other class a choose an arbitrary natural
  quota q(p,a). The minimum number of additional offsets is the maximum
  over p in P of the sum over a ≠ r(p) of
  max(0, q(p,a) − number of elements of H congruent to a modulo p).
  The empty maximum is zero. Every larger budget also works, with all
  new offsets above any prescribed cutoff. Necessity counts classes.
  For sufficiency, each insertion pays one outstanding deficit at
  every active prime by CRT. The proof preserves a missing class at
  every other prime up to the new cardinality as well.
* [Patterns.lean](Patterns.lean) uses quota b+1 so that even b failed
  tests force each reserved class to contain the negative shift.
  `mask` assigns distinct large primes to the requested nonprime
  positions. `exact_iff_tuples` allows any finite disjoint set of
  nonprime positions in the qualitative prime tuple conjecture.
* `nearFull_iff_tuples` gives an equivalent condition. For every d and
  lower size bound N, there is some k ≥ N, k > 0, such that **every**
  admissible k-set A has **some** x ≥ 0 with d D(A,x) < k. The choice
  of k is allowed to be sparse. If a fixed admissible H eventually
  fails, `transfer` builds an obstruction at **every** size k with
  at least floor(k/|H|) misses at each x. This is a worst-case result.
  An average over A would not suffice.

## Scope by rank

The [ProofAtlas v36 status-4 edition](https://www.proofatlas.ai/data/open-problems/top500-v36-status-4.json)
fixes these ranks. The labels in the repository are unchanged.

| Rank | Formal scope | Remaining question |
|---|---|---|
| 15 | Qualitative prime tuples iff NearFull iff ExactPatterns | Even qualitative existence remains open. The ranked asymptotic and singular series are stronger and are outside this module. |
| 17 | `twin_pin` identifies the board's original definition with PrimePairs 2 | Unbounded prime pairs at gap 2 |
| 43 | Dickson with positive slopes and integer intercepts implies Tuples and SophieGermain | Simultaneous primality of the forms |
| 86 | Tuples implies Polignac with every intervening position excluded | Unconditional existence for every even gap |
| 391 | Exact window reduction, sharp translation packing and fixed-width conditional failures | A genuine prime-rich window or a universal upper bound |
| 428 | The pair n and 2n+1 is locally admissible in the Dickson formulation | Infinitely many Sophie Germain primes |
| 464 | Polignac implies PrimePairs 4 | Unbounded prime pairs at gap 4 |

## Provenance and replay

The incompatibility of the Hardy–Littlewood conjectures is classical
[Hensley and Richards (1974)](https://doi.org/10.4064/aa-25-4-375-391).
The 447-point scale is due to Engelsma, as recorded by
[Sutherland](https://math.mit.edu/~drew/PrimeGaps.pdf).
The specific numerical sieve is equation (4) in the
[27 July 2026 report on Erdős 855](https://www.erdosproblemaday.com/report/855).
Only numerical data are used. No external proof code was copied. No
priority claim is made for the new formal statements.

Run `bash check.sh` here. The clean build uses the pinned Mathlib
revision, warnings as errors, the original board file, 64 named axiom
checks, kernel replay, and an export for Lean4Lean. Python regenerates
the data and tests mutations under normal and optimized execution.
Lean checks the 447 offsets, their admissibility and π(3159) ≤ 446
directly. It also checks the 12,464 offsets and π(130951) ≤ 12239.
The shorter pattern gives π(127573) ≤ 11944.
The independent Python sieve checks all three equalities. No Comparator
verdict or resolution of a ranked problem is claimed.
