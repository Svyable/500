# Erdős 327 via matchings on smooth prefixes

For fixed positive integer k let f_k(N) be the maximum size of a subset of
{1,…,N} containing no distinct x,y with x+y dividing kxy. Write α_k for
limsup f_k(N)/N. The computation and argument below give

| k | primes through | cutoff X | increments | weight numerator | upper bound before tail | upper bound with tail |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 821 | 240,000,000 | 18,242,752 | 649673437210784 | 0.729324 | 0.726660 |
| 2 | 307 | 100,000,000 | 4,168,122 | 560339047474259 | 0.727841 | 0.726486 |

Both prefix bounds alone are strictly below 0.73. All bounds round upward.
The exact extremal densities remain undetermined.

The original qualitative questions have separate answers. For all sufficiently
large N, f₁(N) ≥ (1/2+ε)N and f₂(N) ≥ cN for some fixed ε,c > 0.
See [Donald Della Pietra's Lean proof](https://github.com/donalddellapietra/erdos-327-proof/tree/a7201442f71af90a8e7b930f993c8eec69f685cf/lean),
building on Will Sawin's solution to the second part. The density workflow
rebuilds that commit and checks the precise statements in Density.lean.
Those results are prior work and independent of the upper estimates.

## Source and scope

[Problem 327](https://www.erdosproblems.com/327) and
[Yu Leon Liu, Upper Bounds for Erdős Problem #327 and Its k-Variant](https://leon2k2k2k.github.io/assets/pdf/erdos/erdos327.pdf),
Theorems 6 and 19. Liu reports 0.7769 and 0.7630. We use Liu's smooth–rough
decomposition, replacing prefix optimization with incremental bipartite
matchings and counting additional disjoint pairs above the cutoff.
This is an AI-assisted computational argument pending independent review.
No priority claim is made.

## Finite certificate

Fix the set P of primes through the chosen limit. Let S be the positive
integers with prime factors only in P, including 1. Let R be the positive
integers divisible by no prime in P. Put D = ∏_{p∈P}(1−1/p). By periodicity
R has density D, and every positive integer factors uniquely as ms with
m in R and s in S. Write S(n) for this smooth part s.

For each m, the set of s with ms selected avoids forbidden pairs. Indeed
if x+y divides kxy, then m(x+y) divides km²xy. Use only
s ≤ min(X,N/m). Make two copies of these s and join a left x to a right y
when x ≠ y and x+y divides kxy. Each matching edge requires an omitted
endpoint. An omitted integer can pay for at most two edges, once on each side.

The generator emits changes in nondecreasing order of threshold b ≤ X.
The checker starts with empty mutually inverse partial maps. Each row
chooses an orientation and installs edges in reverse augmenting-path order.
The new target must be free. If the source was matched, its old target
is freed first. This preserves the matching invariant. The checker verifies
every edge, both smoothness tests, both endpoints ≤ b, and a net gain of
one. No maximum matching or completeness assumption is required.

Stop just after all rows with b ≤ N/m. Thus the number of omissions for m
is at least half the number of such rows. Summing in the opposite order,
each row contributes for all m in R through N/b. Dividing by N and taking
the limit gives an omission density of at least

    D/2 · Σ_rows 1/b.

There are finitely many rows. The checker replaces each 1/b by
floor(10¹⁴/b)/10¹⁴. The table gives the sum of the floors.

## The part above X

The preceding count only uses integers with S(n) ≤ X. Here we use only
integers with S(n) > X.
Let d₃ be the density of t with S(t)>X/3, and d₅ the density of t with
3∤t and S(t)>X/5. Unique factorization and periodicity give

    d₃ = 1 − D Σ_{s∈S, s≤X/3} 1/s
    d₅ = 2/3 − D Σ_{s∈S, s≤X/5, 3∤s} 1/s.

For each j ≥ 0 take M=N/4ʲ and use (3t,6t) for the first set of t with
M/12 < t ≤ M/6. The endpoints lie in (M/4,M/2] and (M/2,M].
They are all distinct across t and j. The sum 9t divides the product 18t².
The number of pairs divided by N tends to d₃/9, by summing the geometric
series of interval lengths. For a lower bound it suffices to take a fixed
finite number of scales, let N grow, then let the number of scales grow.

Likewise take M=N/16ʲ and use (5t,20t) for the second set with
M/80 < t ≤ M/20. The endpoints lie in (M/16,M/4] and (M/4,M].
The sum 25t divides the product 100t². The geometric series gives d₅/25.
Neither endpoint is divisible by 3, so these pairs avoid all the first pairs.
In both families the smaller endpoint already has smooth part above X,
and the larger one is a multiple of it. Each pair forces one further
omission for either k. Hence

    α_k ≤ 1 − D/2 · Σ_rows 1/b − d₃/9 − d₅/25.

The tail calculation rounds reciprocals upward at denominator 10¹⁴ inside
the two subtracted density sums, so it rounds both savings downward.

## Replay and trust boundary

Run here with Python 3.10+ and g++ supporting C++17 on a 64-bit machine
with at least 12 GiB available. Use bash with pipefail to catch generator errors.

```bash
set -eo pipefail
g++ -std=c++17 -O3 -Wall -Wextra -Werror fast.cpp -o fast
./fast 821 1 240000000 32 | python3 large.py 821 1 240000000
./fast 307 2 100000000 32 | python3 large.py 307 2 100000000
```

The checker independently enumerates smooth numbers, verifies each update,
and tests both strict inequalities with exact fractions. CI also rejects a
repeated edge with an already occupied target. Generator estimates are unused.
For a smaller regression test run `bash replay.sh` at X = 5,000,000.

## Unconditional Lean results at a smaller cutoff

For each k and all sufficiently large N, every admissible A satisfies
1000000 |A| < p N. In particular α_k ≤ p / 1000000.

| k | primes through | X | increments | p | Lean declaration |
|---|---:|---:|---:|---:|---|
| 1 | 29 | 30000 | 2797 | 766139 | `SmoothTransfer.Run1.density` |
| 2 | 29 | 30000 | 2804 | 761770 | `SmoothTransfer.Run2.density` |

A matching edge can survive many consecutive updates. The generator in
`plan.py` records its lifetime and places the edge on entire subtrees of a
binary search tree. Each cut at b accounts for one increment. At T < b,
follow the left branch. All keys on the right are ≥ b. At T ≥ b, follow
the right branch and require enough edges for the whole left branch and
the cut itself. This works even for repeated thresholds.

`Plan.sound` proves that a successful check gives a matching of the
required size for **every** T. Two bit masks prevent either copy of any
vertex being used twice along a path. Every inserted edge is checked for
distinctness, threshold, divisibility and smoothness via divisibility by
the sixteenth power of the prime product. This last condition is sufficient,
so a mistaken smooth-number enumeration cannot certify an invalid edge.

Eight subtrees start from empty masks. Each restores the edges needed at
its lower endpoint. `Plan.combine` checks that the right subtree requires
exactly the previous count plus the size of the left subtree and the cut.
This splits kernel reduction into bounded pieces without trusting coverage.

The [workflow](../../.github/workflows/erdos327-plan.yml) generates Lean
terms, proves acceptance by kernel reduction and computes the totient by
multiplicativity. The weights use floor(10¹⁰/b). `Plan.bound` supplies the
matching hypothesis to `SmoothTransfer.eventual`. No tail estimate is
needed. `Control.lean` checks a valid pair, a duplicate endpoint and a
missing edge. The two larger computations above remain separate.

## Other checks

* Density.lean checks the prior qualitative answers.
* TwoFamilies.lean uses five scales of the 3-family and three of the
  5-family without any cutoff. It gives 1000|A| ≤ 863N + 12000 for either
  condition, since divisibility of xy implies divisibility of 2xy.
* Transfer.lean takes a matching for each prefix as a **hypothesis**.
  With Q the prime product (called D in the Lean file), U = 10¹⁴, W the
  weight numerator, and r the number of rows, its finite estimate is

      N W φ(Q) ≤ (2(N−|A|) + r φ(Q)) Q U.

  Dividing by 2NQU gives the stated prefix bound up to rφ(Q)/(2N).
  The theorem `SmoothTransfer.eventual` absorbs the rounding error and
  proves 1000000|A| < pN for every sufficiently large N under an explicit
  margin hypothesis, with p = 729324 or 727841 in the two applications.
  Only uniqueness of the rough part is needed for this estimate.

* CheckTotals.lean verifies the two integer margins and the final tail
  arithmetic for the displayed products and totals by kernel reduction.

The concrete streams, totient evaluation for the large products, and the
density argument for the tail savings remain outside Lean. The sub-0.73 estimates
are computer-assisted bounds, pending independent review.
