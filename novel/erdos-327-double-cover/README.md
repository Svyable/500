# Erdős 327 via matchings on smooth prefixes

For fixed positive integer k let f_k(N) be the maximum size of a subset of
{1,…,N} containing no distinct x,y with x+y dividing kxy. Write α_k for
limsup f_k(N)/N. The computation and argument below give

| k | primes through | cutoff X | increments | weight numerator | upper bound before tail | upper bound with tail |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 149 | 2,400,000 | 188772 | 466680459026753 | 0.741884 | 0.739175 |
| 2 | 97 | 2,400,000 | 120350 | 433030308375390 | 0.739495 | 0.737865 |

All displayed bounds round upward. These are upper estimates only. They
do not decide whether α₁ exceeds 1/2 or whether α₂ is positive.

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

An integer not used anywhere in the preceding count has S(n)>X if it lies
outside every truncated fiber. We count only such integers below.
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

Run `bash replay.sh` here with Python 3.10+ and g++ supporting C++17.
This regenerates the paths and verifies the two integer totals and strict
rational bounds. A malformed self-loop must fail. The generator's decimal
progress estimates are unused. The independently written Python checker
uses integer arithmetic and fractions. It refuses disabled assertions.

Run `lean -DwarningAsError=true Matching.lean` with Lean 4.19.0.
The scaling and double-cover inequalities are proved in Lean. The stream
checker, its link to the permutation hypotheses, periodic counts and
limsup passage are outside Lean. This is not an end-to-end Lean proof.
