# Lonely Runner · ProofAtlas 407

[Atlas statement](https://www.proofatlas.ai/open-problems/) at rank 407 in the
December 19 edition. For every n ≥ 1 and n distinct positive integer speeds,
one real time must put every position at distance at least 1/(n+1) from
every integer. This folder covers a four-speed family. The general problem
remains open here.

## Theorem and counterexample

Take natural s,k with q = 8k > 0, p = 4s+3 > q and gcd(p,q) = 1.
The speeds q, p−q, p, p+q are positive and distinct since p is odd.
For these speeds `Runner.family` proves that the maximum over real time
of the minimum distance to an integer is exactly

    d = (2(s+k)+1)/(8(s+k)+6).

`Runner.familyCounterexamples` proves d > 1/5 and rules out both alternatives
of Kravitz's original spectrum conjecture. In fact d < 1/4 and equality
with m/(4m+1) forces 2m = 2(s+k)+1. For q = 16, p = 19 the speeds
are 16,3,19,35 and the maximum is 13/54.

Credit for the original disproof and the q = 8 family belongs to
[Ho Tin Fan and Alec Sun, Theorem 5](https://doi.org/10.37236/13840).
`Runner.fanSun` recovers their formula, `Runner.atlasFamily` gives the
Atlas threshold there and `Runner.counterexample` gives 7/30 for 8,3,11,19.
The variable-step extension makes no priority claim. All these examples
fit the amended conjecture with denominator correction 2.

## Proof

Fold qt and pt about their nearest integers to distances x,y in [0,1/2].
If all four distances exceed d, then x,y and |x−y| exceed d, since both
crossed signs occur among the speeds. One of px+qy and px−qy is an integer.
Writing w = 2k−qd, we have 0 < w < 1/4 and pd = s+1/2+w/2.
The open unit intervals below give the contradiction. Each entry is the
left endpoint of the interval containing the column expression.

| Order | px+qy | px−qy |
| --- | --- | --- |
| x < y | s+4k | s−4k |
| y ≤ x | 2s+1+2k | 2s+1−2k |

For attainment put m = (2p+q)d = 2(s+k)+1. Choose integers a,b with
qb−pa = m by Bézout. At t = (a+2d)/q we have qt = a+2d and pt = b−d.
The four offsets from integers are 2d, −3d, −d, d, all safe since 4d ≤ 1.

## Replay

With Lean v4.35.0-rc2 and the pinned Mathlib manifest, run from this folder

    lake exe cache get
    lake env bash check.sh

Audit.lean restates the bound with explicit speed membership, tests two
instances and prints dependencies. The script checks the axiom lists,
replays Runner with leanchecker and demands rejection of 7/31.

## Exact inverse spectrum for odd parameters

Fix an odd centre p. Allow odd steps 0 < q < p coprime to p. Write D(q)
for the largest simultaneous distance from the integers at speeds
q, p−q, p, p+q. These speeds are distinct since p cannot equal 2q.

**Two steps at most.** For q < r in this domain, `Runner.oddCollision` gives

    D(q) = D(r)  iff  p ≡ 3 (mod 4), r ≡ 1 (mod 4), q = |2r−p|.

The largest step determines its only possible partner. Thus no three
steps tie (`noThree`). At p = 7, both 3 and 5 give 4/17 (`sharpTwo`).

**Evaluation.** Take the largest L among 2p+q, p+2q, 2p−q congruent
to 1 modulo 4. Then D(q) = floor(L/4)/L (`oddSpectrum`). Write d for
this quotient. Bézout lifts the respective phase pairs (2d,−d),
(d,−2d), (2d,d) to a common real time since p times the first phase
minus q times the second is an integer.

For the upper bound fold qt and pt to x,y in [0,1/2]. Beating d forces
x,y,|x−y| > d and an integer z = px ± qy. Set e = 1−4d = 1/L.
At the limiting corner (1/2,1/4) or (1/4,1/2), write c for four
times the corresponding signed expression. The open bounds are

| Order and sign | c | Lower bound for 4z−c | Upper bound |
|---|---|---|---|
| x > y, + | 2p+q | −(2p+q)e | qe |
| x > y, − | 2p−q | −(2p−q)e | qe |
| x < y, + | p+2q | −(p+2q)e | pe |
| x < y, − | p−2q | −pe | pe |

They follow by linear optimization on the two triangles. Since
L ≥ 2p−q > p, all four differences lie strictly between −3 and 1.
The only possible odd difference is −1, requiring c ≡ 1 modulo 4.
In that case the lower bound is at least −1 by maximality, impossible.
Recovering L from d and comparing the three branches gives the inverse law.

For prior work see Yi et al., [Barely lonely runners](https://arxiv.org/abs/2610.40694),
whose four-speed classification includes this family with x = p−q and
y = q. We make no priority claim. The inverse statement concerns steps
at one fixed centre within the specified primitive odd family only.

## Three speeds x, y, x+y: exact value for every coprime pair

`Triple.lean` evaluates the maximal loneliness of the speeds x, y, x+y for
**all** coprime positive integers x, y, with no parity or size condition.
Write E(x,y) for the largest d such that some real t keeps xt, yt and (x+y)t
at distance at least d from every integer.

**Theorem (`Runner.Triple.sumSpectrum`).**

* If x ≡ y ≢ 0 (mod 3), then E(x,y) = 1/3.
* Otherwise exactly one of x+2y, 2x+y is ≡ 1 (mod 3). Call it L. Then
  E(x,y) = floor(L/3)/L = (L−1)/(3L).

For example E(3,5) = 4/13, E(1,2) = 1/4, E(4,7) = 1/3 and E(9,5) = 6/19.
`Runner.Triple.exactL` proves the second case whenever x+2y = 3k+1, and
`Runner.Triple.upperThird` proves that no time beats 1/3 for any real speeds
x, y, x+y.

**Upper bound.** Take the phases α, β of xt and yt in [0,1). Beating d puts
α, β and α+β mod 1 strictly inside (d, 1−d). The reflection α, β ↦ 1−α, 1−β
reduces to α+β < 1−d. The integer z = yα − xβ then satisfies, with d = k/L,

    (2x+y)d − x < z < y − (x+2y)d = y − k,

and (2x+y)d − x − (y−k−1) = y/L > 0. So z lies strictly between y−k−1 and
y−k, which is impossible.

**Attainment.** The vertex (α, β) = (1−2d, d) has y α − x β = y − k, an
integer. Bézout lifts it to a real time t with distances 1−2d, d, d, all at
least d since d ≤ 1/3. For the 1/3 case take t = 1/3.

**Replay.** `check.sh` now also builds `Triple.lean` warning-fatal, runs
`TripleAudit.lean` (an independent restatement over every speed and every
integer lift, four numeric instances, five axiom lines), replays `Triple`
with leanchecker, and requires Lean to reject the wrong value 8/25 for the
speeds 9, 5, 14. The instances agree with an exact rational search over all
coprime pairs up to 44.

**Credit.** Two-speed folding and Bézout lifting are classical. Kravitz,
[Barely lonely runners and very lonely runners](https://arxiv.org/abs/1912.06034),
introduced the spectrum question. Yi et al.,
[Barely lonely runners](https://arxiv.org/abs/2610.40694), show that a
primitive triple with loneliness below 1/3 has the shape {a, b, a+b} or
{a, b, 2b}, and that the values below 1/3 are s/(3s+1). We found no closed
formula for the whole x, y, x+y family there and make no priority claim.

## Four speeds y, x, x+y, x+2y: exact value for every coprime pair

`Quad.lean` removes the parity condition of `oddSpectrum`. Write Q = y and
P = x+y, so the speeds are Q, P−Q, P, P+Q. Call L a *seam* when L is one of
2P+Q, P+2Q, 2P−Q and L ≡ 1 or 2 (mod 4).

**Theorem (`Runner.Quad.fourSpectrum`).** For coprime 0 < Q < P:

* if no speed is divisible by 4, the exact loneliness is 1/4
  (`quarterExact`);
* otherwise a seam exists (`bestSeam`), and the exact loneliness is
  floor(L/4)/L for the seam L with the smallest ratio (L mod 4)/L
  (`seamExact`). That seam gives the largest value 1/4 − (L mod 4)/(4L).

When one of x, y is even, a seam can be ≡ 2 (mod 4) and win. For example
x = 3, y = 4 has seams 18 and 10, and the value is 4/18 = 2/9. The new
cases also include E = 3/13 for x = 7, y = 4 (seam 26) and for x = 1,
y = 4 (seam 13 beats 14).

**Upper bound.** The folding and the corner table above are unchanged, now
with e = 1−4d = r/L and r = L mod 4 ∈ {1, 2}. Multiplying by L, the integer
N = 4z − c satisfies the table's bounds times L. Since L > P and c < 3P,
N lies in −5..1. For each value of N, the congruence N ≡ −c (mod 4), the
choice of L and the hypothesis that some speed is divisible by 4 contradict
each other in plain integer arithmetic (`omega`), using only that P and Q
are not both even.

**Attainment.** The Bézout lifts of `oddExact` work verbatim: they use only
L d = floor(L/4) and d < 1/4. With no speed divisible by 4, t = 1/4 puts
every speed at distance exactly 1/4, and two folded phases both above 1/4
cannot differ by more than 1/4.

**Replay.** `check.sh` builds `Quad.lean` warning-fatal, runs
`QuadAudit.lean` (a restatement over the speeds y, x, x+y, x+2y and every
integer lift for all coprime pairs, five numeric instances, five axiom
lines), replays `Quad` with leanchecker, and requires Lean to refuse the
non-best seam 10 for x = 3, y = 4. The formula agrees with an exact rational
search over all coprime pairs up to 39, and the integer step was checked
separately for all P < 300.

**Credit.** Yi et al., [Barely lonely runners](https://arxiv.org/abs/2610.40694),
Theorem 1.1, classify four speeds with loneliness below 1/4 and identify this
family; Fan and Sun treat the odd case. We found no closed formula for the
whole family there and make no priority claim.
