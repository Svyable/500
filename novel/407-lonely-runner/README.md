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
