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

## Odd speeds and a sharp parity bound

For any odd P > Q > 0, every simultaneous distance r achieved by the
speeds Q, P−Q, P, P+Q satisfies

    (2P + Q)(1 − 4r) ≥ 1.

This is `Runner.oddUpper`. If Q ≡ 3 (mod 4) and gcd(P,Q) = 1,
`Runner.oddExact` attains equality. Writing m = (2P + Q − 1)/4,
the optimum is m/(4m+1). For example, speeds 3,2,5,8 give 3/13.
These values lie in the original spectrum. No priority claim is made.

To see the bound, fold as above. If x ≥ y then x lies between 2r
and 1/2, while y lies between r and 1/2−r. Consequently 4(Px ± Qy)
differs from 2P ± Q by at most (2P + Q)(1 − 4r). One choice of sign
gives a multiple of four, while the corner value is odd. The distance
is at least one. For y ≥ x use P ± 2Q and the smaller coefficient P + 2Q.
For attainment the same Bézout construction gives offsets 2d and −d
with (2P + Q)d = m.

## Replay

With Lean v4.35.0-rc2 and the pinned Mathlib manifest, run from this folder

    lake exe cache get
    lake env bash check.sh

Audit.lean restates the bound with explicit speed membership, tests two
instances and prints dependencies. The script checks the axiom lists,
replays Runner with leanchecker and demands rejection of 7/31.
