# ProofAtlas 399 · Separating trifferent codes

A ternary code is trifferent if any three different words take all three
symbols somewhere. Write $T(n)$ for the largest size of such a code and
$T_δ(n)$ for the largest size subject also to pairwise Hamming distances
strictly greater than $δ n$.

**Unconditional Lean reduction.** For every natural $s$ and
$n ≥ 16500 + 1500s$, [rate_transfer](Rate.lean) gives

$$
2^s T(n) ≤ (2^s+1) T_{1/30}(n).
$$

Thus the optimum with this distance restriction is within an exponentially
small relative error of the unrestricted optimum. The two limsup rates agree.
The finite inequality and the equivalence of all rational exponential upper
bounds are checked in Lean. Taking logarithms and limits is a written corollary.

**A second reduction for the upper bound.** A uniform exponential improvement
on the Elias base $3/2$ exists if and only if it exists for codes with all
pairwise distances strictly greater than $7n/50$. This is `beats_iff` in
[Rate.lean](Rate.lean). In fact every target base at least $5997/4000$
gives equivalent upper bounds up to a constant factor (`far_iff`).
Neither reduction establishes an improved base or determines the rate.

## Partial boxes and repeated rainbow sets

[The next reduction](Repetition.md) uses the 14% condition to force
exponentially many partners with repeated rainbow sets around every
surviving word. It proves an upper base of 1.49925 under a multiplicity
cap and gives a Lean counterexample to deriving that cap from distance alone.

## Many popular sets and a sharp one-pair formula

[The two-sided analysis](Diversity.md) bounds the number of exceptional
anchors by $257(1.49975)^n$ for **each prescribed block** of size
$\lfloor n/100\rfloor$, for $n\ge9000$. Every other anchor has at least
$2^{\lfloor n/8\rfloor}$ partners, each with more than
$2^{\lfloor n/900\rfloor}$ distinct frequently realized rainbow sets on
the block. The exact one-pair maximum is $\max(2,T(n-d))-1$ for any
prescribed nonempty rainbow set inside the $d$ disagreements. A separate
construction realizes all small sets simultaneously for one pair while
retaining distance above 14%.

## Closed families of triples

[The collective reduction](Network.md) forces a family in which every
word has exponentially many partners, every partner pair has exponentially
many rainbow sets, and every occurring triple admits exponentially many
replacements at **each** position with its exact rainbow set unchanged.
All counts are internal to the family. One large subcode supports such
families through each surviving word on almost every block.
[Uniform.lean](Uniform.lean) proves that a strict exponential improvement
on this class is equivalent to one for unrestricted codes.

## Fixed-label replacement

[The sharp replacement bound](Fixed.md) proves that three disjoint
sets of choices can remain invariant through arbitrarily many moves.
The construction meets the distance, label and replacement thresholds.
It misses the full partner threshold. [Branching.lean](Branching.lean)
quantifies how many starting triples a closed family needs if each
walk stays within a pool of bounded size.

## Shared anchors

[The shared-anchor construction and counting theorem](Shared.md)
give exponentially many distinct invariant pools at one label through
every word. A full closed family with minimal invariant pools would
need a substantially larger exponent. The counting proof partitions
the actual partners at a fixed label across distinct pools.

## What changes in the argument

[Mergen, Theorem 1 and Remark 1](https://www.gokhanmergen.com/agentic-information-theory/papers/trifferent-fourier-support-rank.pdf)
uses a multilinear polynomial over the field of three elements for pairs
with one fixed difference support. Two observations let us go further.

1. **The same moments serve many different supports.** Give each codeword
   $z$ a label $f(z)$ in the field. For a family of coordinate sets $D$,
   record one moment $\sum_z f(z)\prod_{i\in U}z_i$ per $U\in D$.
   For two different words $x,y$ with disagreement set $S$, form
   $P(z)=\prod_{i\in S}(z_i+x_i+y_i)$. It vanishes on every third word
   and is nonzero at both endpoints. If every subset of $S$ is in $D$,
   the moments determine $\sum_z f(z)P(z)$. Knowing the label at one
   endpoint now determines the other. If each word has such a partner
   among a set of anchors (or is itself an anchor), counting the possible
   label assignments gives $|C|≤\#\text{anchors}+|D|$.
2. **One exact support has degree at most two.** All neighbours of a
   given word agree with it off the support and avoid its symbol on the
   support. Three neighbours could never be separated.

Both arguments are in [Projection.lean](Projection.lean). Taking one
anchor per distinct word after erasing $w$ coordinates shows that at
most $2^w$ words are lost. A fiber of size $m≥1$ contributes at most
$m\min(2,m-1)≤3(m-1)$ ordered pairs of that exact support. Hence
the number of **unordered** pairs at distance $w>0$ is at most

$$
\tfrac32 {n\choose w} 2^w.
$$

This improves the $3^w$ per-support estimate in Remark 1 for growing $w$.
The previous special estimate at $w=2$ is stronger. At $w=1$ a ternary
line attains the factor $3/2$.

For the distance reduction, take an inclusion-maximal subcode with
minimum distance greater than $r$. Every omitted word is within distance
$r$ of some retained word. Use the retained words as anchors and take
all sets of size at most $r$ as $D$. The cost is at most

$$
\sum_{j=0}^r {n\choose j}.
$$

There is no factor $2^j$ here. This is the key gain from using all
supports together. The bound holds for every input code, without a
linearity or density assumption.

## From a finite loss to the rate

* [Lower.lean](Lower.lean) gives a self-contained version of the classical
  Körner–Marton construction. A nine-symbol inner alphabet fits in four
  ternary coordinates. A fixed triple of distinct indices fails to separate
  in one random column with probability $25/81$. Averaging and deleting
  the first index of every bad triple leaves at least half of $k≥6$ indices
  when $2k^2 25^m≤81^m$ and $4m≤n$. The remaining indices give distinct
  codewords since at least three survive.
* For $t=\lfloor n/60\rfloor$, the loss at $r=\lfloor n/30\rfloor$
  is at most $L=243\cdot81^{2t}$. The lower construction with $m=15t$
  and $k=4\cdot2^s L$ works for $t≥25(11+s)$. Expurgating it leaves
  at least $2^s L$ words. Compare this with the expurgated input and keep
  the larger code. For a small input this output need not be a subset.
* For $r=\lfloor7n/50\rfloor$ the loss is at most $(5997/4000)^n$.
  The integer check is $(50\cdot4000)^{50}≤5997^{50}7^7 43^{43}$.
  Thus any base below $3/2$ on the restricted class gives the larger
  of that base and $5997/4000$ on the full class.

## Binary-box wall: why pair counting cannot beat `3 / 2`

`BoxWall.lean` formalizes the binary-box mechanism and its exact limit.
The box of `x` is the set of points differing from `x` everywhere;
trifference says no point lies in three boxes (`box_no_triple`), each box
has `2 ^ n` points (`box_card`), and two boxes at distance `d` meet in
`2 ^ (n - d)` points (`box_inter_card`).  With `Z, S, D` counting points in
zero, one, or two boxes, `S + 2D = |C| 2 ^ n` and `Z + S + D = 3 ^ n`;
minimum distance `> r` bounds the overlap count by
`D ≤ |C| ^ 2 / 2 * 2 ^ (n - r)`.

That system does **not** force an exponential saving at `r = 7n / 50`:
`box_constraints_wall` exhibits the simultaneous solution
`M = (3 / 2) ^ n`, `Z = D = 3 ^ n / 2`, `S = 0`, valid whenever
`4 ^ n ≤ 3 ^ n * 2 ^ (n - r)`.  The underlying falsifier is the fractional
tiling: weight `2 ^ (-n)` on every word gives box incidence exactly `1`
at every point (`fractional_incidence`) with total weight `(3 / 2) ^ n`,
and its close-pair weight is exponentially negligible at relative
distance `7 / 50`.  Pair LP, exact-support cap, box moment, triple-type
LP, distance-kernel Gram PSD and Hölder entropy relaxations likewise
saturate at `3 / 2` on explicit pseudo-distributions (truncated binomial
pair distances; uniform triples with `c = 0` mass moved to `c = 2`).
So the `14%` distance guarantee must be spent on integrality /
full triple-correlation structure (third-order moments, contact
stability, full Schrijver SDP), not on binary-box pair counting.  The
exact saving inequality still needed is a uniform bound
`|C| ≤ β ^ n` for some `β < 3 / 2` on `7n / 50`-separated trifferent
codes; by `beats_iff` that is equivalent to beating `3 / 2` outright.
The rate remains open.

## Scope and verification

[ProofAtlas #399](https://www.proofatlas.ai/open-problems/) asks for the
exact exponential rate. [Agentic Information Theory](https://www.gokhanmergen.com/agentic-information-theory/problems/list-decoding-zero-error-capacity.html)
also records the open strict upper bound. [Bhandari and Khetan](https://arxiv.org/abs/2611.33212)
give a lower base of 1.162579 and a polynomial saving on the upper bound.
Their lower construction already has distance at least $9n/32$ at the
specified lengths. Here the comparison concerns the unknown optimum.
No external computation or asymptotic theorem is a proof dependency.
No priority claim is made.

Run `bash check.sh` with elan and Python 3. Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned. The script
compiles in a fresh directory with warnings as errors, checks 72 axiom
reports, runs leanchecker on each module and executes the small finite
controls. The tests are independent of the Lean proofs.
