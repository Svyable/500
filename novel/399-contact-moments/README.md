# ProofAtlas 399 · Trifference and empty boxes

**Unconditional Lean bounds. The exponential rate remains open.**

For a set $C$ of ternary words of length $n$, every three distinct words
must take three distinct values in at least one coordinate. Write
$M=|C|$, $\mu=M(2/3)^n$, and let $T(n)$ be the largest possible $M$.
The code can be nonlinear.

[ProofAtlas, edition v36, rank 399](https://www.proofatlas.ai/open-problems/)
asks for the exact value of $\limsup_n \log_2(T(n))/n$.
[Is It Solved](https://isitsolved.com/open/IIS-O-1441) uses its earlier
rank 441. [Bishnoi et al.](https://doi.org/10.1109/TIT.2026.3665439)
also identify the classical problem as open. Reviewed 13 December 2026.
The [earlier finite study](../399-trifference-moment/) in this repository
concerns a separate question about small blocklengths.

## Exponential rate

[Matching frequency](Frequency.md) separates two questions. An infinite
linear construction has exact uniform four-coordinate projections,
relative distance above 48% and exponentially many simultaneous
matchings even under pinning. A specified edge very rarely sees a
second edge at a compatible mask. At the near-Elias scale we prove
stronger requirements, including exponentially many edge-disjoint
matchings through each word and a simultaneous avoidance theorem.
The full quantitative incompatibility is open.

[Simultaneous matchings](Matchings.md) gives a finite dichotomy, a
stronger reduction for a strict exponential improvement, and a count
of partially erased masks leaving exactly two words. The input to
[finite_dichotomy](Pinning.lean) is an arbitrary trifferent code.

[Both sides of the rate problem](TwoEnds.md) gives an unconditional
reduction to separated codes with nearly uniform four-coordinate
projections and large weighted degree near half distance. It also gives
an unconditional distance-constrained lower bound, a ceiling for the
tetracode product family and a conditional use of the margins in the
Bhandari–Khetan lower construction.

## Finite upper bounds

For a mask $q$, its binary box contains the words differing from $q$ at
every position. A hole is a mask with empty box. Let $Z$ count holes.
For a hole, $d_q$ counts directions $i$ for which two distinct codewords
each agree with $q$ exactly at $i$. Put

$$
A=\sum_{q\text{ hole}}d_q,\qquad
L=\sum_{q\text{ hole}}|d_q-4|^3,\qquad
\Delta=\frac{L}{2\cdot3^n}.
$$

[**stability**](Packing.lean) proves $16A+L\le64Z$ at every length.
The nine-word tetracode at length four has nine holes, each of degree four.
The empty code has $L=64Z$, so the coefficient of $L$ is sharp with the
other two coefficients fixed.

[**finite_bound**](Solution.lean) proves, at every length,

$$
(n-16)\mu^2+32\mu+\Delta
\le 32+2n\left((28/29)^n\mu^2+(29/30)^n\mu\right)
+256(15/16)^n\mu^2 .
$$

Three directly checkable consequences in the same file are

| Lean theorem | Range | Conclusion |
| --- | --- | --- |
| `half` | $n\ge100$ | $2M2^n < 3^n$ |
| `third_order` | $n\ge768$ | $(n-16)\mu^2+32\mu+\Delta\le32+1/n^2$ |
| `square_bound` | $n\ge768$ | $((n-16)\mu+16)^2\le32(n-8)+1/n$ |

The theorem `unrestricted` states the three-word predicate in full.
It gives $(n-16)\mu+16\le(n-4)t$ for any nonnegative rational $t$ with
$nt^2\ge32$, when $n\ge768$. All four results quantify over the code
itself. There are no external enumeration hypotheses.

### Interpretation on paper

Taking the upper root of `square_bound` and expanding gives

$$
T(n)(2/3)^n\le
\frac{4\sqrt 2}{\sqrt n}-\frac{16}{n}
+\frac{48\sqrt 2}{n^{3/2}}-\frac{256}{n^2}+O(n^{-5/2}).
$$

If a sequence of codes approaches $\sqrt n\mu=4\sqrt2$ in the limit,
then `third_order` forces $L/3^n\to0$. Since $Z\ge 3^n(1-\mu)$,
the fraction of holes with $d_q\ne4$ tends to zero. These limit
statements are written consequences of the finite Lean inequalities.
The estimates leave the exponential upper base at $3/2$. Even a smaller
constant at this same scale would leave the base unchanged.

## Prior work and the step added here

- [Bhandari and Khetan, arXiv:2611.33212v1, §3](https://arxiv.org/pdf/2611.33212v1)
  use six-word configurations around empty boxes to prove an upper bound
  with leading constant 8 at scale $(3/2)^n/\sqrt n$. Their lower base is
  1.162579.
- A [3 December Agentic Information Theory note](https://github.com/gokhanmergen/agentic-information-theory/blob/a23f0409429968c282919a89ebc9b1982f35cec7/attempts/list-decoding-zero-error-capacity/2026-12-03-codex-scheduled.md)
  gives the degree-three extension obstruction by local enumeration,
  $A\le4Z$, and the first two terms $4\sqrt2/\sqrt n-16/n$ with error
  $O(n^{-3/2})$. Credit for those ideas belongs to that note. Its local
  argument and counting claims are proved here from the code predicate.
- This development uses ordered triples of directions, keeps cubic
  deviation in the count and combines occupancy with the first moment
  **before** estimating projections. The resulting signed weight $k-4$
  yields the displayed finite error terms. No priority claim is made.

## Proof map

1. [Base](Base.lean) and [Geometry](Geometry.lean) group the six contacts
   of three directions into three different masks with identical outside
   coordinates. For fixed first and second directions, call two further
   directions twins when their contact pairs have the same two-coordinate
   projection.
2. [Conflict](Conflict.lean) proves that a twin at one mask prevents
   either of the other masks from having any fourth direction. The proof
   uses the actual trifference witnesses among six old and four additional
   contacts, including the case of a shared additional direction.
3. [Packing](Packing.lean) gives an ordered triple score 2 for a twin,
   −1 at degree three and 0 otherwise. Each positive score forces two
   different negative scores in its fiber. At degree $d\ge5$, fixing the
   first two directions leaves two projection types among $d-2$ directions.
   At most one direction is alone in its type. Thus total score at that
   mask is at least $2d(d-1)(d-3)$. The score at a hole is always at least
   $16(d-4)+|d-4|^3$. Summing gives stability.
4. [Census](Census.lean) lets $B_I$ count ordered distinct pairs agreeing
   on $I$. Double counting gives $\sum_I |I|B_I=2A$ and
   $\sum_I B_I=2(Z-3^n+M2^n)$. Subtracting four times the second identity
   from the first cancels $Z$ in the upper bound, leaving

   $$\sum_I (|I|-4)B_I+L/8\le8(3^n-M2^n).$$

5. [Projection](Projection.lean) uses $B_I\ge M^2/3^k-M$ for $k=|I|$
   and $0\le B_I\le M^2$. At $k\ge4$ the loss from using $M^2/3^k$
   is at most the smaller of $M$ and $M^2/3^k$ before weighting.
   Two geometric sequences with product $M^3/3^k$ bound that minimum
   by their arithmetic mean. For $k<4$, the separate allowance
   $64M^2/4^k$ handles the negative weight. Summing by the binomial
   identity gives [Solution](Solution.lean).

## Replay

Run `bash check.sh` here with elan and Python 3. Use `--offline` with a
populated dependency cache. The project pins Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The script builds with warnings
as errors, checks 140 axiom reports and replays all 38 local modules with
Lean's kernel checker. [Independent checks](replay.py) exercise all 512
subsets of the tetracode, a failing mutant, a degree-five example and the
rational tail estimates. They also check the box inversion, window,
inner-code distances, rational margins, isolated pairs, the five-cycle, both list costs, reflected pairs and the generator bounds.
The proof uses no output from that script.
