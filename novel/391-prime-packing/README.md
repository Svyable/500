# Atlas 391 · Prime tuples in short intervals

Two unconditional results change the reductions in [prime patterns](../015-prime-patterns/).

* The qualitative prime tuple conjecture is equivalent to a test on short intervals. The tested shift can be zero. The interval can be as short as $k$ times a power of $\lfloor\log_2 k\rfloor$ whose exponent grows arbitrarily slowly.
* A set of 43,725 admissible offsets fits in $[1,515619]$, with a surplus of at least 1,018 over the prime count. A **conditional** consequence is that one fixed tolerance, a missed fraction of at most $1/43$, would force arbitrarily many disjoint violations of #391 by at least two primes each.

No shift witnessing such a violation is supplied. Both prime subadditivity and the qualitative prime tuple conjecture remain unresolved here.

## How small can the test be?

Write $D(A,x)$ for the number of $a\in A$ for which $x+a$ is nonprime. An admissible set misses a residue class modulo every prime. The qualitative conjecture asks for arbitrarily large simultaneous prime shifts of each finite admissible set of natural numbers. It makes no assertion about their asymptotic count.

Fix a nonnegative integer function $e(k)$ tending to infinity, however slowly. Put $t=\lfloor\log_2 k\rfloor$. [Selection.slow_iff_tuples](Square.lean) proves that the conjecture is equivalent to the following assertion.

> For every positive integer $d$ there are arbitrarily large positive sizes $k$ such that **every** admissible $k$-element subset $A$ of $[1,\min(k^2,k t^{e(k)})]$ admits some $x\ge 0$ with $dD(A,x)<k$.

The size may depend on the accuracy. The shift may depend on the set. There is no requirement that the shift be large. The formal definition also includes the automatic case $d=0$.

[Selection.narrow_iff_tuples](Square.lean) allows the exponent to depend on $d$ instead. It suffices that for every $b$ some $d\ge b$ has $e(d)\ge b$. Each fixed accuracy then uses a fixed exponent. [Selection.square_iff_tuples](Square.lean) gives the simpler $k^2$ version. No single fixed exponent for all accuracies is proved sufficient.

### Proof of the difficult direction

Suppose an admissible $h$-tuple $H$, with $h>0$, has no simultaneous prime shift from $N$ onwards. For **every** sufficiently large $k$, [small_transfer](Square.lean) builds an admissible $k$-set in

$$
(N,\min(k^2,k t^{2h+1})]
$$

with $D(A,x)\ge\lfloor k/h\rfloor$ at **every** shift. The construction first adds one to each offset, so even an original zero offset is allowed. Taking $d\ge 2h$ and $k\ge h$ contradicts the proposed test once the box contains this obstruction. The reverse direction uses an exact hit.

Here is why the construction fits. For a positive pattern in $[1,w]$ let $\nu_H(p)$ count its occupied classes and set

$$
R_H(k)=\prod_{p\le k,\ p\text{ prime}}\frac{p}{p-\nu_H(p)},\qquad m=\lfloor k/h\rfloor.
$$

1. [select](Selection.lean) chooses a single omitted class at each modulus. For any finite candidate set $S$ with occupied sets $R(i,p)$, the survivors $T$ satisfy $|T|\prod_p p\ge \sum_{i\in S}\prod_p(p-|R(i,p)|)$. At each step one maximizes the total remaining weight. The moduli need only be positive.
2. [pack](Blocks.lean) takes $\lfloor mR_H(k)\rfloor+1$ grid positions with starts $N+iw$. At least $m+1$ copies survive. Keep $m$ whole copies and just enough of one more to reach size $k$. Larger primes are automatic after trimming. The width is at most $w(\lfloor mR_H(k)\rfloor+1)$. The disjoint copies charge their misses at the same shift.
3. [polylog](Growth.lean) bounds $R_H(k)$ by $B_H\binom{t}{2h}$ for $t\ge 2h$, where $B_H$ is the product of primes through $2^{2h+1}$. The product of the primes in $(2^r,2^{r+1}]$ divides the central binomial coefficient of order $2^{r+1}$. Thus their count times $r$ is at most $2^{r+1}$. A union bound on the lost residue choices gives a factor at most $r/(r-2h)$ for $r>2h$. The factors telescope.
4. [fits_binomial, fits_square and fits_log](Square.lean) absorb the constants. With $C=w B_H+N+w$ and $t\ge 2h+C(2h+1)$, the right endpoint is at most $kC\binom{t}{2h}$. This is a uniform asymptotic argument for a fixed pattern. The explicit cutoffs are extremely large.

## A fixed tolerance for #391

Here #391 asks whether $\pi(z+w)\le\pi(z)+\pi(w)$ for all integers $z,w\ge2$. The width $w=515619$ stays fixed throughout. This argument does not yield both variables arbitrarily large.

| Pattern in this repository | Width | Offsets | Prime count | Surplus fraction |
|---|---:|---:|---:|---:|
| [Original](../015-prime-patterns/Window.lean) | 3,159 | 447 | 446 | 0.224% |
| [Interior](../015-prime-patterns/FRONTIER.md) | 127,573 | 12,173 | 11,944 | 1.881% |
| [Summit](Summit.lean) | 515,619 | 43,725 | 42,707 | 2.328% |

The last rate improves on the preceding one by 23.76% relatively. This compares these certificates only. Lean proves the prime count upper bound needed here. Independent sieving gives equality.

[Summit.one_shift](Endgame.lean) shows that **42,708 prime hits** on this pattern at a common shift $x\ge2$ would already disprove #391. There is a second route that allows a fixed proportion of misses and forces more than one violation.

Put $F(k)=\min(k^2,k t^{87451})$ and $m=\lfloor k/43725\rfloor$. For each cutoff $N$ and every sufficiently large $k$, [Summit.square_tradeoff](Endgame.lean) gives an admissible $k$-set in $(N,F(k)]$ and $m$ chosen grid positions. For any $x\ge0$, count as rich each of those positions with $z=x+N+iw$ and

$$
\pi(z+w)\ge\pi(z)+\pi(w)+2.
$$

If $r$ is the number of rich positions, then **unconditionally**

$$
D(A,x)+1017r\ge 1017m.
$$

A position that fails this inequality for the prime count can supply at most 42,708 prime hits. Its copy costs at least 1,017 misses. This is where the second prime comes from.

**Open assumption [Test43](Rich.lean).** For arbitrarily large sizes $k$, every admissible $k$-set in $[1,F(k)]$ admits a shift with $43D(A,x)\le k$.

Since $43\cdot1017=43731$, [frequent](Rich.lean) gives, under that assumption, arbitrarily large $k$ with

$$
43731r \ge 6m-(k\bmod 43725).
$$

The windows $(z,z+w]$ are disjoint because different indices differ by at least one. Their starts lie between $x+N$ and $x+F(k)$. Thus [dichotomy](Endgame.lean) gives an unconditional alternative. Either arbitrarily many such windows occur beyond every cutoff, or every sufficiently large size has an admissible set in the restricted box forcing **more** than $k/43$ misses at every shift. The alternatives need not be exclusive.

## Certificate and independent checks

The search began with 524,288 positions, reserving a common central residue for small primes, then repeatedly choosing a least occupied omitted class for each remaining prime. Endpoint trimming and translation put the first offset at 1. The search was heuristic. Replay uses the resulting integer bitmap directly.

* [PrimeMask.lean](PrimeMask.lean) and [Summit.lean](Summit.lean) certify the admissibility, size, support and prime count bound. [Summit.loss](Endgame.lean) proves that for every $k$ there is an admissible $k$-set requiring at least $1018\lfloor k/43725\rfloor$ deletions under the [interval capacities](../015-prime-patterns/FRONTIER.md).
* [verify.py](verify.py) reads the Lean numeral, sieves the primes, checks all 4,555 omitted classes through 43,725 and rejects two corrupted omission certificates.
* [thinning.cpp](thinning.cpp) checks every endpoint pair for this pattern and verifies the retained 42,707 points against every interval with capacity $\max(1,\pi(\text{width}))$. Shortening a nonempty interval to its extreme points can only reduce capacity. The exact optimum of 1,018 deletions and the absence of any better interior surplus fraction use this **computational** check. Lean proves the lower bound.

Run `bash check.sh` here with elan, Python 3 and a C++17 compiler. It uses the sibling project's pinned Lean 4.36.0 and Mathlib revision, rebuilds the modules in a temporary directory with warnings as errors, checks the 38 [audit entries](Audit.lean), replays the modules and runs both Lean's checker and Lean4Lean on the exported proof dependencies.
