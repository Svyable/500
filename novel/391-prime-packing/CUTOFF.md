# From finite deletion to universal tests

The question concerns forcing patterns in **arbitrary target sets**. Prime shifts are one application. No prime distribution conjecture is assumed or resolved here.

## Three equivalent ways to test a tolerance

Fix a finite set $H$ of natural numbers containing zero and at least one positive offset. Let $p,q$ be positive integers. Fix any natural-valued exponent schedule $e(k)$ tending to infinity. A universal test $U$ has both properties below.

* For all sufficiently large $k$, the set $U_k$ is admissible, has size $k$ and lies in $[1,\min(k^2,k\lfloor\log_2 k\rfloor^{e(k)})]$. Admissible means missing at least one residue class modulo every prime.
* For every target $P\subseteq\mathbb N$, arbitrarily accurate shifts of these tests into $P$ are equivalent to arbitrarily late occurrences of every finite admissible pattern in $P$. Arbitrarily accurate means that for every positive integer $b$ there are arbitrarily large $k$ and a shift $x\ge0$ with fewer than $k/b$ misses.

Call a tolerance $p/q$ **achievable for H** if some such test has the following additional property for every $P$. If for arbitrarily large $k$ some shift of $U_k$ misses $P$ on strictly fewer than $pk/q$ points, then $P$ contains arbitrarily late translates of $H$. The sequence can depend on the pattern and tolerance. It must be fixed before choosing the target.

Write $\tau_H(W)$ for the minimum number of deletions from $W$ that destroy all translates of $H$. For **fixed** $H$, [finite_iff](Transfer.lean) gives the exact criterion

$$
p/q\text{ achievable for }H
\iff \exists W\text{ finite admissible},\quad q\tau_H(W)>p|W|.
$$

If the spacing is allowed to vary, [dilation_iff](Dilation.lean) and [interval_iff](Density.lean) prove the equivalence of all three conditions.

1. There exists a positive integer $d$ such that $p/q$ is achievable for $dH$.
2. There exists a finite $W$ with $q\tau_H(W)>p|W|$. Admissibility is no longer required.
3. For every sufficiently large $n$, $q\tau_H([0,n))>pn$.

A single positive instance is a finite certificate. There is no asserted bound on the size needed to find one, and checking a finite list of failures alone does not establish impossibility.

## Mechanism

**Amplification.** Suppose $s=|W|$ and $v=\tau_H(W)$. The [weighted construction](Universal.lean) joins $m|A|$ translated copies of $W$ to the old universal template $A$ by aligning omitted residues. This preserves a positive fraction for every other fixed admissible pattern. After packing into the short interval and accounting for the last incomplete copy, the tolerance is $mv/(ms+2)$. Taking $m=2p+1$ suffices when $qv>ps$.

**Strictness.** The reverse implication is sensitive to equality. [Shield.lean](Shield.lean) builds an admissible pattern that forces an isolated point in any admissible set containing a translate of it. Starting with two widely separated offsets, reserve a different prime for each forbidden neighbor of the second point. Fill all other classes at that prime. Adding the forbidden neighbor would occupy every class. A separated union of tests avoiding the pattern would contradict universality, so all sufficiently large tests contain such a point.

Remove that point from each test, using isolation radius $\max H$. If no strict witness exists, the remaining $k-1$ points can be made free of $H$ at cost at most $p(k-1)/q$. Restoring the isolated point creates no copy. Concatenate the resulting sets with gaps larger than $\max H$. The resulting single target has no translate of $H$ and beats the tolerance strictly at every sufficiently large size.

**Dilation and averaging.** Scaling $W$ by $|W|!$ makes it admissible. Conversely, separate residue classes modulo $d$ into disjoint intervals and divide the offsets within each class by $d$. Every old copy of $dH$ maps to a copy of $H$. Finally, slide a finite witness through a long interval. Each deleted point pays for at most $s$ translates. [uniform_margin](Density.lean) gives a margin of at least $1/(2qs)$ above $p/q$ for the deletion fraction in every sufficiently long interval.

## Consequences

| Family | Achievable exactly when | Lean theorem |
|---|---|---|
| Every fixed positive even gap $d$, pattern $\{0,d\}$ | $2p<q$ | [gap_iff](Spectrum.lean) |
| Admissible $h$-point pattern whose every translate meets all $h$ colors of a fixed coloring | $hp<q$ | [rainbow_iff](Spectrum.lean) |
| $\{0,d,3d\}$ with a positive spacing chosen for the tolerance | $5p<2q$ | [two_fifths_iff](Fifths.lean) |

For pairs the coloring is $\lfloor x/d\rfloor\bmod 2$. The theorem allows gaps divisible by three, where pairs can overlap. [gap_prime](Spectrum.lean) specializes the implication to primes. It neither supplies the good shifts nor requires the primes in the pair to be consecutive.

For the asymmetric triple, delete two consecutive colors modulo five in the quotient coordinate. Every shifted triple meets the deletion, and each point is deleted in two of the five choices. Conversely, consider a strip of $n$ equally spaced points. If the first two sites cost at least one deletion, discard those two. Otherwise the first five sites cost at least two by the constraints beginning at sites zero and one. [strip_bound](Strip.lean) proves $5\tau\ge2n-6$. Taking $n=6q+1$ and spacing $n!$ proves the positive direction. For a smaller concrete certificate, [asymmetric](Asymmetric.lean) uses eleven multiples of 2310 to force $\{0,2310,6930\}$ at every tolerance below $4/11$. The two-fifths statement allows $d$ to vary.

## Context and replay

The classical covering constant for $\{0,1,3\}$ already follows from [Frankl, Kupavskii and Sagdeev, Theorem 1](https://arxiv.org/pdf/2203.03873) with parameters 1 and 2. This development proves the finite inequalities directly in Lean and transfers them to universal tests. No claim of priority is made. The interval theorem uses natural numbers and explicit inequalities, with no reliance on an imported asymptotic density result.

Run `bash check.sh` here for the pinned build, standard-axiom checks and two kernel replays.
