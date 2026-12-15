# Atlas 17 · A sharp cutoff for forcing pairs at distance two

[Threshold.lean](Threshold.lean) proves an exact extremal result about the [universal sequences](README.md) used in the prime tuple reduction. It leaves the twin prime conjecture open.

## Statement

Call a sequence $U_k$ a universal test if it has the following properties.

* For all sufficiently large $k$, it is an admissible $k$-set in $[1,\min(k^2,k\lfloor\log_2 k\rfloor^{e(k)})]$, where $e$ is any prescribed natural-valued function tending to infinity. Admissibility means omitting a class modulo each prime.
* For every target $P\subseteq\mathbb N$, arbitrarily accurate shifts of the sequence into $P$ at arbitrarily large sizes are equivalent to arbitrarily distant translates in $P$ of every finite admissible pattern. The forward hypothesis means that for every positive integer $d$ and lower bound $L$, there are $k\ge L$ and $x\ge0$ with fewer than $k/d$ points of $x+U_k$ outside $P$.

Fix integers $p\ge0$ and $q>0$. Is there a universal test such that for **every** target $P$, arbitrarily large sizes with a shift missing **strictly fewer** than $pk/q$ points imply arbitrarily distant pairs $z,z+2\in P$?

**[threshold_iff](Threshold.lean) gives the exact answer**

$$
\boxed{2p<q.}
$$

The sequence may depend on the fraction. The same sequence must work for all targets. No single universal test can handle all fractions below half, because the obstruction for each test has a strictly positive margin.

## Achievability

[boost](Universal.lean) allows any admissible $h$-point pattern $H$ to receive extra copies. At each level append $m|A|$ copies of $H$ to the old template $A$, aligning omitted residues using the Chinese remainder theorem. The combined template $J$ has $(mh+1)|A|$ points. Every marking that meets all translates of $H$ costs at least $m|A|$ points of $J$.

Pack $t=\lfloor k/|J|\rfloor$ whole templates, with $t\ge mh+1$, and trim the last partial block. Then every marking meeting every sufficiently late translate of $H$ costs at least

$$
\frac{m}{mh+2} k
$$

points on all sufficiently large tests. The extra unit in the denominator covers the incomplete block. The original template still gives every pattern in $[0,r)$ a deletion threshold of $k/(4(mh+1)8^r)$, preserving universality. For $H=\{0,2\}$ take $m=q$. The integer inequality $2p+1\le q$ implies $(2q+2)p\le q^2$.

## Why half fails

The argument in [Isolation.lean](Isolation.lean) and [Barrier.lean](Barrier.lean) only uses eventual admissibility, size and the defining equivalence for all targets. No assumptions on the internal construction of a candidate sequence are needed.

1. Pairs at distance two in any admissible set are disjoint. Three terms in a chain would cover all classes modulo 3.
2. A translate of $\{0,4,6,12\}$ forces its first point to be isolated. Adding the right neighbor at distance two fills all classes modulo 3. Adding the left neighbor fills all classes modulo 5. The four-point pattern itself is admissible.
3. Every universal test has a positive fraction of isolated points at all sufficiently large sizes. To see this, remove the isolated points and put the resulting sets in successive blocks separated by at least 13. The union cannot contain the four-point pattern arbitrarily far out. Universality therefore forbids arbitrarily accurate shifts into that union. In particular, the deleted fraction is bounded away from zero.
4. Now remove only the left endpoint of each pair from each original set. Separate these new blocks in the same way. The resulting single target contains **no** pair at distance two. If the number of isolated points was $s$, only $(k-s)/2$ deletions were required. The target therefore misses strictly less than half by a uniform positive margin for every sufficiently large size.

## What follows for primes

[prime_test](Threshold.lean) specializes the positive direction. For example, a suitable sequence would give infinitely many twin primes if at arbitrarily large sizes some shift hits primes on more than 51% of its offsets. The sequence is selected for a 49% missed fraction. No such prime shifts are established here. The negative direction constructs an artificial target and gives no upper bound for prime hits.

Run `bash check.sh` in this directory to check the Lean proofs and the accompanying finite certificates. The numerical certificate for Atlas 391 is independent of the threshold argument.
