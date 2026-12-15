# Atlas 426 · Which least periods can a family of tiles share?

A finite set $A$ of integers tiles with $C\subseteq\mathbb Z$ if every
integer is a sum $a+c$ in exactly one way. The complement $C$ can be infinite.
Here a fundamental period $P$ is positive and the set of all periods is
exactly $P\mathbb Z$.

## The answer

Let $\mathcal D$ be any family of finite signed integer sets containing
one member $A$ of cardinality $p^k$, with $p$ prime and $k\ge1$.
Write $S(B)$ for the set of valuations $v_p(b-b')$ of nonzero differences
from $B$. Put $S=S(A)$ and $n=\max S$.

[Anchor.lean](Anchor.lean) proves that the family has one common complement
of fundamental period $P$ if and only if all the following hold.

1. $|S|=k$.
2. Every $B\in\mathcal D$ has $|B|=|A|$ and $S(B)=S$.
3. $P=d p^{n+1}$ for a positive integer $d$ coprime to $p$.
4. For every $B\in\mathcal D$ and $b,b'\in B$ with $v_p(b-b')=n$,
   the integer $d$ divides $b-b'$.

The Lean theorem is `Atlas426.Newman.exact_spectrum`. The family can be
infinite. Only the anchor size is assumed. No special positioning,
normalization, a priori period or cyclotomic hypothesis is required.

Two consequences address different quantifiers.

- **Pairwise with one anchor.** Fix $P$. If each $B$ shares a complement
  of fundamental period $P$ with $A$, one such complement works simultaneously
  for the entire family (`anchor_period_iff`). Self-pairs are included.
- **Individual to simultaneous.** When sizes and level sets agree and the
  common level set has the required size, the shared fundamental periods
  are exactly the intersection of the individual spectra
  ([Spectrum.lean](Spectrum.lean), `simultaneous_period_iff`).

For example, $\{0,3\}$ has fundamental periods 2 and 6, and
$\{0,5\}$ has 2 and 10. Only 2 is shared. A complement of fundamental
period 2 is also 6-periodic, which explains why testing ordinary periods
alone gives a different answer. The [spectral period result](../426-spectral-complements/)
covers arbitrary cardinalities and ordinary periods.

## Proof

1. **Dilation.** For any finite tile, multiply its points by a positive
   integer coprime to its size. The complement still works. For a prime
   multiplier, commuting translations and Frobenius give a nonzero count
   modulo that prime. Summing over the original translates forces every
   count to equal one. Factorization and swapping signs give the needed
   signed difference exclusion ([Dilation.lean](Dilation.lean)).
2. **Counting without a period.** Choose one difference $p^j u_j$ per
   occupied position $j$, with $p\nmid u_j$. Take a common multiple $M$
   of the $u_j$ prime to $p$. Form a digit set with free positions $j$.
   Assign each of its points $z$ the tile point covering $Mz$. A collision
   would give a forbidden difference in $C$. Hence $p^{|S|}\le |A|$.
   Conversely the digits of $t-a$ at the positions in $S$ distinguish
   all $a\in A$. Equality makes this map bijective for every $t$.
   Reading zeros at these positions constructs a common complement.
   This proves Newman's criterion and the family version in
   [Capacity.lean](Capacity.lean).
3. **Periods of the given complement.** A full-size packing on an
   arithmetic progression is already a tiling by a finite injection.
   Every slice $\{z:Mz+r\in C\}$ tiles with all representatives of the
   profile. The standard digit tile forces these slices to have fundamental
   period $p^{n+1}$. Conversely Bézout's identity recovers the exclusion
   from a period. [Universal.lean](Universal.lean) proves the equivalence
   for each stride coprime to $p$.
4. **Sharp upper restriction.** Suppose a prime power $q^e$ misses one
   top-level difference $a-b$. At every earlier occupied position choose
   a third point $c$ branching from both $a$ and $b$ there. At least one
   of $a-c,b-c$ also fails divisibility by $q^e$. The least common multiple
   of the chosen cofactors still avoids $q^e$. Its period forces the
   fundamental period's coprime part to avoid $q^e$ too.
5. **Attainment.** Set all lower occupied digits of $x$ to zero. At the
   highest position require zero when $d\mid x$, and one otherwise.
   The same digit permutation applies at the first difference between
   competing tile points. Bijectivity survives. This construction works
   for every member simultaneously. The inclusion of zero and the forced
   $p$-part rule out every smaller period ([Attainment.lean](Attainment.lean)).

## Provenance and replay

Newman's prime-power criterion is classical. See
[Coven and Meyerowitz (1999)](https://www.sciencedirect.com/science/article/pii/S0021869398976281).
The individual period classification is due to
[Hu, C. Wang, E. Wang and Zhu, Theorem 1.1](https://arxiv.org/abs/2611.22849).
The proof here uses difference sets and finite injections to obtain the
simultaneous and stride results. It adapts the shift calculations in
[the earlier Frobenius module](../426-prime-power/). It is independent of
the unrestricted T2 donor. This is an AI-assisted Mathlib-only development.
No priority claim is made. General composite cardinalities lie outside
this period classification.

Run `bash check.sh /path/to/mathlib` with Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` after fetching the imported
modules' caches. This compiles thirteen modules in a fresh directory,
checks 36 named axiom reports and replays each module with leanchecker.
[replay.py](replay.py) separately enumerates complements modulo small
periods and checks 50,688 tile-pair and period combinations. Lean uses
none of the enumeration as an assumption.
