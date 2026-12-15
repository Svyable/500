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
modules' caches. This compiles fifteen modules in a fresh directory,
checks 44 named axiom reports and replays each module with leanchecker.
[replay.py](replay.py) separately enumerates complements modulo small
periods and checks 50,688 tile-pair and period combinations. Lean uses
none of the enumeration as an assumption.

## Sharp boundary for the anchor test

[Mixed.lean](Mixed.lean) proves `Atlas426.Newman.Mixed.classification`.
For every cardinality $m\ge2$, the prescribed least period anchor equivalence
holds for all families, anchors of size $m$ and integers $P$ **if and only if**
$m$ is a prime power. The forward implication uses the counterexamples below.
The reverse implication is [anchor_period_iff](Anchor.lean).

Take $m=ab$ with coprime $a,b>1$, and put $r=m+1$. Start with
$A=\{ri:0\le i<m\}$. Form $B_u$ by moving precisely the points with
$u\mid i$ forward by $m$, for $u=a,b$. This preserves all residues modulo $m$.

For $A$ and $B_u$ use the same complement
$$
C_u=\{x\in\mathbb Z:x\equiv u\,\mathbf{1}_{r\mid x}\pmod m\}.
$$
To cover $t$, divisibility of $t$ by $u$ determines whether the tile point in
$B_u$ moved, since every complement point is divisible by $u$. After subtracting
that shift, the residue modulo $r$ determines the complement's residue modulo
$m$, hence the unique index $i$. The same argument uses zero shift for $A$.
Any period must be divisible by $m$ since at least one of $m,2m$ stays outside
the exceptional class modulo $r$ after translation. The exceptional class then
forces divisibility by $r$. Thus each pair with the anchor realizes least period
$mr$ (`failure`).

Now take any shared complement $C$ and $x\in C$. Cover $x+m$ using $A$.
A nonzero index $i$ misses at least one divisor $u$ among $a,b$. Then $ri$
remains in $B_u$, while its zero point moved to $m$. This gives two ways to
cover $x+m$ using $B_u$. Hence $x+m\in C$. The reverse follows by shifting
a representation of $x$ forward and applying uniqueness at $x+m$.
The lattice $m\mathbb Z$ works for all three tiles. A smaller positive
period $P<m$ would make $rP$ a period and collide with the anchor points
$0,rP$. Thus the shared least-period spectrum is exactly $\{m\}$ (`spectrum`).

For $m=6$ the three sets are

* $A=\{0,7,14,21,28,35\}$,
* $B_2=\{6,7,20,21,34,35\}$,
* $B_3=\{6,7,14,27,28,35\}$.

Modulo 42 the two witnesses are $\{6,12,14,18,24,30,36\}$ and
$\{6,12,18,21,24,30,36\}$. Period 42 remains an ordinary common period.
Only the requirement of minimality fails. This concerns the anchor test,
leaving the Coven–Meyerowitz T2 conjecture (ProofAtlas #404) open.

## Arbitrary compatibility patterns at one least period

[UniversalPatterns.lean](UniversalPatterns.lean) proves `Mixed.universality`.
Choose a finite list of allowed groups of indices. There are equal-size
integer tiles $T_i$ and one prescribed least period $P=m(m+1)$ such that,
for every nonempty set of indices $S$,

$$
\exists C\; (\operatorname{per}(C)=P\ \land\ \forall i\in S,\ T_i\oplus C=\mathbb Z)
\quad\Longleftrightarrow\quad
\exists G\text{ on the list},\ S\subseteq G.
$$

Every tile has size $m$ and tiles with $m\mathbb Z$. Thus all of them share
an ordinary period $P$ even when compatibility at *least* period $P$ fails.
The index set can be infinite. The list of groups is finite.

In particular every finite simplicial complex can be realized on its indexed
vertices by listing its facets. For $N\ge2$, list the $N$ groups obtained
by deleting one index from $N$. Every proper subfamily works, yet the full
family fails (`Mixed.minimal_obstruction`). Repeated tiles cannot occur in
this example, since deleting a duplicate would preserve failure. There is
no fixed Helly number as the cardinality and period vary.

### Construction

Start with $m=3$ and all labels $u_i=3$. For each group choose a fresh
prime larger than the current $m$. Multiply $m$ and all labels outside that
group by this prime. Then $u_i\mid m$ and $u_i\ge3$. For nonempty $S$, a
positive $d<m$ divisible by all its labels exists exactly when some group
contains $S$. A containing group leaves its prime unused. Conversely, if
each group misses some member of $S$, the labels collectively require every
factor of $m$.

Use $T_i=B_{u_i}$ from the construction above. The marker complement $C_d$
works for all selected tiles whenever $d$ exists. Divisibility by $u_i$
still detects the shifted indices because $u_i\mid d$.

For necessity take $x\in C$ and write $r=m+1$. Cover $x+m+r$ using any
selected tile. A shifted index $i$ would put $x+r-ri$ in $C$. The indices
$2$ and $i+1$ are both unshifted and in range, so this collides at $x+2r$
with the representation using $x$. They are distinct since $u\mid i$ and
$u\ge3$. The unshifted case therefore supplies $x+m-rj\in C$ with
$j=i-1\in[0,m)$. Every selected label must divide $j$, or the points
$m,rj$ of that tile would collide at $x+m$. If no positive marker exists,
$j=0$ always, giving $C+m\subseteq C$. Uniqueness in a selected tile gives
the reverse inclusion and contradicts the prescribed least period.

This separates exact-period compatibility from ordinary common tiling.
It does not contradict T2 or use the unrestricted T2 proof. For the separate
verification of Prajapati's T2 theorem see [the transport](../426-coven-meyerowitz/).
No historical priority claim is made.

## Sharp obstruction size for fixed m

For the shifted tiles $B_u$ above, fix $m\ge 3$ and let every label $u_i$
be a positive divisor of $m$. The largest size of an inclusion-minimal
incompatible family at least period $m(m+1)$ is exactly $\omega(m)$,
the number of distinct prime divisors of $m$. This bound concerns this
construction. The upper bound for arbitrary integer tiles is a separate question.

In [UniversalPatterns.lean](UniversalPatterns.lean), `prime_groups` gives the
following test for any index set $S$, including an infinite one.

$$
S\text{ is compatible}\quad\Longleftrightarrow\quad
\exists p\mid m\text{ prime},\quad \forall i\in S,\quad u_i\mid m/p.
$$

Indeed, one selected label at least three suffices for the collision argument.
If every selected label is one or two, the marker $d=2<m$ works. For any
valid marker $d$, take $g=\gcd(d,m)<m$ and a prime $p\mid m/g$. Every
selected label divides $g$, hence divides $m/p$. Conversely $m/p$ is itself
a marker. Thus a failure can always be witnessed by choosing one violating
index for each prime.

In a minimal obstruction, each deletion frees a prime. Two deletions freeing
the same prime would make the full family compatible (`obstruction_bound`).
Equality holds with labels $p^{v_p(m)}$ for $p\mid m$ (`obstruction_sharp`).
For example, at $m=60$ the labels $4,3,5$ fail together at least period
$3660$. Deleting them in turn gives markers $30,20,12$, respectively.
All three tiles still share the lattice complement $60\mathbb Z$.
