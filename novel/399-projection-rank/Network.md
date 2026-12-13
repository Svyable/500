# Trifference #399 · Closed families of triples

## What this proves

Take any trifferent code $C$ of length $n\ge 9000$. For each triple
$x,y,z$ write $R(x,y,z)$ for its set of rainbow coordinates, where
the three letters are all distinct. Put

$$
r=\lfloor n/100\rfloor,\qquad K=192(9^8+1)^3.
$$

**One block.** Fix any $r$-element set $S$ of coordinates. If
$|C|>(K+1)(1.49975)^n$, then there is a subcode of minimum distance
greater than $7n/50$ with a nonempty family $F$ of unordered triples
satisfying the following conditions. See
[collective](Collective.lean) and [Closed](Network.lean).

* Every triple in $F$ has $\varnothing\ne R(x,y,z)\subseteq S$.
  For each choice of two endpoints $x,y$ there are at least
  $\lfloor n/20\rfloor+r+2$ coordinates **outside** $S$ at which
  $x_i=y_i\ne z_i$.
* Each word appearing in $F$ has more than $2^{\lfloor n/8\rfloor}$
  partners in $F$. Two words are partners when they occur in a triple
  together.
* Each partner pair has more than $2^{\lfloor n/900\rfloor}$ different
  rainbow sets in $F$.
* For **every** triple and **each** choice of which word to vary,
  there are more than $2^{\lfloor n/25\rfloor}$ choices of that word
  yielding a triple in $F$ with exactly the same rainbow set. The count
  includes the original word.

All counts are internal to the same family. For example, starting with
$x,y,z$, replace $z$ while keeping $x,y$ and the label fixed. The new
pair $x,z'$ has the full partner-pair guarantee. The new triple admits
all three replacements again. This can continue for any number of steps,
with no requirement that successive words be fresh. The previous
[one-pair construction](Diversity.md) only controls the first replacement
at a distinguished pair.

**Simultaneous version.** [simultaneous](Common.lean) finds one
$A\subseteq C$ of minimum distance greater than $7n/50$ with

$$
|C|-|A|\le (K+1)(11999/8000)^n .
$$

For every $r$-element block $S$ take the union of all closed families on
$A$ for that block. It satisfies the preceding conditions when nonempty.
For **each** $x\in A$, the fraction of blocks on which $x$ does not
occur in this common family is at most $2^{-\lfloor n/10000\rfloor}$.
The exceptional blocks may depend on $x$. The large prefactor makes
these estimates primarily asymptotic. The bound permits an empty subcode
for small inputs.

[network_iff](Uniform.lean) transfers every rational upper base at least
$11999/8000$ between all trifferent codes and codes satisfying
`Network.packed`, up to a constant. [strict_network_iff](Uniform.lean)
gives the equivalence for existence of any exponential improvement on
$3/2$. Thus a counterexample sequence of size $1.5^{n-o(n)}$ would have
subcodes satisfying the simultaneous condition and losing an exponentially
small fraction of their words.

The unrestricted rate remains open. In particular, neither decimal base
above is an upper bound proved here for arbitrary codes.

## How the count survives repeated deletions

### 1. Replace recursion by three types of lists

For every word $x$ an adversary may forbid up to $2^{\lfloor n/8\rfloor}$
partners $Y_x$. For every ordered pair $x,y$ the adversary may forbid up
to $2^{\lfloor n/900\rfloor}$ labels $U_{xy}$. For every ordered pair
and every label $T$ the adversary may forbid up to
$2^{\lfloor n/25\rfloor}$ third words $Z_{xyT}$. Lists can depend
arbitrarily on the code and block.

Suppose every assignment leaves some admissible triple avoiding all
lists in all six orders. Choose a smallest family with this property.
If a word has too few partners, remove all triples containing that word.
For any list assignment on the remainder, overwrite the removed word's
partner list with all its old partners. A surviving triple now avoids the
word entirely and works for the original assignment. This contradicts
minimality. The same proof with a label list removes all triples through
a pair. With a third-word list it removes triples through a pair with one
specific label. [minimal](Network.lean) verifies all three operations.

### 2. Charge the partner and third-word lists to partial boxes

Work first in a code with minimum distance greater than $7n/50$.
Leave $S$ free. A partial mask outside $S$ excludes one letter per
coordinate. Each word $x$ survives $2^{n-r}$ masks. Its forbidden
partners occupy at most a quarter of these by minimum distance.

For fixed $x,y$ at most $2^{r+\lfloor n/25\rfloor}$ words occur in
the third-word lists for labels inside $S$. If $x_i=y_i\ne z_i$
at $s$ outside positions, requiring $z$ to survive divides the number
of common masks for $x,y$ by at least $2^s$. Charge only triples with
$s\ge\lfloor n/20\rfloor+r+2$. The anchored packing inequality
from [Boxes.lean](Boxes.lean) bounds the sum of common mask counts over
all partners of $x$ by $2^n$. The charge therefore removes at most
another quarter. This step builds on the binary-box packing used by
[Bhandari and Khetan](https://arxiv.org/pdf/2611.33212).

In [large_good](Safe.lean), at least half the masks at every anchor
remain usable. Averaging puts many words together in one box where each
word regards the very same mask as usable.

### 3. Avoid the label lists and handle all orientations

Put $k=5\lfloor n/900\rfloor+5$. Inside this box, at most $2^k$
partners of any word differ from it on at most $k$ positions in $S$,
by packing on $S$. For a more distant pair with disagreement set $D$,
each label occurs at most $2^{|S\setminus D|}$ times in the box by
[box_fiber](Spectrum.lean). Thus all its forbidden labels combined
exclude at most $2^k$ words, since $r+\lfloor n/900\rfloor\le2k$.
For each ordered pair, forbid the first endpoint itself, its close
partners and the relevant label violations. These lists have size
at most $3\cdot2^k$.

[Select.lean](Select.lean) samples $9^8+1$ slots from the box.
A union bound over ordered triples of distinct slots avoids those lists
when the box has more than $(9^8+1)^3\cdot3\cdot2^k$ usable words.
The self-exclusions rule out repeated samples. The eight-color Ramsey
argument then gives a triangle of one color.

The colors use the outside distances scaled by $200/n$. Those scaled
distances exceed 26. The eight successive upper endpoints are
$27,29,33,41,57,89,153,200$. In each band, twice the lower endpoint
minus the upper endpoint is at least 25. Since no coordinate outside
$S$ is rainbow in the box, the number of positions there with
$x_i=y_i\ne z_i$ is

$$
\frac{d_{\rm out}(x,z)+d_{\rm out}(y,z)-d_{\rm out}(x,y)}{2}.
$$

This is at least $n/16$ in **every** orientation of the selected triangle.
[Bands.lean](Bands.lean) verifies that this suffices to activate the
third-word charges. [find_triple](Collective.lean) combines the avoidance
steps and the integer power comparison. Expurgation adds the final unit
to $K$ in the one-block statement.

### 4. Make the same subcode work across blocks

For each block, use the size of a largest subcode supporting no closed
family as a budget. If a word belongs to no closed family on that block,
removing the word decreases the budget by at least one. Otherwise one
could put the word back into a maximum family-free subcode of the
remainder without creating a closed family. [Uniform.lean](Uniform.lean)
sums this charge while removing words that miss too many blocks. The
number of blocks cancels. The inequality
$2\cdot11998^{10000}\le11999^{10000}$ pays for the exceptional fraction.
[Common.lean](Common.lean) verifies that union preserves each internal
lower bound, so all active words can share a family on each block.

## Remaining mathematical step

An upper bound $O(b^n)$ for any $b<1.5$ on the packed class would give
a strict improvement for unrestricted codes. No proof here rules out
the packed class at the Elias scale. Matching upper and lower rates is
still required for [ProofAtlas #399](https://www.proofatlas.ai/open-problems/).
