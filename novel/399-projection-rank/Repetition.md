# Trifference · Repeated rainbow sets under partial masks

**Result.** A code approaching the Elias base must contain a large
subcode in which repetitions occur around every word on almost every
block. A cap on repetitions gives an exponential saving. Minimum
distance by itself does not imply that cap. The unrestricted exponential
rate remains open.

For words $x,y,z$ let $R(x,y,z)$ be the set of coordinates on which all
three entries are distinct. Write $m_C(x,y,T)$ for the number of third
words $z$ distinct from $x,y$ for which $R(x,y,z)=T$.

## What survives deletion

[repeated](Repeat.lean) applies to every trifferent code $C$ of length
$n\ge400$. There is one subcode $B\subseteq C$ of minimum distance
strictly greater than $7n/50$ with

$$
|C|-|B|\le5(5997/4000)^n .
$$

For **every** $x\in B$, all but at most a $2^{-\lfloor n/400\rfloor}$
fraction of the $\lfloor n/100\rfloor$-element coordinate sets $S$ have
the following property. At least $2^{\lfloor n/8\rfloor}$ different
$y\in B$ other than $x$ each admit a nonempty $T\subseteq S$ with

$$
m_B(x,y,T)>2^{\lfloor n/25\rfloor}.
$$

The exceptional blocks may depend on $x$. The set $T$ may depend on
$x,y,S$. The bound allows $B$ to be empty for small inputs. Along any
sequence with size $1.5^{n-o(n)}$ the deleted fraction decays exponentially.

Consequently [sparse_bound](Repeat.lean) gives the unconditional estimate
$|C|\le5(1.49925)^n$ for codes with all such multiplicities at most
$2^{\lfloor n/25\rfloor}$ for nonempty $T$ of size at most $\lfloor n/100\rfloor$.
The hypothesis is on the original code. No minimum distance assumption
is needed for this estimate.

## Why a single pair is insufficient

[Example400.witness](Counterexample.lean) verifies a trifferent code with
1,594,324 words of length 400, all distances above 56. Two words have the
same singleton rainbow set with all 1,594,322 others. The proposed cap at
that length is 65,536.

To construct it, encode every ternary message of length 13 by applying
the four-coordinate tetracode to its 78 unordered pairs of positions.
Any three distinct messages are distinct on some two positions taken
together. Each differing pair of inputs to the tetracode contributes
three differences. Repeat the message checksum 28 times. A one-symbol
change then contributes at least 36 + 28 differences, and a change
of at least two symbols affects at least 23 pairs of positions.
The final 60 coordinates are zero except for a single 2 on nonzero
messages. Duplicate the zero message with an all-ones tail. Only the
marked tail position separates the duplicate, the original zero message
and any nonzero message. Lean checks the construction symbolically.

**Written extension to arbitrarily large lengths.** Start with the
length $m=124k$ codes in [Bhandari–Khetan, Theorem 2.1 and the
distance calculation on p. 23](https://arxiv.org/pdf/2611.33212).
Take one word twice and add tails of length $m/4$, all zeros on the
original, all ones on the duplicate and a single 2 followed by zeros
on every other word. Triples with distinct original words are already
separated. The duplicate pair has just the one rainbow position with
every other word. The new relative distance is at least
$\min(9/32,1/4)/(5/4)=1/5$, and the multiplicity grows like at least
$(1-o(1))1.162579^m-1$, exceeding $2^{\lfloor m/20\rfloor}$. This
extension uses an external lower bound. None of the Lean results does.

## Counting argument

1. [Boxes](Boxes.lean) uses the anchored packing in
   [Bhandari–Khetan §3.1, equation (24)](https://arxiv.org/pdf/2611.33212).
   Leave $r=\lfloor n/100\rfloor$ coordinates $S$ unconstrained.
   A mask outside $S$ accepts a word if it differs from it everywhere
   outside $S$. For a fixed anchor $x$, the sum over $y\ne x$ of
   mask counts jointly accepting $x,y$ is at most $2^n$. Each pair
   count can only decrease from the full-mask count because the omitted
   coordinates have at least one common avoiding symbol.
2. [Fans](Fans.lean) works after the 14% reduction. In a box with $x$
   and two more words, order those two as $y,z$ by increasing distance
   from $x$ outside $S$. Every rainbow coordinate is in $S$. Off $S$,
   the distance between $y,z$ is the symmetric difference of their
   disagreement sets with $x$. At least half this distance is therefore
   contributed by coordinates where $x=y\ne z$. Each such coordinate
   halves the masks still available for $z$. This saves at least
   $\lfloor n/20\rfloor+r+2$ bits.
3. Call a partner $y$ rich if more than $2^{\lfloor n/20\rfloor}$
   words $z$ satisfy that ordering and rainbow confinement. For other
   partners the union bound from steps 1–2 costs at most a quarter of
   the $2^{n-r}$ masks at $x$. If rich partners cover less than another
   quarter, at least half the masks at $x$ have occupancy at most two.
4. [Core](Core.lean) removes any word with too many such failing blocks.
   Count the occupancy of every mask truncated at two, summed over the
   block family. Every removal decreases this quantity on all the
   low-occupancy masks just identified. The initial total is bounded by
   twice the number of masks times the number of blocks. The family size
   cancels. This proves a deletion bound for any prescribed nonempty
   family of blocks of that size.
5. [Pressure](Pressure.lean) compares this loss with $4(5997/4000)^n$,
   adds the original distance-expurgation loss, and proves
   `strict_pressure_iff`. Beating the Elias base is equivalent to doing
   so for separated codes satisfying the rich-partner coverage condition.
   [Repeat](Repeat.lean) then counts partners by their individual mask
   capacities and groups third words by the at most $2^r$ rainbow sets.

**Remaining implication.** A uniform exponential saving for the
simultaneous coverage condition in `pressured` would transfer to unrestricted
codes. A worst-case bound on one multiplicity cannot supply that step.
Even a strict upper saving would still leave the matching lower bound
required for the exact ProofAtlas rate.
