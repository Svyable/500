# How many rainbow sets can recur around one pair?

For a trifferent code $C$, let $R(x,y,z)$ be the coordinates where the
three letters are distinct. Let $m_C(x,y,T)$ count the words $z$ other
than $x,y$ for which $R(x,y,z)=T$. Call $T$ popular for $x,y$ when
$m_C(x,y,T)>2^{\lfloor n/25\rfloor}$. All results below are finite
Lean theorems. The unrestricted exponential rate in
[ProofAtlas #399](https://www.proofatlas.ai/open-problems/) remains open.

## Upper bound for exceptional anchors

Fix **any** coordinate block $S$ of size $r=\lfloor n/100\rfloor$.
Call $y\ne x$ a diverse partner of $x$ on $S$ if more than
$2^{\lfloor n/900\rfloor}$ distinct subsets of $S$ are popular for
$x,y$. Write $E_C(S)$ for the words $x\in C$ with fewer than
$2^{\lfloor n/8\rfloor}$ such partners in $C$. For $n\ge9000$,

$$
|E_C(S)|\le257(5999/4000)^n.
$$

[Diversity.lean](Diversity.lean) proves this for arbitrary trifferent
codes. The exceptional words may depend on the block. If even one block
has every word exceptional, the entire code has upper base 1.49975.
The bound may be vacuous at moderate lengths. It controls an exponentially
small fraction along sequences of size $1.5^{n-o(n)}$.

The previous [repetition result](Repetition.md) guaranteed one popular
set per partner on most blocks of a common subcode. The present statement
gives exponentially many sets and allows the block to be prescribed.
It uses a larger exponential base for the error.

### Argument

1. First assume distances greater than $7n/50$. Fix $x$ and consider
   the $2^{n-r}$ partial masks accepting $x$ outside $S$, as in
   [Boxes.lean](Boxes.lean) and the anchored packing of
   [Bhandari and Khetan, §3.1](https://arxiv.org/pdf/2611.33212).
   Order other surviving words by distance from $x$ outside $S$.
   For fixed $y$, at most $2^{r+\lfloor n/25\rfloor}$ later
   words $z$ can give an unpopular set inside $S$, counting ties.
   The 14% distance estimate in [Fans.lean](Fans.lean) applies to
   this subset of the fan. Summing over $y$, at most a quarter of
   the masks admit even one such ordered pair.
2. On every remaining mask the entire surviving code uses only two
   symbols at each coordinate outside $S$. Put
   $k=5\lfloor n/900\rfloor+5$. Anchored packing on $S$ bounds the
   number of partners within distance $k$ on $S$ by $2^k$.
   If the box contains more than $4\cdot2^k$ words, take the earliest
   remaining partner $y$ after excluding those close words.
   More than $2^k$ other remaining words $z$ give popular sets for it.
3. Write $D$ for the disagreements of $x,y$. Two words $z,w$ giving
   the same set cannot separate with $x$ on $D$. On the rainbow
   positions both have the unique third letter. Elsewhere in $D$
   both use only the letters of $x,y$. Thus anchored packing uses
   just $S\setminus D$ and bounds each group by $2^{|S\setminus D|}$.
   Since $|S\cap D|>k$ and $r+\lfloor n/900\rfloor\le2k$, this
   forces more than $2^{\lfloor n/900\rfloor}$ groups.
4. For an exceptional anchor its diverse partners together cover
   less than one quarter of its masks by the distance estimate for
   joint acceptance. Hence at least half its masks have occupancy
   at most $4\cdot2^k$. Counting incidences across all masks gives
   [exceptional](Spectrum.lean),

   $$|E_C(S)|2^{n-r}\le 8\cdot 2^k\cdot3^{n-r}.$$

5. Apply [expurgation](Projection.lean), losing at most
   $(5997/4000)^n$ words. Popular sets and diverse partners persist
   upon enlarging a code. The integer comparison in
   [diversity_bound](Diversity.lean) absorbs the other term into
   $256(5999/4000)^n$.

## Sharp answer for a single pair

Fix nonempty $T\subseteq D\subseteq [n]$, with $d=|D|$.
Among all trifferent codes and pairs having disagreement set $D$,

$$
\max m_C(x,y,T)=\max\{2,T(n-d)\}-1,
$$

where $T(m)$ denotes the unrestricted optimum in length $m$.
For $d<n$ this is $T(n-d)-1$. For $d=n$ it is one.

[Sharp.lean](Sharp.lean) proves both inequalities. The group with
rainbow set $T$, together with $x$, uses at most two letters at each
coordinate of $D$. If its size exceeds two, projection onto the remaining
coordinates is injective and trifferent. For attainment, split a word of
a maximum code on the complement into two copies, with tails zero and
one on $D$. Give every other word a 2 on $T$ and zero elsewhere in $D$.
The case of a zero-length complement uses three words directly.

In fact [split_word](Split.lean) lets each other word choose a different
nonempty subset of $D$ independently. Triples with distinct projections
are already separated. The only new triples needing a witness contain
both copies. If the initial code has minimum distance greater than $s$
and $d>s$, the new one also has minimum distance greater than $s$.

## All small patterns at once with minimum distance

[Saturation.lean](Saturation.lean) proves that for every $n=100t$ with
$t\ge1$ and every prescribed $D$ of size $15t$, there exists a
trifferent code with more than $2^{10t}$ words, minimum distance
greater than $14t$, and one pair differing on $D$ for which

$$
m_C(x,y,T)>2^{4t}
\quad\text{for every }\varnothing\ne T\subseteq D,\quad |T|\le t.
$$

In particular every $t$-element block inside $D$ has all its nonempty
subsets popular for this same pair. The construction has a smaller rate
than the [published lower bound](https://arxiv.org/abs/2611.33212).
Its purpose is to test the proposed obstruction.

[Greedy.lean](Greedy.lean) supplies at least $2^{10t}$ words of length
$85t$ with distances greater than $36t$. While fewer words have been
chosen, the forbidden balls together occupy less than half the space.
Weight each matching letter by 3 and each different letter by 1 to
bound a ball by $5^{85t}/3^{49t}$. Words failing to separate some
existing pair also occupy less than half, since each pair excludes a
fraction at most $(2/3)^{36t}$. The greedy procedure can therefore
continue. There are at most $40^t$ small patterns by binomial weighting.
Assign $16^t+1$ distinct nonpivot words per pattern and split the pivot.

## Remaining question

Can many partners at each of many anchors sustain the required popular
sets on the same block? A bound of $O(b^n)$, $b<1.5$, on the number of
nonexceptional anchors for some block in each code would suffice for
a strict upper saving. The construction settles only the one-pair test.
Matching the unrestricted lower and upper rates would still be required.
