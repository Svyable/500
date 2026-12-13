# Shared anchors and invariant replacement pools

## The two conclusions

Exponential coexistence at the same word and the same rainbow set is
possible. [shared_pools](Shared.lean) proves it for every length
$n=3012t+1$ with $t\ge8$. Every word has a nonempty rainbow set for
which at least $2^{\lfloor t/4\rfloor}$ **distinct** invariant pools
contain the word as an endpoint. Each replacement set has the minimum
size $r=2^{\lfloor n/25\rfloor}+1$. The construction satisfies the
distance, outside-coordinate and label requirements. Its entire code
has fewer than $2^{\lfloor n/8\rfloor}$ words. It cannot satisfy the
full partner requirement.

Conversely, [distinct_pools](Partition.lean) proves the following
constraint on any trifferent code with a [closed family](Network.md)
and invariant pools. Let $K$ bound the number of choices at each
position, counting the existing word. At each participating word $x$
there is a nonempty label $T\subseteq S$ for which the number $P(x,T)$
of distinct pools of triples through $x$ with label $T$ satisfies

$$
  2K P(x,T) >
  2^{\lfloor n/8\rfloor+\lfloor n/900\rfloor-\lfloor n/100\rfloor}.
$$

At $K=r$ the required exponent for the number of pools is at least
$1/8+1/900-1/100-1/25=137/1800$ up to rounding and constant factors.
The construction guarantees exponent $1/12048$ up to rounding. This
leaves open whether pools can coexist at the larger scale. The
invariance hypothesis is additional to the collective reduction.
No general rate improvement follows here.

## How to share an anchor

Start from [the private block construction](Fixed.md). A word consists
of a group, a visible tag, a hidden index and a copy number. The hidden
index lies in the cyclic group of order $2^{\lfloor t/4\rfloor}$. Each
group has $2^{4t}$ tags and $r$ copies per tag and index. The extra index
is paid for by the slack in the earlier greedy construction. The number
of keys per group is strictly below $2^{125t}$, so there is still space
for a pivot.

[Latin.lean](Latin.lean) keeps the whole trifferent code and selects
triples with one word of each group whose hidden indices sum to zero.
This restriction is on the triple family only. The first coordinate and
the visible tags determine the rainbow set of a selected triple. At a
fixed pair of endpoints the missing index is forced, while the visible
tag of the missing group is free. Holding the rainbow set fixed also
forces this tag. Hence one may choose any of the $r$ copies and no
other word. Each pool consists of three entire classes of copies and
is unchanged by any replacement. [walk](Branching.lean) then applies
to walks of every finite length.

Fix an anchor with index $a$. Choose the tags of the other two groups
once and use the index pairs $(b,-a-b)$ as $b$ runs through the cyclic
group. The label stays fixed, but the second group's class identifies
$b$ from the pool. This gives the injection proved in
[shared_anchor](Shared.lean). The resulting pools share the anchor's
whole class of copies.

## Why the upper count uses distinct pools

Let $T$ be nonempty and fix a coordinate $i\in T$. In each pool of a
triple through $x$ with label $T$, retain only words whose letter at $i$
differs from $x_i$. These words constitute exactly the two replacement
sets opposite $x$. Each retained word can occur in a triple with $x$
in that pool, by invariance. If two pools both retain $y$, they have
representatives $(x,y,z)$ and $(x,y,z')$ with the same label. Changing
$z$ to $z'$ is a legal move, so the pools coincide.

Thus [partition](Partition.lean) expresses the number of partners of
$x$ at label $T$ as an exact sum over **disjoint partner sets** of
distinct pools. The pools themselves need not be disjoint. Each summand
is at most $2K$. Counting partner-label incidences before choosing the
label exploits the full lower bound on the number of labels per pair.
Dividing by at most $2^{|S|}$ labels gives the displayed inequality.

The next unresolved issue is an upper bound on these disjoint partner
sets across many anchors, or a construction with the required number
of partners. The example rules out an argument based only on one anchor
having exponentially many invariant pools.
