# Fixed rainbow sets under repeated replacement

## Result

A fixed rainbow set can support arbitrarily long replacement walks
without any growth of the available pool. The smallest possible pool is
attained for infinitely many lengths, even with the distance, label and
outside-coordinate conditions from [the collective reduction](Network.md).
The construction falls short of its partner count.

Write $T=R(x,y,z)$ for the set of coordinates where the three letters
are distinct. Given a family $F$ of triples in a code $C$, a choice for
the third position is a word $w$ for which $\{x,y,w\}\in F$ and
$R(x,y,w)=T$. This includes $z$. The pool is the union of the choice
sets for the three positions. A move replaces one position with such a
choice. Cyclic rotations let the third-position rule act on any position.

For any nonempty $T$, the three choice sets are disjoint. At even one
coordinate of $T$, each position has a different compulsory letter.
Thus if every position admits more than $2^{\lfloor n/25\rfloor}$
choices, the pool has size at least $3r$, where

$$r=2^{\lfloor n/25\rfloor}+1.$$

[forced_size and sustained](Fixed.lean) prove the lower bound and the
following attainment statement. For every $t\ge2$ and $n=3012t+1$
there is a trifferent code with minimum distance above $7n/50$,
a single block of $\lfloor n/100\rfloor$ coordinates, and a nonempty
family of triples satisfying all of the following.

* Each triple satisfies `Network.Valid`. In particular its rainbow set
  is inside the block. For every ordering, at least
  $\lfloor n/20\rfloor+\lfloor n/100\rfloor+2$ coordinates outside
  the block have $x_i=y_i\ne z_i$.
* Each partner pair in the family has more than
  $2^{\lfloor n/900\rfloor}$ different rainbow sets.
* Each position of every triple admits exactly $r$ choices. Its pool
  has exactly $3r$ words. Every move preserves the pool as a set.

[walk](Branching.lean) verifies preservation of the label, membership
and pool along any finite sequence of legal moves under this invariance
condition. Every step has alternatives to the current word. Repetition
of words is allowed. The conclusion concerns moves inside $F$, with
the same definition of a choice as in `Network.Closed`.

## Construction

1. [Greedy.lean](Greedy.lean) generalizes the earlier greedy supply
   argument to any parameters meeting two explicit integer inequalities.
   In length $1000t$ it supplies at least $2^{125t}$ words with minimum
   distance above $430t$. The one-step inequalities are
   $2^{126}5^{1000}<3^{1570}$ and $2^{251}2^{430}<3^{430}$.
   Reserve one word as a pivot $p$. Assign distinct remaining words
   to every key consisting of a $4t$-bit tag and one of $r$ indices.
2. [PrivateBlocks.lean](PrivateBlocks.lean) uses three groups. A word
   records its group in one coordinate. Its own length-$1000t$ block
   contains the word assigned to its key. The other two body blocks
   contain $p$. Any three words in different groups separate at the
   group coordinate. When a group occurs twice or three times, its
   body block contains three distinct words of the greedy code.
3. [Tags.lean](Tags.lean) uses the remaining $12t$ coordinates as
   three tag blocks. At a tag position the two other groups contribute
   0 and 1. The owner contributes 2 for a set bit and 0 otherwise.
   In a triple meeting all groups, the rainbow set records all three
   tags and the group coordinate. Body positions never contribute.
   Extend the tag positions and group coordinate to a block of the
   prescribed size. Each private body differs from the pivot often
   enough even after losing every position of this block.
4. [Recurrence.lean](Recurrence.lean) takes all triples meeting each
   group once. For fixed endpoints, a replacement is exactly a word
   of the missing group carrying the original tag. Its index is free.
   The three tag classes form a complete product of choices. Changing
   the index any number of times cannot change these classes.

## What the partner count still forces

The construction has $3\cdot 2^{4t}r$ words, strictly fewer than
$2^{\lfloor n/8\rfloor}$. Consequently it cannot satisfy the full
partner requirement. It does not refute the simultaneous reduction or
improve either unrestricted exponential bound.

For an actual closed family on a block $S$ of size $\lfloor n/100\rfloor$,
[fixed_star](Branching.lean) proves that **at every participating word**
some one label occurs with more than
$2^{\lfloor n/8\rfloor-|S|}$ different partners. There are at most
$2^{|S|}$ labels to distribute them among.

[many_starts](Branching.lean) quantifies the difference. Suppose all
moves preserve the pool. If a set $P$ of starting triples for that label,
each with pool size at most $K$, can reach a triple with the anchor and
each such partner, then

$$|P|K>2^{\lfloor n/8\rfloor-|S|}.$$

At the smallest possible pool size $K=3r$, this requires
$2^{0.075n-O(1)}$ starting triples. No disjointness of pools is assumed.
The unresolved question is how many such walks can coexist through
shared anchors and across blocks at the Elias scale.
