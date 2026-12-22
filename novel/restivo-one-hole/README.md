# One missing binary word: an exact obstruction length

Let the dictionary contain every binary word of length $k$ except $w$. A word is rejected if it is not a factor of any concatenation of dictionary words.

## Formula and proof

Scan every positive period of $w$ smaller than $k$, then the integers from $k$ to $2k-1$. Let $d_1<\cdots<d_s$ be the shifts where the running gcd, initially $g_0=k$, strictly decreases; write $g_i=\gcd(g_{i-1},d_i)$ and stop at 1. The shortest rejection has length

$$k+\sum_{i=1}^s d_i(g_{i-1}-g_i).$$

For $k=1$ the sum is empty.

**Projection.** Fix a phase of the block boundaries. A partial block can always be completed to avoid $w$: flip an unobserved bit of $w$ if necessary. Therefore rejection means that a full copy of $w$ starts in every residue class modulo $k$. Sort a choice of one occurrence per residue. Each gap below $k$ is a period; gaps at least $k$ may be reduced to representatives in $[k,2k-1]$ in a lower-bound argument without affecting the residue walk.

**Lower bound.** Jumps below $d_i$ cannot change the residue modulo $g_{i-1}$. Visiting its $g_{i-1}$ classes takes at least $g_{i-1}-1$ jumps of cost at least $d_i$. Multiply by the successive threshold increments $d_i-d_{i-1}$, taking $d_0=0$, and sum. This telescopes to the claimed gap cost.

**Attainment.** In the subgroup of multiples of $g_i$ modulo $k$, the previous subgroup has index $g_{i-1}/g_i$. The shift $d_i$ generates the quotient. Traverse each quotient class by a translated copy of the previous traversal, then jump by $d_i$ and start the next traversal where that jump lands. In the final traversal the shift $d_i$ occurs exactly $g_{i-1}-g_i$ times. Put copies of $w$ at starts with these positive gaps. Nonadjacent overlapping copies agree too: a sum of periods smaller than $k$ is again a period if the sum is smaller than $k$, by chaining the equalities. Fill any remaining letters arbitrarily.

The maximum length $k^2+k-1$ occurs precisely when $w$ is unbordered. With no short period, the first effective shift is $k+1$ for $k\ge2$. If $d<k$ is a positive period and $g=\gcd(k,d)$, the quotient construction using just $d$ and $k+1$ gives the strictly smaller length $k+d(k-g)+(k+1)(g-1)$. For the alternating word 010101 the shortest rejection is 21, with gaps 2, 2, 7, 2, 2. For an unbordered word of length six it is 41.

## Equality and multiplicity (written proof)

The proof works for any alphabet of size $q\ge2$: a partly observed block always has a completion other than the missing word. Let $g$ be the gcd of $k$ and all positive periods smaller than $k$ (or $k$ if there are none). There are **exactly $q^{g-1}$ shortest rejected words**.

Choose one start from every residue class and put them in increasing order. In a shortest rejection the first start is zero and the last occurrence ends at the end of the word, since trimming would otherwise preserve phase coverage. Every gap must equal one of the effective gcd-drop shifts: otherwise the threshold lower bound charges that gap strictly less than its length. Every tail count must also be tight, because each threshold increment in the lower bound is positive.

For the largest effective shift, the tight tail count says that the traversal passes between the cosets of the preceding subgroup exactly one fewer times than the number of cosets. Each coset is therefore visited in one contiguous block, and every block contains all its residues. At any smaller threshold the lower bounds for the blocks add up to the remaining total tail count, so each block is tight at every smaller threshold as well. Induction thus forces one gap sequence, beginning at start zero. This argument applies to every choice of residue representatives.

All positions covered by these occurrences are forced. The only effective shift at least $k$ is $k+1$, if it is needed at all: $k$ cannot change the gcd and $k+1$ drops it to one. This shift appears exactly $g-1$ times and leaves one free letter each time. Conversely, every filling preserves all phases. This proves the count and the entire shortest-word classification. In the alternating six-bit case only the letter at zero-based position ten is free, producing 010101010100101010101 and 010101010110101010101.

For related ingredients, see [Bach–Luby–Goldwasser's undirected circulant cost formula, as stated in Gutekunst, Proposition 2.4](https://arxiv.org/pdf/2506.10758#page=7) and [Chandelkar–Chadha, Proposition 5.1](https://arxiv.org/pdf/2609.30817#page=11) for a phase obstruction in the unbordered case. The directed word construction and equality analysis should be compared separately. No novelty or bounty claim is made.

## Scope

Phase.lean formalizes the partial-block completion and phase obstruction in an abstract block model and states the exact optimum 21 for actual occurrences of the alternating six-bit word, including both optimal words in the occurrence model. The general adapter from string concatenation to partial-block alignments and the general gcd and counting formulas are still written arguments, not claims of Lean coverage. Independent exact enumeration matched the written formula for all 254 choices of omitted binary word through length seven.

The unbordered endpoint predates this work; see [Fici–Pribavkina–Sakarovitch, Proposition 2.3](https://arxiv.org/abs/1002.1928) and [Chandelkar–Chadha](https://arxiv.org/abs/2609.30817). The gcd construction has an analogue in [undirected circulant paths](https://arxiv.org/abs/2506.10758). No priority claim for the arbitrary-hole formula and no claim on the general bounty.
