# Sharpness of the local triple count

Let $C$ be a ternary trifferent code. A contact in direction $i$
agrees with a mask $q$ precisely at $i$. Write $J(q)$ for the
directions having two contacts and $d=|J(q)|$. Call a triple
$S\subseteq J(q)$ **extendible** if another mask $r\ne q$ agrees with
$q$ outside $S$, has $S\subseteq J(r)$, and has $|J(r)|\ge4$.

**Finite extremal result.** For each $d\ge5$, allowing the length and
the code to vary, the maximum number of extendible triples at a single
degree-$d$ mask is $\lfloor d/3\rfloor$. There is a witness of length
$d+\lfloor d/3\rfloor$ with twice that many words. The minimum length and size are determined separately in [Costs](Costs.md).

[Bhandari and Khetan, §3.5, equation (33)](https://arxiv.org/pdf/2611.33212v1)
already prove that at degree at least five the isolated triples in their
local graph are disjoint. By the [December 3 extension obstruction](https://github.com/gokhanmergen/agentic-information-theory/blob/a23f0409429968c282919a89ebc9b1982f35cec7/attempts/list-decoding-zero-error-capacity/2026-12-03-codex-scheduled.md),
an extendible triple must be isolated. The issue here is **attainment**
with real extensions at all the alternate masks simultaneously. The
construction below also attains (33) for isolated triples. No claim
of priority or stronger upper bound on code size is made.

## Upper bound through one anchor

Fix $a\in J(q)$ and one of its contacts $A$. For each other direction
$i$ take the unique contact $x_i$ with a prescribed common symbol at $a$.
This is possible because the contacts of a pair differ at every other
direction. Draw $i\to j$ when $x_i(j)=A(j)$. Exactly one of $i\to j$ and
$j\to i$ holds. If both held, $A,x_i,x_j$ could not separate. If neither
held, the other contact at $a$ would give the same contradiction.

If $\{a,i,j\}$ extends and $i\to j$, every remaining vertex $k$ satisfies
$j\to k\to i$. Indeed $x_k$ cannot agree with $x_i$ at $j$, or with $x_j$
at $i$. Either agreement would repeat a two-coordinate contact pattern
and force the alternate mask to have degree three by
[Conflict.lean](Conflict.lean). So $i$ beats only $j$ and $j$ loses only
to $i$. Two such directed edges cannot form a path, since a fourth vertex
would have to both beat and lose to the middle vertex. Two disjoint edges
are impossible since their tails would have to lose to each other.
Two such edges sharing just a head or just a tail are also impossible.
There are $d-1\ge4$ vertices, hence at most one extendible triple through
each anchor. The triples are therefore disjoint.

## Simultaneous attainment

Write $d=3m+r$ with $r\in\{0,1,2\}$. Start with $m$ blocks of four
coordinates each. A word has one home block, where it uses one row of
this table.

| Home row | Sign |
|---|---|
| 0121 | 1 |
| 2011 | 1 |
| 1201 | 1 |
| 0212 | 2 |
| 1022 | 2 |
| 2102 | 2 |
| 0000 | 2 |
| 2220 | 1 |

In each later block write the sign in every position. In each earlier
block write its opposite, interchanging 1 and 2. Take all eight rows
at each home block. More generally, any tournament on the blocks works,
using the sign on outgoing edges and its opposite on incoming ones.

Three rows from one home separate there by the table. If two have the
same home and different signs, use a zero of the third word in its own
block. If those two have equal signs, direct inspection shows they
separate in their home with either constant nonzero row. For three
distinct homes, at some home the two external signs differ. Otherwise
multiplying the three equalities, with signs interpreted as ±1, gives
$1=-1$ because each edge contributes opposite factors. Use a zero
of the home row there.

At the all-zero mask each full block gives exactly three paired
directions, the first three. The fourth has just one contact. Replace
the mask on any one block by 1110. In zero-based row numbering the
four contact pairs there are $(2,4),(0,5),(1,3),(6,7)$. All these
words avoid zero outside their home. This proves simultaneous extension
for $m$ disjoint triples.

For $r=1$ or $2$, start with one extra block. Keep only the home rows
numbered $j,3+j$ for $0\le j<r$ in this last block. Remove its last
$4-r$ coordinates. All surviving entries in those deleted columns were
nonzero, so none could separate a triple. Exactly $r$ new paired
directions remain, and all earlier extensions survive. The resulting
length is $4m+r$, and the number of words is $8m+2r$.

## Checks and scope

[Anchored.lean](Anchored.lean) treats uniqueness through an anchor.
[Attainment.lean](Attainment.lean) treats the ordered construction with
$d=3m$, using a bijection from block-position pairs to coordinates.
[AllDegrees.lean](AllDegrees.lean) obtains every degree by starting
with one spare block and retaining a chosen set of paired directions.
It keeps the complete blocks and discards all words touching the
unwanted directions. The alternate contact pairs in each complete
block survive. [Extremal.lean](Extremal.lean) counts unordered triples
and states the exact conclusion in `Contact399.upper` and
`Contact399.attained`. The shorter length for the residue cases, the
word count and the arbitrary-tournament observation are written arguments. Run `python3 -B -O blocks.py` for independent
checks of the local cases and concrete witnesses from $d=5$ through 31.
No Python result is imported by Lean.

This rules out a uniform improvement to the **local** isolated-triple
bound using only simultaneous extendibility. The construction is sparse.
It says nothing about how often extremal masks occur in a large code.
