# Minimum length and size for simultaneous extensions

**Written theorem and independent finite checks.** The Lean result in
[Extremal.lean](Extremal.lean) proves the maximum number of extensions.
This note asks a further question about the cost of realizing them.
The cost theorem below has not been formalized.

Use the [same definition of extendible triples](Sharpness.md). Fix integers
$d\ge5$ and $0\le t\le\lfloor d/3\rfloor$. Among ternary trifferent
codes with a degree-$d$ mask supporting at least $t$ extendible triples,
the minimum length and minimum number of words are respectively

$$
n_{\min}=d+\lceil t/2\rceil,\qquad
M_{\min}=2d+t+\lceil t/2\rceil.
$$

A single code attains both minima and has exactly $t$ extendible triples.
For example, at $d=6$ the two extensions need just one extra coordinate.
Length seven and fifteen words suffice.

## Why an extra coordinate can be used at most twice

Normalize the original mask $q$ to zero. Fix an extendible triple $S$,
an alternate mask $r$ and any extra direction $k\in J(r)\setminus S$.
The six contacts on $S$ are the same six words at either representation.
On $S$ we may label the original mask 000 and the alternate 111.
Then the six words project to all permutations of 012. Indeed
[Geometry.lean](Geometry.lean) gives the normalized frame and the
two alternate representations. The three mask entries at each position
are distinct. The six projected words each meet each of the three
masks exactly once and have distinct projections by trifference.

Every contact pair at $j\in J(q)\setminus S$ projects on $S$ to 111 and
222. To see this, each word uses only 1 and 2 there, and the pair differs
at all three positions. If one word used both symbols, its two unequal
entries would match those of a core contact whose zero is at the remaining
position. Its partner would match the opposite contact. This is a twin in
[Conflict.lean](Conflict.lean) and would force $|J(r)|=3$, a contradiction.
Reversing the roles of $q$ and $r$ shows that the two contacts at $k$
for $r$ project to 000 and 222. Call them $P$ and $Q$ respectively.

**The direction $k$ is outside $J(q)$.** Otherwise let $X_1,X_2$ be the
two contacts of $q$ at $k$ with constant projections 111 and 222.
Choose $j\in J(q)\setminus(S\cup\{k\})$, possible since $d\ge5$.
Write $Y_1,Y_2$ for the corresponding contacts at $j$.
For each $b=1,2$ the triple $P,X_b,Y_b$ can separate only at $j$.
The last two agree on $S$, the first two agree at $k$, and everywhere
else outside $S\cup\{j,k\}$ the three avoid zero. Hence $P(j)$ must
differ from both $X_1(j)$ and $X_2(j)$. Those two are the two nonzero
symbols, while $P(j)$ is nonzero. This is impossible.

**Sharing forces a common word.** Relative to $q$, the zero sets of
$P,Q$ are $S\cup\{k\}$ and $\{k\}$. Since $k\notin J(q)$, any other
extension using this same $k$ has the very same $Q$. For every
$j\in J(q)\setminus S$, the triple $P,Q,Y_2$ must separate at $j$
by the same argument. Thus $P(j)$ is the unique nonzero symbol different
from $Q(j)$. This statement is independent of the normalization on $S$.

**Three uses are impossible.** The extendible triples at $q$ are disjoint
by [the anchor theorem](Anchored.lean). If three use $k$, consider their
three distinct words $P_1,P_2,P_3$. On each of the three triples the
other two words agree, being opposite the common $Q$. At $k$ they are
all zero, and everywhere else all three avoid zero. This violates
trifference.

Choosing one extra direction for each of $t$ triples therefore requires
at least $\lceil t/2\rceil$ distinct positions outside $J(q)$. Counting
the $2d$ original contacts, one $P$ per triple and one $Q$ per used
extra position gives the word bound. All these words are distinct by
their zero sets, with the two contacts at each original direction
distinct by definition.

## Matching construction

Take $\lfloor t/2\rfloor$ double blocks, one single block if $t$ is
odd, and $d-3t$ spare blocks. A word is specified by a home block and
one row of its table. For another block, use that other block's pattern
if the home comes earlier and the row sign is 1, or if the home comes
later and the row sign is 2. Otherwise interchange 1 and 2 in the pattern.

The double block has pattern 1112221 and the following fifteen rows.

| Sign | Home rows |
|---|---|
| 1 | 0121111, 2011111, 1201111, 1110212, 1111021, 1112102, 2222220 |
| 2 | 0212222, 1022222, 2102222, 2220121, 2222011, 2221201, 0001110, 1110000 |

The single block has pattern 1111 and uses the eight rows and signs
in [Sharpness.md](Sharpness.md). The spare block has pattern 1 and
two copies of the local row 0, one of each sign. These copies give
distinct full words since a spare block always has another block in
the stated range. Different homes have different zero locations.

Within each table every three distinct row indices separate. Each row
has a zero, and each same-sign pair separates against both the incoming
pattern and its opposite. These finite facts can be checked directly
by [shared.py](shared.py). They suffice by the three-home argument in
[Sharpness.md](Sharpness.md). In particular the two incoming patterns
at a given home are either identical or opposite in every coordinate.
For three homes the parity argument forces at least one opposite pair.

At the zero mask the double block has six paired positions, the first
six. Changing the first or the second triple to 111 gives three paired
directions there together with the seventh position. Thus two extensions
share one position. The single block contributes three paired directions
and one extension, and each spare contributes one paired direction.
Other homes introduce no additional zero at a position in this block.
Adding lengths and row counts gives both claimed minima. Any additional
extension would violate the strictly increasing word bound.

## Verification boundaries

Run `python3 -B -O shared.py` in this directory. It checks all three
tables, every permitted $t$ through $d=16$, and maximum $t$ through
$d=31$. It also enumerates all alternate masks on all paired triples
for every permitted $t$ through $d=10$ and for maximum $t$ through $d=12$.
The all-parameter conclusion relies on the argument above.

The contact framework and the disjointness bound come from
[Bhandari and Khetan, §3](https://arxiv.org/pdf/2611.33212v1).
The twin obstruction is credited to the
[3 December Agentic Information Theory note](https://github.com/gokhanmergen/agentic-information-theory/blob/a23f0409429968c282919a89ebc9b1982f35cec7/attempts/list-decoding-zero-error-capacity/2026-12-03-codex-scheduled.md).
The two-cost question is a further local extremal problem. We do not
claim historical priority or a bound on the exponential growth of codes.
