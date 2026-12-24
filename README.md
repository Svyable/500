# Four colors on an arbitrary rectangle

Let F(m,n,4) be the largest number of distinct words in an m × n × 4
box for which every three distinct words have three different entries
in some coordinate. Equivalently, this is a perfect heterogeneous hash
family of strength three with three functions.

[AllFour.lean](AllFour.lean) proves the following formula as
`Trifference.ThreeBlock.Profile.exact_four_all`. Its IsGreatest statement
includes existence. Both dimensions range over all natural numbers.

| Dimensions | F(m,n,4) |
| --- | --- |
| Either dimension zero | 0 |
| Both dimensions one | 4 |
| Exactly one dimension one and the other at least two | m+n+1 |
| Both dimensions at least two | max(m+n,V(m,n)) |

Here V is a fixed-dimensional integer optimization defined below.
The [wide-rectangle theorem](Strip.md) gives the simpler exact value
12k+t−1 at (4k,6k+t) for k,t positive. At t=0 it is 12k.
For example the 4 × 100 × 4 box has maximum 105.

## Computing V with counts

A profile is a string of four digits from {0,1,2}. Its support is
the set of nonzero positions. Each possible word type consists of a
row profile p, column profile q and color i. Keep it precisely when

1. The two supports intersect in exactly {i}.
2. If pᵢ=2 then q has a single 1 at i and zeros elsewhere.
3. The same rule holds with p and q exchanged.

Give each legal type an integer count from 0 through mn. Illegal types
have count zero. For a row profile p and color i, sum the counts with
these two entries. If pᵢ=2 truncate this sum to at most one. The maximum
of the four resulting numbers is the row requirement for p. Sum those
requirements over p and require at most m. Apply the same rule to columns
with budget n. **V is the largest sum of counts passing these two tests.**

The [definition](Profile.lean) ranges over 81²·4 positions, of which
716 can be nonzero by direct enumeration. This fixed number is independent
of the rectangle. One can implement the formula with 716 count variables
and 162 capacity variables. Require each ordinary load to be at most
its profile capacity and each repeatable load to be at most mn times
that capacity. The budget sums and individual count bounds are unchanged.
The equivalence follows because a positive repeatable load needs only
one unit and the opposite side charges every occurrence to an ordinary
slot. Thus any feasible repeatable load is at most the opposite budget
for positive dimensions. The sparse implementation and variable count
are computational details outside the Lean theorem.

## Why it works

**Compression.** In a family without repeated cells, record each color
at each endpoint as absent, used once or repeated. If a different color
occurs at both endpoints of an edge, its two witnesses and the edge fail
separation. If the edge color repeats at its row, its column must be
private, since a third word in the column would fail with the repeated
pair. These give exactly the local rules. Every ordinary load requires
different symbols. This proves the two budgets in [Compress.lean](Compress.lean).

**Reconstruction.** Create the required number of symbols of each profile.
For each ordinary color assign its occurrences injectively to these symbols.
Reuse the same symbols independently for other colors. For each repeatable
color assign all its occurrences to one symbol. A same-color pair sharing
an endpoint now has two private opposite endpoints. If the pair shares
neither endpoint, a third word failing to separate the pair by rows or
columns must cross them. Its endpoint profiles both contain their color,
so the intersection rule forces that color on the crossing word. This
contradicts privacy. These tests also prevent duplicate words.
[Realize.lean](Realize.lean) proves this construction for every feasible
table, even if the assigned profiles overstate actual usage.

**Repeated cells.** A doubled cell consumes two colors privately.
The remainder must separate by rows or columns alone. The two-block
bound gives at most m+n−2 remaining words when both dimensions are at
least two. Conversely put two colors in the corner, the third down
its column and the fourth along its row. This gives m+n words. The
one-dimensional cases use the sharp two-block theorem directly.

## Prior work and scope

The [heterogeneous hashing literature](https://arxiv.org/abs/2101.02343)
includes constructions for few functions. Quinn and Benjamin's subset
graph coloring supplies the classical incidence example discussed in
[Four.md](Four.md). The distinction here is the exact optimization for
arbitrary rectangles, including repeated colors at a vertex and parallel
words, together with reconstruction from aggregate counts. Searches under
heterogeneous perfect hash families, three-function hashing, mixed
trifference and strong edge coloring did not locate this formulation.
Priority remains unconfirmed. Neither theorem resolves the unrestricted
asymptotic trifference question.

## Verification

The Lean proofs use no numerical oracle. In Svyable/500, run
`python profiles.py 4 100 --show` with SciPy installed to obtain an
example. The program checks the actual triples after solving. Solver
optimality reports are numerical evidence only. The separate
`profile_checks.py` enumerates small boxes directly.

In the standalone Palomar tree run `bash verify.sh` with the pinned
Lean toolchain. Only the independent statement file Challenge.lean
uses deliberate theorem holes for Comparator. The solution imports
the full proofs. The optional Python evaluator is independent of Lake.

This unique Comparator filename establishes a separate Palomar registration identity; all Lean source blobs are unchanged. The immutable snapshot must not be merged into main.

Credit: Quinn–Benjamin (1997), S_4(1,2), supplies the classical tetrahedral building block. The simple-cell degree-sum bound is standard. Candidate-new profile optimization and sharp wide formula; priority audit remains preliminary and no historical first is claimed.
