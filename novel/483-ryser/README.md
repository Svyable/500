# Atlas 483 · Odd-order Latin squares

[ProofAtlas, Dec 17 edition](https://www.proofatlas.ai/open-problems/) asks whether
every odd-order Latin square has a full transversal. The unrestricted question
remains open here. This folder proves a sufficient condition in all odd orders
and formalizes a counterexample to the historical parity conjecture.
[Wanless, A survey of Latin squares with transversals, p. 172](https://mfoi2017.math.md/files/qrs/v15-n1/v15-n1-%28pp169-190%29.pdf#page=4)
records that the parity conjecture already has counterexamples. No priority claim.

## Positive case

Fix any column order p. For each symbol s draw an edge i—j when the cell
in row i and column p(j) contains s and i differs from j. Each symbol may
use its own bipartition. If all these graphs are bipartite, the cells
(i,p(i)) form a transversal in odd order (Ryser.odd_reordered).

Indeed, each symbol sends rows bijectively to column positions. A missing
diagonal symbol would exchange its two colour classes, forcing even order.
Every symbol therefore occurs, and there is room for each exactly once.
The remaining obstacle is that an odd cycle of length at least three can
absorb the parity imbalance. We have no universal choice of p avoiding these
cycles. The condition is sufficient and may discard valid transversals.

## Counterexample

Ryser.exact_seven proves that the explicit square seven is Latin and has
exactly 28 transversals. Ryser.parity_false refutes the assertion that the
count always agrees with the order modulo two. Ryser.seven_witness uses
the positive theorem on that same square with column order 0,3,2,6,1,4,5
and seven explicit colour masks.

A transversal is a list of columns in row order. Both the columns and the
corresponding symbols must be permutations. Ryser.exhaustive proves the
search membership equivalence for arbitrary orders. For seven the kernel
checks distinctness of the results and their length. No uniqueness of
search paths is assumed.

Run `bash check.sh` here with elan and Python 3. The script builds Lean
4.36.0 with warnings fatal, replays the module, checks types and axioms,
requires rejection of count 27 and separately counts all 7! permutations.

## Column exchanges and the limits of the colouring test

A hole is a symbol absent from the selected cells. The count is exactly
the order minus the number of distinct selected symbols. A step exchanges
the columns assigned to two distinct rows. Walk allows any finite number
of steps with nonincreasing hole count. It even allows the set of missing
symbols to change. This includes all swaps preserving the previous support.

### A universal obstruction

In any Latin square, immediately before the last swap to a transversal
there are exactly two holes (Exchange.last_swap). Read the rectangle
backwards from the full transversal. The two crossed cells cannot contain
either of the two removed symbols by row and column uniqueness. All other
symbols are still present. Hence no walk starting at one hole can finish.

Yet every one-hole state has a neutral move (Exchange.neutral). Pick one
of two rows showing a repeated symbol. Swap with the row whose assigned
column supplies the missing symbol in the chosen row. At most one old
symbol disappears, even when the other row was the second copy. Zero
holes would contradict the last-swap theorem. The unique hole therefore
changes. Exchange.mobile_trap proves this at every reachable state.

### Sharp odd-order examples

* Order five is minimal for failure of Walk. Exchange.smaller handles every
  valid order in every Latin square of orders one and three. On five,
  Exchange.two_states gives the entire reachable set from the identity.
  The only nontrivial move exchanges rows 0 and 1, then back again.
  Exchange.escape and Exchange.two_insufficient give the shortest unrestricted
  escape, swapping row pairs (0,1), (0,2), (0,4). The hole sets are
  {1}, {0}, {0,4}, and empty. One extra hole is necessary and sufficient.
  Even allowing a simultaneous permutation, any nonidentity first move
  retaining every old symbol must move at least four rows. Four suffice
  to finish (Exchange.four_required and Exchange.four_suffice).
* Order seven is minimal among odd orders for a transversal to fail the
  colouring test. In Small.lean, each symbol permutation has exactly one
  fixed point on a transversal. Through order five the remaining cycles
  must be even. Exchange.small_converse supplies the colourings. In hard,
  every transversal has a monochromatic directed triangle off the diagonal
  (Exchange.unavoidable). Thus **no** column ordering can meet the earlier
  sufficient condition (Exchange.no_bipartite_order). This square differs
  from seven in the parity example. Independent enumeration finds 14
  transversals in hard.

These are counterexamples to repair strategies. Both squares have full
transversals. A proposed general repair must allow temporary losses or
larger moves, and must tolerate odd cycles even at a successful endpoint.
Whether a bounded temporary loss suffices in all odd orders remains
unproved here. No priority claim is made.

The same check.sh now replays all four Lean modules and audits 20
declarations. It also demands rejection of a four-to-three changed-row
claim and runs replay.py independently of the Lean search.

## Borrowing one hole

**Question.** For every odd-order Latin square and every column permutation
with exactly one missing symbol, does a finite sequence of transpositions
reach a transversal while every prefix has at most two missing symbols?
The unrestricted statement remains open here. A square with no one-hole
start would satisfy this formulation vacuously. A proof of Ryser via this
route would also need existence of a transversal or a one-hole start.

### Kernel theorems

All names below are in `Ryser.Exchange`. The distance counts rows on which
two column permutations differ. It is not the minimum number of swaps.

| Declaration | Hypotheses | Conclusion |
| --- | --- | --- |
| `radius_six` | One hole, some transversal at distance at most six | At most five swaps |
| `radius_five` | At most two holes, some transversal at distance at most five | At most four swaps |
| `through_five` | Odd Latin order at most five, one hole | At most four swaps, no target assumed |
| `sharp_five` | The original order-five trap at the identity | Exactly three swaps suffice and two cannot |
| `overlap_repair` | Order seven, one hole, a transversal sharing any selected cell | At most five swaps |
| `hard_repair`, `seven_repair` | Any one-hole start on the respective square | At most five swaps |

`Repair.path` gives an ordinary list of moves within the bound, a full
transversal at the end, and validity and the ceiling at every prefix.
The distance theorems do not require Latinness or parity. They apply to
any square with the stated start and target. They guarantee reaching a
transversal, possibly before reaching the supplied target.

### Descent proof

Fix a target. For each missing symbol, take its target row and find the
row currently holding that row's desired column. Swapping them installs
the symbol, disturbs no agreed row, and strictly reduces the distance.
With one hole, losing up to two old symbols is affordable.

With two holes there are two candidate swaps. If each produces at least
three holes, each loses two distinct old symbols and leaves the other
hole open. The candidates cannot be the same unordered pair, since that
would fill both holes. Together they lose at least three distinct old
symbols. All five symbols, including the original two holes, must occur
on target rows that disagree with the current permutation.

At distance five this exhausts the target symbols on those rows. The
blocked pairs must share a row. Four different endpoints would require
a fourth distinct lost symbol. At the two untouched disagreement rows,
both current symbols therefore have copies on agreed rows. Swapping
these two rows is safe. It also fixes at least one of them. Otherwise
the two columns they need, the two columns requested by the blocked
swaps, and their own two columns would require six disagreement rows.
This is `detour`. Induction now finishes since permutations cannot
disagree at exactly one row. At six disagreements with two holes, the
five-symbol argument no longer exhausts the available symbols.

`Five.lean` orders the columns by the first row, then the rows by the
new first column. The kernel checks all reduced order-five possibilities
with early row and column distinctness checks and a finite menu of
transversal witnesses. The inverse permutations transport the result
back to the actual square. `Seven.lean` gives seven witnesses through a
single row in each example. One agrees with the given start in that row.

### Independent order-seven computation

`check7.cpp` checks the overlap hypothesis for all order-seven Latin
squares up to the following reductions. Order two chosen rows first.
Rename symbols so the first row is the identity. The second is a
derangement. Relabelling columns and symbols together conjugates it to
one of four cycle types, 7, 5+2, 4+3 or 3+2+2. The representatives send
0 to 1, so sorting the remaining rows by column zero preserves both.
These relabellings transport selected cells, transversals and hole counts.

The program enumerates the remaining entries using row and column masks.
It marks all cells on transversals, then searches for permutations avoiding
all marked cells. A fully marked row or column immediately rules those out.
Across 219,584 completions, there are 25,168 avoiding permutations and
none has one hole. These counts include equivalent squares. This is
finite computational evidence for order seven. The C++ computation and
its normalization argument are outside the Lean proof.

Run `bash check.sh` here with Lean 4.36.0, Python 3 and a C++17 compiler.
The checks include kernel replay, statement checks, the axiom audit, and
an additional negative control lowering the three-swap witness to two.

## Duplicate symbols and a sharp failure of strict descent

`seven_bridge` assumes an order-seven Latin square, any transversal and
any valid one-hole start. It proves repair in **at most eight swaps**.
There is no initial agreement hypothesis. The result can finish at a
different transversal. `six_bridge` allows two initial holes and at most
six disagreements in order seven, with seven swaps available.

The existence of the supplied transversal is a genuine premise. The
previous C++ enumeration remains separate. Neither unrestricted repair
nor unrestricted Ryser follows from this result.

### What breaks at six

`minimum_distance` proves in all orders that a nonterminal state with
at most two holes and no legal strict improvement toward a chosen
transversal must have two holes and at least six disagreements.
`sharp_block` attains both bounds on the odd Latin square `hard`.
No single swap finishes, even at another transversal. The example
is minimal in disagreement count and in odd order for this rule.

The following path in `plateau` starts with one hole and ends at
`goal7`. Row indices start at zero.

| Swap | Disagreements | Holes |
| --- | ---: | ---: |
| Start | 7 | 1 |
| 1,5 | 6 | 2 |
| 4,6 | 6 | 2 |
| 0,6 | 4 | 1 |
| 2,4 | 2 | 2 |
| 3,5 | 0 | 0 |

The second move keeps the same distance. Strict descent fails, but the
two-hole budget survives. The example does not rule out a better first move.

### Why the order-seven bridge works

Assume a failure with seven swaps available and distance at most six.
At distance five or less the earlier proof already finishes. A legal
strict improvement would also finish within budget. Both direct
installations of missing symbols must therefore be blocked.

1. Each endpoint of a blocked installation carries a singleton symbol.
   With a second copy available, adding the missing symbol compensates
   for the loss. The two installations use at least three different
   rows, since swapping a common pair would install both holes.
2. Choose two disagreement rows whose deletion leaves all five present
   symbols represented. This is possible by discarding repeated copies
   twice, retaining the unique agreed row each time.
3. Exchanging these free rows is legal. If it does not lead to a repair,
   the same holes and same disagreements remain. The three singleton
   rows above must still be singletons. Otherwise a previously blocked
   installation would now work. Thus the two holes and three protected
   symbols leave only two symbols available for the free rows, before
   and after exchanging them.
4. Latin row and column uniqueness forbid either crossed cell from using
   either removed symbol. Hence the free pair starts equal and switches
   to the other symbol. A free row cannot have two possible free partners,
   since the two crossed cells in its row would then be equal. The
   surviving third copy of the pair's symbol must consequently be on the
   unique agreed row. Repeat after the exchange. That same agreed cell
   would have to carry the other symbol, a contradiction.

The proof tracks the remaining swap allowance explicitly. A direct
improvement followed by the old descent needs five swaps. Two additional
exchanges suffice for the contradiction, and the initial one-hole move
costs at most one more.

### Results independent of order

`spare_install` proves that installing a missing target symbol at a pair
touching a duplicate cannot increase the hole count. `spare_seven`
therefore reaches a transversal in six swaps from distance at most seven
with one hole and such a pair. `triple_seven` also allows the repeated
symbol on a third row immediately before or after the pair in the target
column permutation. Installing two target cells disturbs just three rows,
one with a repeated symbol, so at most two holes remain. These hypotheses
are sufficient conditions. More than two symbols can remain available in
the counting argument at larger orders.

## Successive exchanges and the first failure of nonincreasing distance

Fix a transversal t. In addition to the two-hole ceiling, require each
swap to leave the distance to t unchanged or decrease it. Any transversal
is a successful endpoint. Call this condition `Descent`. It permits
arbitrarily many neutral steps. Initial permutations may have zero, one
or two holes.

**The first odd order where this rule can fail is nine.** Lean proves
both directions. The counterexample starts with two holes. The original
one-hole question allows distance increases and remains open here.

### Why neutral steps suffice through seven

`Basin.lean` gives a criterion valid at any order. A basin consists of
valid nonterminal permutations within budget. No legal step reduces
distance and every legal equal-distance step stays in the set.
`Locked` means membership in such a set. By `basin_criterion`, every
valid start within budget admits a finite descent exactly when there is
no locked state. For the difficult direction, take a least-distance
failure. All failures at this distance form a basin, since a successful
tail could be prefixed by the step leading to it.

`Bridge.lean` applies the duplicate argument to locked states as well
as bounded repair failures. A locked state at order seven has at least
six disagreements, so at most one row agrees. Two free rows can be
exchanged inside the basin. Before and after the exchange, a third copy
of the repeated symbol would have to sit on an agreed row, forcing
incompatible values there. This argument also covers zero agreed rows.
`small_descent` in `Nine.lean` combines the contradiction with the
minimum distance bound for smaller odd orders. A supplied transversal is
a hypothesis throughout. The earlier eight-swap theorem is retained.

### Arbitrary orders

For each missing symbol, its target row and the row holding the required
column must carry singleton symbols inside a basin. `Persistence.lean`
tracks those constraints in two ways.

* `persistence` preserves both cells and their singleton status through
  any finite sequence of free exchanges on disagreement rows. Every
  currently selected symbol must have a copy outside each exchanged pair.
* `regenerate` shows that installing a missing symbol from a repeated
  row within the disagreements displaces exactly the other row's old
  symbol. Its target request forces two singleton endpoints. `relay`
  preserves both endpoints of the unspent request when the move avoids
  them and forbids the opposite crossed cell from using either protected
  symbol. The endpoint pairs may overlap, so this does not assert strict
  growth of the number of protected rows.

### The order-nine square

In `nine`, the target columns are 2,3,4,5,0,1,6,7,8. The identity and
the exchange of rows 0 and 1 are six disagreements away. Both miss 0 and
1. Their repeated symbols alternate between 6 and 7, backed by two
different agreed rows. `pocket_basin` checks every exchange from both
states. Even a sequence of neutral steps cannot escape toward this target.

Allowing a distance increase gives the following path from the identity.

| Swap | Missing symbols |
| --- | --- |
| Start | 0, 1 |
| 0, 6 | 0 |
| 0, 2 | 0, 2 |
| 0, 3 | none |

`exact_three` proves three swaps necessary and sufficient. The first
swap increases distance from six to seven. Reversing that first swap
shows how a one-hole start can enter the basin, but it has other choices.

Independent Python replay checks both graphs and tests all 9! starts.
This particular square has 226 transversals, and every one of its 8,492
one-hole starts agrees with some transversal in at least three rows.
That enumeration is external to Lean. The six-row repair theorem applies
to each such agreement witness. No priority claim is made.

## Seven disagreements and changes of target

`Ryser.Exchange.internal_seven` works in every order. Given a valid
one-hole state and a transversal differing in at most seven rows, if both
copies of the repeated symbol disagree with the target, there is a repair
in at most six swaps with at most two holes throughout. The final
transversal may differ from the supplied one.

Install the missing symbol. If this fails to yield a short route, the new
state is blocked at six disagreements. The donor can exchange with either
old duplicate row without losing any current symbol. In `forced_cross`,
the two missing requests and the owners of the three movable columns would
require seven distinct disagreement rows unless the target crosses the
two duplicate rows. Apply this in both directions. Exchanging those rows
in the original state fixes two disagreements and leaves at most two
holes. The radius-five theorem finishes.

`Reach` allows arbitrary finite excursions under the hole ceiling.
`Stranded` assumes a valid capped state with no repair of any length.
If a transversal exists, `global_minimum` minimizes disagreement jointly
over reachable states and all transversals. Every minimizing pair is
locked, has two holes and differs in at least six rows.

* At one hole and distance at most seven, `anchor` forces every such
  target to agree on exactly one of the duplicate rows.
* At one hole and one above the global minimum, `halo` protects both
  endpoints of the missing request and all their immediate outside
  neighbors in the column cycle. Each protected row carries a symbol
  appearing exactly once.
* Installing that request attains the minimum. For every target attaining
  it there, `protected_overlap` forces the requests for both displaced
  symbols to avoid the donor and both old duplicate rows. The two pairs
  may overlap. The walk to the one-hole state need never preserve distance
  or a particular target.

In the nine-row example, `retarget` certifies descent to the alternate
transversal on the same three swaps. Distances to it are 4, 3, 2, 0.

The unresolved seven-row case has one duplicate row already fixed.
There is no proof here that every one-hole component comes within one of
the minimum at a one-hole state, or that the joint constraints are
inconsistent. Unrestricted two-hole repair and Ryser's conjecture remain
open here. Replay with `bash check.sh` including the negative control
that tries to widen the seven-row hypothesis to eight.

### Sharpness without Latin laws

For arbitrary square arrays **with a transversal**, `through_seven`
proves repair in at most six swaps in every order at most seven.
If seven rows disagree, all rows disagree and the duplicate is internal.
In contrast, `sparse_failure` proves an order-nine **non-Latin** failure
with the identity transversal and exactly seven disagreements. This is
the smallest odd order for failure under the relaxed hypotheses. Six or
fewer disagreements are impossible for a failure by `radius_six`.

The start columns are 1,2,0,4,5,6,3,7,8. The selected symbols are
7,3,5,0,1,2,4,7,8, so the repeated symbol has one copy already fixed.
All diagonal entries equal their row indices. Every remaining cell is 7.
The kernel checks a closed list of 44 states, each nonterminal, including
all swaps within the cap regardless of distance. Induction excludes
repairs of every finite length to **any** transversal. Python separately
checks equality of the list with the reachable component. The example
rules out extending the counting proof unchanged to arbitrary arrays.
It supplies no Latin counterexample.

`same_orders` supplies a Latin completion of both prescribed orders.
With every selected starting cell and every identity cell unchanged,
the exchanges (0,3), (1,8), (2,6) now give a transversal. The second
exchange temporarily breaks agreement in row 8. The two orders and
their symbols alone therefore fail to determine repairability across
arbitrary arrays.

## A stronger question about prescribed endpoints

Conjecture for odd Latin squares of order at least three. From **every**
valid order with at most two holes, can we reach a transversal by changing
the order in stages, each time keeping a common partial transversal of
size at least n−3? The shared cells may change at every stage. This is
`Slide` in Shared.lean. It implies the one-hole repair conjecture by
`Slide.lift`. Both questions remain open here.

For example, replacing one cell of a partial transversal of size n−2
leaves n−3 independent cells. Complete each intermediate partial
transversal to a column permutation by pairing its unused rows and
columns arbitrarily. It has at most two holes. The common cells give
exactly the hypothesis needed by the following construction.

* `Route L t p d` requires arrival at the prescribed order t within d swaps
  under the two-hole ceiling. No intermediate distance bound is imposed.
* `shared_three` realizes each stage with at most max(0, distance − 1)
  swaps in arbitrary arrays. Keep the agreed cells. If they omit three
  symbols, install one of those used by the target. At most two symbols
  now remain uncovered, so ordinary permutation sorting is safe.
* `shared_four` allows a fourth uncovered symbol if the start has one
  hole and the destination uses that symbol. Install it first.
* `first_switch` gives a necessary condition for the stronger method
  to fail on a repairable Latin instance. Along a successful repair take
  the first step entering the set admitting a Slide. The old two holes
  must be precisely the crossed entries, and the new two holes precisely
  the old entries. This follows from row and column uniqueness. Whether
  every such boundary can be bypassed remains unresolved.

### A sharp four-swap detour

`rotation` connects **any two one-hole orders related by a three-cycle**
in Latin squares through order seven. No transversal is assumed. The
following proof explains where the order bound enters.

Write the requested columns at rows a,b,c as p(b),p(c),p(a).
If a swap inside the triple is legal, two swaps suffice. Otherwise each
of the three old symbols occurs once, and the missing symbol is absent
from the whole three-by-three block. The destination has the same hole.
Latin uniqueness forces each new entry to equal the old symbol from
the opposite row. For example L(b,p(c)) equals L(a,p(a)).

For each of the three rows find the column supplying its missing symbol.
Their three owners are distinct and external. If the supplier j for a
has a duplicate, use the swaps (a,j), (b,c), (a,c), (c,j). The first
installs the missing symbol, the second restores the old symbol at a,
and the last two complete the rotation. The other copy backs up j.
Cyclic relabeling handles the other two suppliers.

Thus failure forces six singleton rows (`six_forced`, any order).
The duplicate pair needs two more rows. In `hard`, `tight_rotation`
proves that four swaps are necessary and sufficient for the orders
0,1,5,6,3,4,2 and 1,6,5,0,3,4,2. Every legal first swap increases
distance. This is an obstruction to monotone routing to a prescribed
one-hole endpoint.

Independent Python replay checks the four-swap minimum. It also groups
all capped orders by shared cells covering n−3 symbols and finds a
transversal in every component on three individual squares. The counts
are 107 orders on five, 2,336 on hard, and 71,518 on nine. These are
finite tests external to Lean, with no claim about all squares of those
orders.

### Four swaps fail in larger odd order

`exact_six17` in Seventeen.lean gives a Latin square of order 17 with
one-hole orders differing by a three-cycle whose exact routing cost is
**six**. Both miss 4. The start is the identity. The goal assigns
columns 1,2,0 to rows 0,1,2 and fixes the rest.

Color an order by whether it has at least one of the three requested
assignments. The radius-two neighborhoods of the two endpoints have
opposite constant colors. Padding shorter paths with identity operations
and reversing the last two swaps excludes every route of length at most
four. Each proper exchange reverses inversion parity (`swap_parity`).
The endpoints have equal parity, so a budget of five reduces to four
by `Route.trim`. A witness is (4,9), (2,15), (0,1), (1,15), (2,15),
(4,9). Python independently finds disjoint radius-three and radius-two
neighborhoods and intersecting radius-three neighborhoods.

This refutes the uniform four-swap strengthening for prescribed one-hole
destinations. The example below tests the next possible even budget.

### Eight swaps are necessary at order 21

In `TwentyOneCore.lean` use the displayed square, start at the identity and request
columns 1,2,0 in the first three rows, leaving the rest fixed. Both endpoints
miss only 20. Every intermediate order must have at most two holes.

Use one bit of the column assignments. The bit is set if at least one of the
three requests is met, with three exceptions. Clear it on (1,7,2) and
(15,2,6), and set it on (7,3,2). On the entire radius-three ball from the
identity the bit is clear. On the ball from the goal it is set. The check
uses unordered swaps and a single identity for padding. Only a last swap
touching the three rows can change the bit.

A path of length at most six would have a midpoint in both balls. `TwentyOne.lean` verifies each row of the cut in the kernel. Seven
proper swaps have odd parity, whereas the requested rotation is even.
Eight swaps suffice, in zero-based row indices, as follows.

    (3,16) (16,20) (0,9) (1,2) (2,9) (0,9) (16,20) (3,16)

`check21.py` independently enumerates all 210 transpositions at each step.
The two balls contain 7,291 and 7,610 orders. Even their projections onto
the first three assignments are disjoint.

This disproves a uniform six-swap bound for prescribed one-hole rotations.
Minimal order, a uniform eight-swap bound, Slide, unrestricted repair and
the odd-order transversal conjecture remain open here.
