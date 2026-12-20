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
