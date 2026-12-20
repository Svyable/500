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
