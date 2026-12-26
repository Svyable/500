# Finite incidence balance

This is an original narrow formalization of a reusable certificate inspired by
Emma Vine's [group-transversal construction](https://github.com/emmavine/asymptotic-combinatorics/tree/391ffad8f74b535e85ff528282747e23893ba983/group-transversals).
The exact donor statement is [Challenge.lean at the pin](https://github.com/emmavine/asymptotic-combinatorics/blob/391ffad8f74b535e85ff528282747e23893ba983/group-transversals/lean/Challenge.lean):
`Groups.IsCompletion`, `Groups.Gaps`, `Groups.SumBalanced`, `Groups.ProdBalanced` and
`Groups.TheoremBalance`. The chromatic reduction is in
[Groups/Final/Chromatic.lean](https://github.com/emmavine/asymptotic-combinatorics/blob/391ffad8f74b535e85ff528282747e23893ba983/group-transversals/lean/Groups/Final/Chromatic.lean).
Both the donor root and its group-transversal subproject carry Apache-2.0 licenses.
No donor proof source was copied.

## Exact interface

For finite labeled edges with a finite vertex universe, for each class the
signed weight of its incidence multiplicities is exactly the sum of edge
weights. A prescribed target minus actual load gives an exact boundary charge.
If all edge charges vanish, exact completion forces zero target charge.
A separate local necessary condition: every edge must have at least one class
where none of its incidences is forbidden.

The additive group-table consumer uses names (row, column, symbol), with
negative symbol valuation. Each edge balances. Its exact completion implies
the donor's additive gap balance (with no large-order premise). This is only
a necessity theorem, not a replacement for the donor's large-order sufficiency.

## Actual small-table controls

For the order-three cyclic group, remove the diagonal, and give class i the
three forbidden names of cell (i,i). These gaps satisfy the donor's numerical
conditions with K=1 and every class is balanced. Nonetheless edge (0,1),
whose symbol is 1, is blocked in every class: row0 forbids it in class0,
column1 in class1, symbol1 in class2. An actual full-table completion exists
(color = column minus row). Both checks are kernel proofs. This does not
contradict asymptotic sufficiency with its large-order hypothesis.

The module does not claim the full group-transversal theorem, novelty of the
classical obstruction, or an independently replayed proof of the donor.
