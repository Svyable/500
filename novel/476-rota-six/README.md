# Atlas 476 · Rota’s basis conjecture in rank six

**Lean theorem for a class of arbitrary matroids.** Given a four-row layout
satisfying the two tests below, three of those rows can be frozen. In the
fourth row only a single swap through a specified column is needed, if any.
The last two rows can then be permuted to make all six columns bases.

The full rank-six conjecture remains open here. The theorem requires no
representability, field assumption, external certificate or lower-rank result.

## Statement

In [Rota.lean](Rota.lean), the matroid is a Mathlib `Matroid (Fin 6 × Fin 6)`.
Elements are labelled occurrences. Each of the six disjoint rows is a basis
(`Rows`). Parallel occurrences in different rows are allowed. Number rows and
columns from 0 through 5. Fix a permutation in each of rows 0 through 3
(`Layout`), a pivot column c, and one of those four rows r.

Write X and Y for rows 4 and 5. For each column j the four entries already
present give a prefix P. In its 6 × 6 board, the pair (x,y) is an edge
exactly when P together with X[x] and Y[y] is a basis. Check the following.

1. **Six starting boards.** On each board separately, partition X into
   two triples and Y into two triples. Both corresponding 3 × 3 blocks
   must consist entirely of edges. The partitions can vary by column.
   Extra edges are allowed. This is `Blocks`.
2. **Five possible partners.** For each k different from c, temporarily
   swap the entries in columns c and k of row r alone. At c, each of
   the six Y entries must extend the new prefix to an independent
   five-set. At k, at least four of the X entries must do so. This is
   `Nearby`. These are tests on five elements, with no conditions on
   complete blocks after the swap.

The theorem `rota_nearby` produces a partner k, possibly c itself, and
permutations p and q for X and Y. It concludes `M.IsBase` on the six
explicit occurrences of **every** final column. Row permutations ensure
all 36 occurrences are used exactly once. The swap row and pivot are
chosen before the partner. Only six layouts, including the starting
one, occur in the conclusion.

## Why the repair works

**First classify failure.** For the six original boards, `failure_iff`
proves both directions of the following statement under test 1. There
is no completion exactly when there are common balanced binary labels f
on X and g on Y and a six-bit word v with an odd number of ones such that

$$
  (x,y) \in B_j \quad\Longleftrightarrow\quad
  g(y) = v_j \oplus f(x).
$$

Thus even one edge outside those blocks breaks this obstruction. In
the reverse direction the two selected bit strings would each have
three ones, so their difference cannot have odd weight.

The forward proof uses Hall’s theorem twice on the bit strings. If no
partition occurs four times on one side, a deficient set of four
columns is impossible. Each omitted slot in a deficiency of five or
six columns contributes its number of mismatches beyond four. The
total cost of a failing request is at least two. Over all 64 requests
the cost is 48 per side. Over any translate of the 20 balanced requests
it is at most 24 per side. These bounds find a common feasible request
when neither side has a repeated partition of multiplicity four, or when
only one does. For a side with four repeats, majority alignment permits
every balanced request around one centre. A differing partition lets
one reverse a coordinate of that centre. The balanced layers then
intersect. Finally `rigidity` pins a single extra edge using value swaps
within halves. All finite bit counts use kernel reduction.

**Then use the matroid.** Suppose the original layout fails. Freeze the
three entries at c outside row r. They are independent. Extend them
greedily by three elements of the X basis. Two of these have the same
f label. Retain that pair and the frozen triple, and augment from row r.
This is `frozen_three`. The resulting entry comes from a partner k. It
cannot already be in c. Otherwise a Y entry excluded by both members
of the pair would extend the original prefix independently, and
augmentation from the new basis would allow one of the two forbidden
pairs.

After the swap, `byPair` shows that every Y entry has at least one member
of the retained pair as a neighbour. At k the four usable X entries meet the other
half, so choose one and extend it by a Y entry. The four untouched boards
still have their common partitions. The lemma `two_open` chooses signs
on the four unchanged columns, pins the partner edge and fills c with
one member of the pair. This proves `repair_usable`. The lemma
`usable_of_nearby` discharges the availability requirements by ordinary
matroid augmentation from test 2.

## Other entry points

| Theorem | Result |
| --- | --- |
| `failure_iff` | Exact fixed-layout obstruction, valid for arbitrary boards satisfying test 1 |
| `two_open` | Four common partitions, a single prescribed partner edge and a two-entry choice at the pivot |
| `one_change` | Given a basis completion using x, replace Y by any other prescribed X entry z, keeping x and at least three prefix entries |
| `rota_five` | Six initial block checks suffice if every prefix extends independently by any one X or Y entry |
| `rota_local` | Earlier sufficient condition using full blocks before and after every swap through the pivot |
| `rota_six` | Global version when all 1,296 prefixes have blocks, via propagation of common partitions and basis exchange |

## Exact example over the field of order 11

[example.py](example.py) checks an explicit 36-vector input by modular
Gaussian elimination and exhaustive matching. This example is a separate
computational check. The Lean proof is independent of it.

All six input rows are bases. The identity layout has three reversed and
three aligned boards with no extra edges. The last two rows alone cannot
complete it. Every one of the four choices of r satisfies test 2 at pivot
0. Exactly 12 of the 20 nonidentity swaps across those choices work.

In particular, swap columns 0 and 3 of row 2. Only X indices 1, 3, 4 and
5 are usable at the partner. This achieves the threshold four and leaves
two empty rows on its board, ruling out the earlier full-block condition.
The following permutations give six bases.

| Row | Indices in final column order |
| --- | --- |
| 0, 1, 3 | 0 1 2 3 4 5 |
| 2 | 3 1 2 0 4 5 |
| 4 | 0 1 3 4 2 5 |
| 5 | 0 3 1 4 2 5 |

## Scope and comparison

A counterexample would have to evade these tests for every allowed
layout, row ordering and pivot. They are sufficient conditions. Even six
parallel copies of a single basis can fail the block test everywhere,
because a fixed independent four-entry prefix leaves only two usable
basis directions. Such an instance has an easy cyclic solution. A general
proof needs a way to cover cases with sparse boards too.

The [rank-five manuscript](https://aixiv.online/abs/2612.03914) reports
a propagation-certificate argument for five bases. Its certificates
are not replayed or imported here. Ercan’s
[dimension and characteristic p results](https://arxiv.org/abs/2612.11136)
also include common-flag and representability results. Neither source
serves as a proof premise. Bradshaw’s
[bipartite transversal paper](https://arxiv.org/abs/2002.10014) gives
background on the half-degree obstruction. Our matching classification
is restricted to the stated two-block hypothesis at size six. No claim
of priority or unrestricted minimum-degree classification is made.

## Replay

Run `bash check.sh` in this directory with elan and Python 3.10 or later.
Lean 4.36.0 and the Mathlib revision are pinned. CI treats warnings as
errors, rejects proof placeholders and native decision shortcuts, checks
the public axiom reports against `propext`, `Classical.choice` and
`Quot.sound`, then runs the independent example.
