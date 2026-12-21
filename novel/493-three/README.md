# One policy attains all three sharp matching ratios

In a three-by-three bipartite graph with unknown edges and uniformly random
arrival order, one policy is optimal even against algorithms told the offline
optimum in advance. This is a finite result for
[ProofAtlas random-order matching](https://www.proofatlas.ai/open-problems/).
It makes no claim to settle arbitrary sizes or establish historical priority.

| Offline optimum | Labeled graphs | Guaranteed expected matches | Best possible ratio |
|---:|---:|---:|---:|
| 1 | 33 | 1 | 1 |
| 2 | 231 | 7/4 | 7/8 |
| 3 | 247 | 5/2 | 5/6 |

The remaining graph is empty. All six orders of request indices have equal
probability, even if two neighborhoods coincide.

## Policy

Shuffle the three offline labels once. Take the first available neighbor
in that priority order, with one exception. On the second arrival, first
try neighbors absent from the first row. All such labels are still free.
If there are none, use ordinary priority. The independent replay gives
89/108 for plain random priority and 90/108 after this change.

## Upper bounds by hiding roles

Let a,b,c be a uniform permutation of the three labels, independent of
request order. Fix the algorithm's coins. Giving the algorithm the prior
and even the offline optimum is allowed.

* For optimum one, no matching can exceed one.
* For optimum two, take the empty row, {a}, and {a,b}. With probability
  1/2 the pair precedes the singleton. Even knowing the pair, the algorithm
  then risks losing the singleton with probability 1/2. Passing also loses
  a match. Expected loss is at least 1/4.
* For optimum three, use {a}, {a,b}, {a,b,c}. Each has probability 1/3 to
  arrive first. If the singleton comes first, the full row comes second
  with probability 1/2 and the two remaining labels are then exchangeable.
  Expected matches are at most 11/4. If the pair comes first, the algorithm
  risks consuming the singleton with probability 1/2, giving at most 5/2.
  If the full row comes first, a match hits the pair with probability 2/3,
  leaving at most one further match. Otherwise the remaining pair and
  singleton yield at most 7/4 by the previous argument. This gives at most
  2/3 × 2 + 1/3 × 11/4 = 9/4. Passing first gives at most two in any case.
  Averaging the three ceilings gives 5/2.

Average over the algorithm's coins and then the six labelings. At least one
fixed labeling has expected score no larger than the stated ceiling. That
labeling may depend on the algorithm but never on its realized coins.
A deterministic policy can recover its past actions and private state
from the observed prefix. If request names are visible, independently
shuffle those names as part of the prior and condition on their sequence.

## Lower bounds by a small table

Write a neighborhood as the sum of its label bits 1,2,4. Permuting rows
or labels preserves the expectation. Sort the three masks and minimize
the resulting digit string over the six label permutations. The table
lists the resulting representatives. S is the total score over all 36
pairs of priority and arrival permutations. For each row compute OPT by
taking the largest number of incidences along a permutation diagonal.
Any matching extends to a permutation if the additional pairs need not
be edges, which justifies that test.

| OPT | S | Representatives |
|---:|---:|---|
| 0 | 0 | `000` |
| 1 | 36 | `001`, `003`, `007`, `011`, `111` |
| 2 | 63 | `013` |
| 2 | 66 | `017`, `113` |
| 2 | 68 | `117` |
| 2 | 72 | `012`, `016`, `033`, `035`, `037`, `077`, `112`, `116`, `123`, `133`, `333` |
| 3 | 90 | `136`, `137`, `356` |
| 3 | 94 | `127` |
| 3 | 96 | `135`, `177` |
| 3 | 98 | `167` |
| 3 | 99 | `125` |
| 3 | 100 | `337`, `357` |
| 3 | 102 | `335` |
| 3 | 104 | `377` |
| 3 | 108 | `124`, `166`, `777` |

For example, for 137 the three first-row cases attain the three ceilings
above, so S = 12 × (11/4 + 5/2 + 9/4) = 90. The column minima for positive
OPT are 36, 63 and 90. Dividing by 36 proves all three guarantees.

## Formal statements

* `Three.simultaneous` pairs the three lower bounds with three adversarial
  distributions. Both sides sum 36 outcomes. `Three.five_sixths` states
  the unrestricted finite ratio using lists of seeds, with repetition
  allowed for rational weights.
* `Three.arbitrary_law` gives the fixed-graph step for the 5/6 ceiling
  under strict preference by expected payoff. Only two comparison laws
  are used. Strict inequalities add, and pointwise domination precludes
  strict improvement. No measure library is required.
* `Three.opt` maximizes over three unrestricted choices, each pass or one
  label. A choice scores only if adjacent and unused. Every matching can
  be played in row order and every scored sequence is a matching.

The Lean source defines all graphs, actions, arrival orders, policies and
adversarial distributions internally. It checks all 512 graphs directly,
without importing this table or a generated decision tree. The Python
replay uses sets and permutation diagonals independently.

```sh
python3 replay.py
lean -j1 -o Three.olean Three.lean
```
