# Three offline labels, three requests, exact ratio 5/6

A finite case of [ProofAtlas random-order online matching](https://www.proofatlas.ai/open-problems/).
The number of requests and offline labels are both three. Empty and repeated
rows are legal. All six orders of request indices have equal probability.
No restriction on row size or existence of a perfect matching is imposed.
This does not determine the ratio for arbitrary sizes.

## Policy

Shuffle the three offline labels once. Take the first available neighbor
in that priority order, with one exception. On the second arrival, first
try neighbors absent from the first row. Every such label is still free.
If there are none, use the ordinary priority rule.

Plain random priority alone achieves 89/108 in its worst case on these
graphs. The one change buys exactly 1/108.

## Adversary

For each ordering a,b,c of the labels, use neighborhoods {a}, {a,b},
{a,b,c}. Choose the ordering uniformly before the independent arrival
permutation. Each graph has a perfect matching. Partition the 36 worlds
by first observation. For each first action partition again by the second
observation before maximizing the second action. The final action may
use all three rows. The resulting upper bound on total matches is 90.
A deterministic online policy is a table on prefixes, since previous actions
and private state can be reconstructed from the prefix after fixing the seed.
An invalid choice means pass. Visible request names, if present, can be
independently shuffled by the adversary. Condition on their sequence along
with the seed.

## Statements

* `Three.five_sixths` gives a six-seed policy on all 512 graphs and,
  for every finite list of deterministic seeds, a fixed perfect graph
  attaining the upper bound. Repeated seeds allow rational weights.
  Payoffs sum over six arrival orders, so the comparison against
  5 times OPT per seed is precisely 5/6.
* `Three.upper` bounds every deterministic action table directly on
  the six hard graphs. Hence averaging against any coin law preserves 90.
  `Three.arbitrary_law` encodes the step to one fixed graph using only
  two laws of strict expected-value comparison. Strict inequalities add,
  and pointwise domination precludes strict improvement. The proof
  does not formalize measure theory.
* `Three.opt` is the offline maximum over three successive unrestricted
  choices, each of which can be pass or one of the three labels. Choices
  are scored only when adjacent and unused. Each matching is represented
  by its actions in row order and every scored sequence is a matching.

The input graph, arrival orders, policy, offline maximization and adversarial
worlds are defined inside Lean. No generated decision tree or solver output
is an input to the proof. The independent Python replay checks the negative
control as well. This is a finite minimax result with no priority claim.

```sh
python3 replay.py
lean -j1 -o Three.olean Three.lean
```
