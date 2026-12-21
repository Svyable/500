# A seven-by-seven obstruction for random-order matching

[ProofAtlas #493](https://www.proofatlas.ai/open-problems/) in the December 19 edition.
Earlier repo notes call the problem #499. This extends [PR 221](https://github.com/Svyable/500/pull/221) beyond singletons and universal requests.

**Claim for review.** No randomized online policy in the unknown-graph,
uniform-permutation model has a worst-case ratio above 144553751/177811200
(about 0.812962013). This is an upper bound. Determining the supremum is open.
The argument below is computer assisted. The encoding of the graph as a
finite decision game is outside the Lean kernel.

## The instance

Use offline roles a,b,c,d,e,f,g. The seven requests have neighborhoods

    a    ab    ac    bd    abce    acdf    abcdefg

Request i can take the ith role, so OPT is seven. Choose a uniformly
random bijection from roles to actual offline labels before play. Independently
order the requests uniformly. If online IDs are visible, independently
rename the online roles uniformly before sampling the order. The resulting
sequence of IDs is independent of the role sequence and offline bijection.
One may condition on that whole ID sequence and on the private coins.
The policy may know the construction and the prior.

## The calculation

A world is one offline bijection and one arrival order. Keep multiplicities.
For visible history H and used mask U let V(H,U) be the largest possible sum
of additional matches over all worlds extending H. Its terminal value is zero.
If W(Hx) counts extensions after seeing x, then

    V(H,U) = sum over possible x of max(
        V(Hx,U),
        max over b in x minus U of W(Hx) + V(Hx,U union {b})
    ).

The first option always permits skipping. For a fixed deterministic policy
the same action must be used throughout each Hx group. After that action,
continuations can be chosen separately for different observations. Induction
on remaining depth gives both the upper bound and a policy attaining this
Bayesian value. This reasoning permits past-dependent decisions and arbitrary
private state. Fixing private randomness suffices since there are only finitely
many deterministic action tables on the finite tree.

| Size | Neighborhood masks, low bit first | Worlds | Optimal score | Score / (size × worlds) |
|---|---|---:|---:|---:|
| 6 | 1,3,5,10,31,63 | 518400 | 2536938 | 140941/172800 |
| 7 | 1,3,5,10,23,45,127 | 25401600 | 144553751 | 144553751/177811200 |
| 8 | 1,3,5,10,22,41,127,255 | 1625702400 | 10583247000 | 10583247000/13005619200 |

Average first over coins and ID sequences. Averaging next over the fixed
graph labelings gives at most the displayed ratio, since all labelings have
the same OPT. Hence for each algorithm some fixed labeling gives at most
that ratio in expectation over the independent arrival order and coins.
The adverse labeling may depend on the algorithm, never on its random seed.
For arbitrarily large multiples of seven take independent copies. Conditional
on the sequence of component indices and the full inputs of every other
component, the distinguished component still has its original law. Applying
the same bound componentwise and summing preserves the ratio.

## What is checked

* `Game.lean` defines attainable scores. Addition separates observations.
  A maximum enforces one common action. Repeated isomorphic copies permit
  independent decisions. The two inductions are soundness and attainability.
  Each generated node carries a dependent proof of its own evaluation.
* `compile.py` emits Six.lean from all 720 relabelings. For each next mask
  it retains the compatible residual rows and assigns mass equal to their
  multiplicity times the factorial of remaining depth. Sharing subexpressions
  never imposes shared policy choices.
* `seven.js` emits Seven.lean. Within each class of roles with identical
  observed incidences, place the newly observed roles first. Apply that
  permutation to all future masks and the used set. Each compatible hidden
  row prefix admits exactly the product of factorials of refined class sizes
  column assignments. This is why the branch mass includes that factor.
  Every actual next observed mask is considered before merging identical
  expressions.
* `compare.js` independently reconstructs the decisions from explicit
  labeled residual graph pools. It checks each node against the generated
  game, retaining separate matches and observation multiplicities. The
  seven-label replay visits 38,013 distinct nonterminal pool keys.
* `six_bound`, `six_tight`, `fixed_label` and `Seven.seven_bound` refer to
  the emitted games. The fixed-label lemma takes the score decomposition as
  a premise. The correspondence to raw graph histories and the arbitrary
  randomized-policy argument above are mathematical and executable checks,
  **not an end-to-end Lean theorem about online graphs**.
* `replay.cpp` sorts explicit worlds by visible history with no symmetry
  reduction. It streams one first observation at a time. `replay.py`
  independently checks the six case. Eight is computational search only.

## Replay

Use the pinned Lean toolchain, Python 3.10+, Node 20+ and C++17.

```sh
export LEAN_PATH=.
python3 replay.py
g++ -O3 -std=c++17 replay.cpp -o /tmp/atlas493 && /tmp/atlas493
node search.js
node compare.js
python3 compile.py > Six.lean
node seven.js > Seven.lean
lean -o Game.olean Game.lean
lean -o Six.olean Six.lean
lean -o Seven.olean Seven.lean
leanchecker Game
leanchecker Six
leanchecker Seven
```

The optional `node search.js --sweep` varies two rows in 512 seven-label
instances and one row in 256 eight-label instances. The search fixes the
first four rows and a universal final row. No extremality within all graphs
of either size follows. The eight-label candidate is weaker than seven.

## Prior work and referee checks

* [Chierichetti, Giacchini, Panconesi and Vattani](https://arxiv.org/abs/2504.14251)
  give the 0.82062... upper bound. [Dütting, Feldman and Molina](https://arxiv.org/abs/2610.19866)
  distinguish known Poisson or IID laws from unknown laws. The known-law
  guarantee does not apply to this correlated hidden graph.
* [December 14 three-pool report](https://itsdavis.com/solved-conjectures/results/random-order-online-matching/)
  states 0.8169, with additional guarantees concerning degree and advice.
  The present construction makes no claim about advice or high girth.
  The numerical comparison concerns the stated thresholds. Priority and
  the exact competitive ratio remain unestablished.
* Negative controls for review include revealing the hidden labeling (the
  diagonal then achieves OPT), exchanging sum and max (leaks hidden data if
  maximized world by world), and conflating offline labels with roles.
  The three-label nested control returns 90 out of 108.
