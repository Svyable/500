# What the result adds

Search date 29 December 2026. This is a comparison with the closest work located,
not a certification of priority.

## Dynamic discrepancy

* [Gupta, Gurunathan, Krishnaswamy, Kumar and Singla, SODA 2022](https://arxiv.org/abs/2111.06308)
  study dynamic vector signing with amortized recourse. Their graphical model
  balances indegree and outdegree. Their lower bounds for local search concern
  a specified algorithm. Here the cost is minimized over every feasible repair.
* [Efron, Patel and Stein, SOSA 2025](https://arxiv.org/abs/2411.07553)
  give a cycle-based dynamic orientation algorithm for unweighted graphs.
  Equal endpoint magnitudes are an important distinction. In our units two
  equal magnitudes on a column are at most one each, so on a path every
  joint is already within budget for every signing. The forced long chain
  depends on unequal weights.
* [Guo, Fang and Lu](https://arxiv.org/abs/2609.11189) concern static Komlós
  balancing. A dimension-independent static discrepancy bound does not control
  distance from an old signing. Our theorem makes no claim to improve that bound.
* The [earlier path example](https://github.com/Svyable/100/issues/390#issuecomment-8191187957)
  forced adaptive changes at zero slack. The [preceding Lean development](https://github.com/Svyable/500/tree/b305c5941d92b2c846a9e81a8f544c1c82776eb1/research/path-signing-recourse)
  already supplied the exact reduction and order of growth. Neither is claimed
  again as a contribution of the sharp calculation.

## A serious alternative source of the constant

The extremal limiting recurrence is
x ↦ 1−√(2−(1+x+d)²). At d=0 its Taylor expansion begins x+x²+x³.
Thus a near-parabolic map appears even though the optimization concerns graphs.

[Duarte, Januário, Martins and Sardanyés](https://doi.org/10.1007/s11071-011-0004-8)
study inverse-square-root delay for maps near a saddle-node.
[Bedford, Smillie and Ueda, section 3](https://doi.org/10.1007/s00220-017-2832-y)
use an arctangent divided by the perturbation scale for nearly translational
dynamics and study the error in this coordinate. In our setting the normalized
cubic coefficient equals one, cancelling the first-order drift at the parabolic
point. These precedents make the scale, the arctangent and the appearance of
π individually poor novelty claims. An expert in dynamics may well derive
the bounded-error asymptotic from an existing local normal form. We have not
excluded that possibility.

The candidate contribution is the **explicit two-sided inequality on the original
discrete edit optimum**, valid with strict feasibility for every slack in a
specified interval. The argument proves an elementary uniform bound on the
accumulated angular error and constructs feasible witnesses, avoiding asymptotic
replacement of the discrete recurrence by an ODE. The additive constant has
not been optimized.

## Searches and limits

Web and full-text arXiv searches combined recourse, edge orientation, path
signing, sparse discrepancy, dynamic carpooling, weighted endpoints, lower bounds,
saddle-node passage time, parabolic iteration and arctangent coordinates.
The branch and issue checks included the Svyable path work. No matching explicit
inequality was located. Keyword searches can miss equivalences, unpublished
notes and work using other terminology. Neither automated review nor successful
proof checking establishes historical priority.
