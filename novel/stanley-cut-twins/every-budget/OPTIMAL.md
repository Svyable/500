# How far can rebalancing go?

For the construction in [README](README.md), no sequence of unequal splits
beats its displayed order at any budget. This is a minimum over construction
costs only. A different tree pair could still beat it.

Use index k = m + 2 and cost g = 3f − 1 for rooted order f. At the last
bridge g = 3N + 2 for ordinary order N. The seeds (k,g) are (2,8),
(3,17), (4,32). Mixing adds indices and doubles the sum of costs.

For every power of two d, every build satisfies both inequalities

    g ≥ 9kd − 10d²
    g ≥ 15kd − 28d².

At d = 1 use the auxiliary bound g ≥ 8k − 8. At the next scale, adding
the two child bounds and doubling gives precisely the new bound.
Conversely each line is attained on its interval [2d,3d] or [3d,4d].
Round k/2 both ways. The children stay on the same linear piece at half
scale, so there is no rounding loss. This is BridgeCost.optimal in
[Optimal.lean](Optimal.lean), checked with Lean 4.35.0 and import Init.
The theorem models the recurrence. It does not formalize the tree bridge.

## Can a new seed beat these lines?

[search.cpp](search.cpp) gives finite evidence independent of Lean.
The enumeration strips the greatest child ID and builds the remaining
rooted tree first. Requiring its greatest child to be no greater than
the removed one makes the decomposition unique, including ties.
For equal rooted decks every fixed root colour evaluation agrees,
even after reduction modulo 2^64. Thus different keys certify separation.
A repeated key requires a direct check.

| Cuts retained | Orders tested | Repeated keys |
| --- | --- | --- |
| 1 | 2–5 | 0 |
| 2 | 6–10 | 0 |
| 3 | 11–16 | 0 |
| 3 | 17 | 1 |
| 4 | 18 | 0 |

At order 17 the run covered 634,847 rooted trees. [verify.py](verify.py)
checks the only hit by deleting all subsets through four cuts.
Root size 9 with detached sizes 1,1,3,3 occurs once more in the first
tree at four cuts. Thus the first three positive rooted cut thresholds
occur at orders 6, 11 and 17 in the enumeration (the smaller witnesses
are in the parent construction). The next seed to look for is a pair
agreeing through four cuts on 19–22 vertices, beating the order 23 mix.
Run with g++ -O3 -std=c++17 search.cpp followed by ./a.out and python3 verify.py.
