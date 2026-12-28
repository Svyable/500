# A rotating subcubic tree of every order at least ten

Join two hubs by a spine of length L ≥ 1. At each hub attach two paths
of length two. Label the left leaves A, B and the right leaves C, D.
The resulting tree has L + 9 vertices and maximum degree three.

```
A       C
|       |
o       o
 \     /
  H---H
 /     \
o       o
|       |
B       D
```

The line between H's represents L edges, not necessarily one edge.
Start three tokens at A, B, C. Four routes accomplish the cycle:

| Move | Stationary leaves |
|---|---|
| C → D | A, B |
| B → C | A, D |
| A → B | C, D |
| D → A | B, C |

Each route stays on the spine and arms excluding the two stationary
outer leaves and their adjacent middle vertices. Thus every intermediate
configuration is independent, every step moves exactly one token along
one edge, and the final ordering is B, C, A. The total is 16 + 2L slides
for these explicit routes (the present Lean result certifies reachability,
not a shortest-slide bound).

Every graph edge is a parent edge of a nonroot vertex: along the spine,
toward the left hub, or inwards on an arm. The graph is connected and has
at most L + 8 edges, so equality follows and it is a tree. All vertices
have explicit three-point neighborhood covers. Consequently
`RotationCover.TwoHub.rotating_subcubic_tree` proves the family has the
required tree, rotation, exact order and degree properties. Take L=n-9
for any n≥10.

The graph-reconfiguration mechanism is independently implemented from
the mathematical ideas in Dai, Ma, Wang and Zhao,
[Counterexamples to the Erdős–Hajnal conjecture](https://hexagonmath.org/2612.09547v1).
Their graph-theoretic implication is not claimed independently replayed or
proved by these modules. No donor Lean source is copied.
