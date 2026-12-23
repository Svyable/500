# Cubic bipartite graphs through 100 vertices

**Computer-assisted result, external to the Lean kernel.** Every nonempty
finite simple cubic bipartite graph of order at most 100 contains a simple
cycle of length 4, 8 or 16. Consequently a counterexample to Erdős–Gyárfás
in this class would have at least **102 vertices**. The order of a cubic
bipartite graph is even. We make no assertion that 102 is attained.

This combines a written coverage proof with two exhaustive C++17 searches.
[Pruning.lean](../Pruning.lean) proves the path rejection rule for an
actual simple path. The program logic producing paths, the enumeration
and its coverage have not been verified by Lean. Both implementations
use the same mathematical reduction and pivot rule. An error in either
shared idea could affect both results.

## Reduction and roots

Take a connected component. Counting edges on the two sides gives equal
sizes v ≤ 50. Call the vertices on the first side points. Each vertex on
the second side is a block consisting of its three neighbors. Each point
belongs to three blocks. A repeated pair of points gives a square, so
two different blocks share at most one point. It suffices to exclude a
completed component at **any** v ≤ 50.

* If there is a six-cycle, label the three points of that cycle 0, 1, 2.
  The three cycle blocks have distinct private points outside those three
  by the repeated-pair rule. In blocks.cpp these blocks are 013, 124,
  025 (digits denote separate labels). Among introduced points only 4
  is available for the third block through 0. Its possibilities up to
  relabeling fresh points are 046 and 067. These are cases 1 and 2.
  The second implementation starts earlier with 013, 124, 025 and lets
  its generic recursion insert the fourth block.
* If there is no six-cycle, blocks.cpp starts with the three blocks
  through any one point, necessarily 012, 034, 056 after relabeling.
  The other program starts with just one block 012. This case allows
  the additional rejection of any new six-cycle. No census of cages or
  assumption of a hexagon at order 70 or above is needed.

[Roots.lean](../Roots.lean) proves this two-root disjunction from an actual
six-cycle when there is no square. In particular the six-cycle is forced
below order 98 by [Eight.lean](../Eight.lean). The correspondence between
these configurations and machine states, recursive coverage and exhaustion
remain outside the kernel.

All roots are legal. In the four-block roots an eight-cycle would have
to use all four blocks, three through 0, and would repeat 0. All smaller
roots have fewer than four blocks.

## Why the adaptive pivot covers every target

Inductively maintain a partial injection into the target, with all present
blocks mapped to distinct target blocks and introduced points numbered
0 through m−1. Always finish the current pivot before changing it. When
choosing a pivot, prefer degree two, then degree one, breaking ties by
least label. No property of numerical label order is required.

At a new pivot p, the missing target blocks through p have pairwise
disjoint partner pairs. Order these pairs by their smallest **already
introduced** member, placing the pairs with two unseen members last in
any order. An unseen partner cannot occur in a subsequent pair of this
batch, since that would repeat a pair with p. Thus when unseen partners
are given consecutive fresh labels in order of occurrence, the smaller
partners are strictly increasing. This proves the safety of the lower
cut q+1 after inserting (p,q,r) with q < r, even if q < p.

Each pair is old–old, old–new with r=m, or new–new with q=m and r=m+1.
The loops include all three forms whenever the target fits the cap.
The degree tests cannot reject a missing target block. Every step adds
one block, and degree counting bounds their number by m ≤ 50. If no
introduced point is unfinished, all its incident blocks are present.
The represented incidence subgraph is closed, so connectedness makes
it the whole component. Both programs record this as a solution even
when m is strictly below the cap. Consequently every counterexample
survives to a recorded solution. Uniqueness of a label sequence is
unnecessary.

## Why endpoint masks suffice

A new simple cycle must pass through the inserted block once, using two
of its three points. Removing that block leaves an old simple path of
length 2, 6, or 14 between those two points, or length 4 in the no-hexagon
case. Conversely each such path closes with the new block, even if the
third point also occurs on the path. All three pairs are checked.

blocks.cpp tracks used points and used blocks in separate 64-bit masks.
It extends by one block and one point per step. levi.cpp walks one edge
at a time on explicit incidence adjacency lists, marking every visited
vertex. Both record endpoints before skipping further expansion from a
degree-one vertex. Neither stores only one path per intermediate vertex.
The bit operations fit because there are at most 50 labels on each side.
The incidence implementation shifts only by point indices at even depth.

## Reproduction

Run `bash replay.sh blocks` and `bash replay.sh levi` in this directory.
Both must exit zero and match the tracked counts. The root labels now agree to allow an exact count check. The initial states
and root depths differ. Counts refer to recursive calls, not isomorphism
classes. Both programs use OpenMP at depth 19. Each task gets a copy of
the state, and only the completed counts and maximum depth are combined.
Set OMP_NUM_THREADS=1 to reproduce the traversal serially.

| Implementation | No six-cycle | Six-cycle present | Completions |
| --- | ---: | ---: | ---: |
| blocks | 21,325,590 | 6,712,317 + 367,841,100 | 0 |
| levi | 21,325,592 | 374,553,418 | 0 |

The incidence program visits two extra states before the three-block
star and one extra state before the two hexagon roots. The remaining
counts must agree exactly.

Each command first compiles a positive control at cap 19 with the
16-cycle test removed. Both recover 64 completions in the hexagon branch.
The first program prints a witness as one point mask per block.

## Credit

The incidence reduction, first-occurrence search and triangle roots
follow [Julius Tranquilli](https://arxiv.org/abs/2608.02675) and
[Yihan Zhuge's cap-34 extension](https://zenodo.org/records/21981786).
Their artifacts informed this work. The new programs use an adaptive
pivot, search the no-hexagon branch explicitly and compute forbidden
endpoint sets before extending a pivot. Developed with AI assistance.
No independent peer review or priority certification is claimed.
