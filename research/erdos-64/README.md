# Erdős–Gyárfás · Simultaneous matching obstruction

**Lean theorem.** Fix any one perfect matching in a cubic bipartite graph
presented by three disjoint perfect matchings. Label the columns by their
partners in that reference matching. If there is no simple cycle of length
4, 8 or 16, then **at least one third of the labels fail to commute in
every completion of that reference matching**. The exceptional set can
be chosen once for all completions. The reference matching itself is
arbitrary and the exceptional set can depend on it.

## The 102-vertex bound

[Grow.order102](Order102.lean) states that a nonempty cubic bipartite graph
without simple cycles of length 4, 8 or 16 has at least **102 vertices**.
The [graph model](Eight.lean) numbers both sides by `Fin n` and supplies
local neighbor enumerations. There is no connectivity assumption. This
is a lower bound only. It supplies neither an attaining graph nor an
answer to unrestricted Erdős #64.

The two cases meet at a six-cycle. [Eight.order102](Fan.lean) handles
graphs without one. In the other case, [BlockSeed.lean](BlockSeed.lean)
uses cubicity and the absence of squares to label three complete blocks
013, 124, 025. Their common prefix precedes both choices 046 and 067
for the fourth block. [Grow.noHex50](Order102.lean) rules out the prefix
itself through 50 vertices per side. [Grow.exhausted50](Order102.lean)
turns that contradiction into the original `Grow.Exhausted 50` proof.

### Why the smaller search covers every completion

Regard each vertex on the opposite side as a triple of points.
[Blocks.lean](Blocks.lean) records all three incidences of each exposed
block. Every point on the chosen side has a label, even if still unused.
Choose a point with one or two recorded incidences. There must be another
block through it. Among all embeddings of the board and all choices of
that block, minimize its two other labels in increasing lexicographic
order. [Canon.lean](Canon.lean) proves that fresh labels can be taken
in sequence. It also proves that the next block at the same pivot must
have larger partners, since sharing a second point would make a square.

Two points with identical recorded columns can be interchanged under
the pivot and lower-limit checks in [Pair.lean](Pair.lean). If a smaller
eligible twin already shares an old block with the proposed point, it
cannot be the other partner. Exchanging them would contradict minimality.
For the remaining pairs, [Trail.lean](Trail.lean) verifies explicit simple
alternating paths through 1, 3 or 7 old blocks. Adding the proposed block
closes a forbidden 4-, 8- or 16-cycle. The same test applies between
partners. Every surviving pair needs a child with precisely the board
obtained by inserting its triple.

### Reproduction

Run `JOBS=4 bash certify.sh` with the pinned Lean bin directory on PATH,
Python 3 and g++ available. This is a multi-hour CPU workload.
[blocks.cpp](blocks.cpp) generates 284,329 nodes. [shards.py](shards.py)
writes 16,270 implications across 192 Lean modules. Each cut compares the
entire board and cap and requires the corresponding impossibility proof.
The generated assembly discharges the implications in dependency order.
The generator, its digest and the partition are outside the proof's trust
base. The kernel checks all reductions with `decide +kernel`.

The [workflow](../../.github/workflows/erdos64-order.yml) replays each
module with `leanchecker` before assembly. The last job checks the three
public declarations' axioms and deletes both children at the initial
pivot as a negative control. The [two earlier searches](order/README.md)
are separate evidence. The [Comparator snapshot](https://github.com/Svyable/500/tree/84b7dde2d60d7c0c9987d53131c8c15d991bf3f5)
covers the earlier cutoff of 98 only.

## A checked hexagon search through order 40

[Grow.order42](Lower.lean) proves that a nonempty cubic bipartite graph
avoiding 4, 8 and 16 has at least **42 vertices**. This is a kernel
replay of a smaller range of the external result above. It does not
improve the external bound.

The search begins one step before either hexagon root. Label an actual
six-cycle 0 through 5 in order. Even and odd indices count separately,
so either side can start. A partial graph records edges and the number
of labels introduced on each side. [Grow.Realizes](Grow.lean) is an
injection into the target preserving those edges. Unrecorded edges are
allowed. At a pivot, exclude at most two labels. Cubicity guarantees a
neighbor other than those two. If already labeled, that neighbor is
among the checked children. Otherwise the next label of its side can
be assigned to it, and injectivity shows the side has room. This
argument needs neither a connectedness assumption nor a canonical
ordering of the neighbors.

[Frontier.lean](Frontier.lean) checks every child. A terminal witness
exhibits a 4-, 8- or 16-cycle or four distinct neighbors of one vertex.
A cut reuses a proved impossibility only after comparing both side counts,
the complete edge mask and the cap. [Seed.lean](Seed.lean) connects the
tree to an actual six-cycle and combines it with the no-hexagon proof.
The block search above supplies the certificate for order 102.

Run `bash extension.sh` with the pinned toolchain on PATH. It regenerates
the Lean certificate with [grow.py](grow.py) in a temporary directory and
checks its digest. At cap 20 there are 1,348 pivot nodes and 65 subsidiary
proofs. The final declaration uses kernel reduction, and the replay
rejects a cut taken from a different state. The search tree is different
from the two C++ traversals. Their node counts cannot be imported as a
proof of exhaustion.

## A longest path in the unrestricted problem

[Rotation.unrestricted](Circumference.lean) proves that in any nonempty
finite simple graph of minimum degree at least three avoiding 4 and 8,
a prefix of a longest path closes to a simple cycle of length **at least
14**. [Rotation.bipartite](Circumference.lean) raises this to **26** in
bipartite graphs avoiding 4, 8 and 16, with no regularity assumption.
[Eight.obstruction102](Bridge.lean) brings the latter conclusion back to
the numbered cubic graph model alongside the two-root disjunction. The
cycles need not intersect, and a long cycle need not have power-of-two
length. Neither conclusion resolves the conjecture.

Choose the greatest k over all longest paths such that the first vertex
is adjacent to vertex k (numbered from one). Reorder these k vertices
along any path ending at the same kth vertex. The suffix still attaches,
so the new start has all its neighbors among the first k vertices.
Otherwise the path extends or its new span exceeds k.

[Rotation.lean](Rotation.lean) checks a branching proof for each small k.
Each pivot exhibits such an ordering. Minimum degree supplies a neighbor
other than the start and the two marked labels. Every such choice gets
a child. A leaf supplies an explicit forbidden cycle. [The generator](rotations.py)
uses Pósa rotations to find orderings, but the verifier checks each
ordering directly. All finite cases use kernel reduction.

**Limit of this argument.** [A separate exhaustive test](barriers.py)
checks examples at 14 and 26 whose every spanning path ending at the
designated last vertex begins at a vertex of degree three. Neither graph
has a power-of-two cycle. Both have degree-two interior vertices. They
show why the fixed-terminal rule alone stops there. These examples are
Python evidence only. The proof of the lower bounds does not use them.

## The eight missing slots at order 100

Assume no hexagon, no 4-, 8- or 16-cycle and at most 50 vertices per side.
From each vertex there are 384 nonbacktracking eight-edge walks. For
each possible endpoint, all walks share a first edge in one orientation
by [the fork argument](Eight.lean). In that direction the three binary
turns after the first edge determine the midpoint and hence the walk.
So at most 8 of the 49 × 8 slots can be empty at any starting vertex.

The six vertices two steps away are distinct. If each missed two slots,
that would lose twelve. Thus some pair y–a–x has at least seven walks,
oriented from y to x with common first edge y–b. See [Slots](Slots.lean).

1. For each exit u from b other than y, two walks via u have different
   last edges. Indeed among the four tags choosing u at most one is
   missing. Two agree through step three and differ at step four. If
   they agreed at step seven, girth would force the intervening four
   edges to coincide.
2. Replace y on these two walks by the other exit v. They still differ
   at the last edge. Every walk from v to x therefore starts via b.
   Its second vertex cannot be y, since a six-edge walk from y to x
   would compete with y–a–x. So four tags are missing. Reversing gives
   four empty slots at x for v, and exchanging u and v gives four for u.
3. Let z be the third neighbor of a. Neither u nor v equals z, by
   uniqueness of short walks. All eight slots between x and z are full.
   If oriented from z, step 2 gives a further loss at x beyond z,
   distinct from u and v by the unique four-edge paths. If oriented
   from x via d, choose two walks with different second vertices.
   Some walk from x to y starts via d since both exits at x occur.
   Prepend a at the far end of all three walks and stop at d. The walk
   via y must share its last edge with both walks via z by the fork
   argument, which is impossible.

[Fan](Fan.lean) proves this contradiction. It eliminates the no-hexagon
branch through order 100. The two hexagon roots remain the precise gap
between this reduction and the external enumeration.

## Why equality at 98 fails

Assume no hexagon. The [path bound](palomar/README.md) injects the 384
nonbacktracking eight-edge walks from each vertex into eight slots per
other vertex on its side. At 49 vertices per side every slot is used.

Fix a vertex a with neighbors x, y, z. Draw x → y if all eight walks
from x to y have the same first edge. Each pair has an arrow in at least
one direction by the 16-cycle obstruction. If x → y, all eight three-bit
turn labels occur. Labels 0 and 4 agree through step three but differ at
step four. If they shared step seven, the two four-edge walks from step
three to seven would coincide by girth. So y → x is impossible.

Now x → y forces x → z. Labels 0 and 1 give walks from x to y with
the same first neighbor b and different second vertices. Neither these
walks nor a walk from x to z can start via a, by girth. If a walk to z
also started via b, reverse all three walks, prepend a and stop at b.
These are eight-edge walks from a to b. The one via z must share its
last edge with each of the two via y, by the same 16-cycle obstruction.
But those two last edges differ. Thus all walks to z use the only
remaining first neighbor.

This would orient a triangle with every vertex having outdegree zero or
two. The three outdegrees must sum to three, a contradiction.

## The simultaneous bound

Delete the reference matching and write D for the directed relation of
remaining edges on labels. Row x points to ax and bx. Call x active if
these two successors have a common successor. This is a directed diamond.
Write g for its indicator, and h for the corresponding indicator after
reversing all arrows. If a completion commutes at x then x is active,
since abx = bax. Activity ignores which outgoing edge got which color.

For each arc x → y charge (1−g(x))(2−g(y)−h(y)). Sum these charges over
all arcs to obtain P. Write U for the union of the commuting sets over
all completions. [Union.lean](Union.lean) proves

**6 |U| + P ≤ 4n**, equivalently **6 (n−|U|) ≥ 2n + P**.

In fact the same bound holds with all active labels replacing U.
In Lean, Hex.unionBound handles activity, Hex.simultaneous folds in
all colorings, and Hex.everyMatching transports the result to the
original relation for any reference matching. Its input includes a
presentation. The edge-coloring theorem is outside its scope.

### Proof

1. A diamond has a unique tip, since two tips give a square. Reversing
   it pairs active labels with reverse-active labels. Hence ∑g = ∑h.
2. At x with successors r,y consider the four indicators g(r), g(y),
   h(r), h(y). If g(x)=1, at most two can hold. Indeed, two forward
   and one backward give four diamonds forming the hexagon patch below.
   The proof in Hex.rim checks boundary identifications using degrees
   and squares, without consistency of colors. Two backward and one
   forward give the same patch in reverse at the tip of x.
3. Thus twice g(x) plus those four indicators is at most four. At an
   inactive x the two outgoing charges exactly fill the gap. Sum and
   use indegree two. This gives 6∑g + P ≤ 4n.

### Why the quantifier change matters

Here is a written example. Index each part by (j,t) in Z/3 × Z/5.
Alongside the identity use the two edges from (j,t) to
(j+1, εⱼt+s) for s = 0,1, where ε₀ = ε₁ = 1 and ε₂ = −1.
Each consecutive layer pair forms one alternating 10-cycle. Every
completion therefore chooses a constant bit sⱼ per layer for the first
color, with the opposite bit for the second. Commutation in layer j
requires equal bits at j and j+1 when εⱼ₊₁ = 1, opposite bits otherwise.
Each constraint can hold separately. All three cannot hold together.
Every single completion passes the old one-third test, yet U is the
whole set, violating the simultaneous bound. This example concerns
the strength of the obstruction, not sharpness of its constant.

## Original one-presentation bound

Let the two parts be disjoint copies of a set of n labels. Connect each left
label x to the right labels x, a(x), b(x), where a and b are permutations
and the three images are pairwise distinct for every x. Call x good when
a(b(x)) = b(a(x)). Write D for the number of other labels.

**Theorem (Hex.defectBound).** If the graph has no simple cycle of length
4, 8 or 16, then n ≤ 3D. Thus agreement strictly above two thirds suffices.
The cycle length bound 16 is sharp even for commuting translations.
Sharpness of the agreement threshold is unknown here.

This applies separately to each presentation. Given three disjoint perfect
matchings, label the right vertices using the first matching. The other two
give a and b. No global commutativity, connectedness or transitivity is used.
The Lean input is the permutation presentation with explicit inverses.
Obtaining a decomposition from an abstract cubic bipartite graph and
transport to Mathlib SimpleGraph are outside this formalization.

### Short proof

One good label x closes the hexagon with successive vertices
Lx, R(ax), L(ax), R(abx), L(bx), R(bx). Composition is read right to left.

**Patch.** Suppose p, x = ap, ax and bx are all good. Put q = bp, y = bx,
z = by, r = ax, s = ay, t = az, u = ar, v = as. The four equations give
aq = y, br = s, bs = t and bu = v. Read these rows in parallel, going from
each left entry through the right entry below it to the next left entry,
wrapping around at the end.

| Side | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Left | p | q | y | z | s | u | r | x |
| Right | q | y | z | t | v | u | r | x |

This is a 16-cycle unless a row repeats a label. Here is the collision
check in Hex.boundary. First exclude p=y, p=r, q=r, x=z, x=s, x=u, z=r,
z=u by squares. For instance z=u makes y and r share z and s. Cancel
common permutations and use distinct neighbors. The remaining dangerous
equalities p=z, p=s, p=u, q=u each close an 8-cycle, in that order.
Their left/right rows are respectively pqys/ qysx, pzyx/ qzyx,
psyx/ qsyx and pryx/ qsyx. The earlier exclusions ensure simplicity.
This proves Hex.patch even when a and b are merely injective.

**Count twice.** Score x by the number of good labels among x, ax, bx.
Reverse the two sides, using inverse permutations A and B, and pair x
with t = abx. Goodness at x is equivalent to inverse goodness at t.
If the forward score is three, the inverse score is at most one.
Indeed inverse goodness at At = bx would make Ax good, giving the
patch with p = Ax. Swap a and b for the other neighbor, using abx = bax.
If the inverse score is three the same reasoning applies backwards,
since ABt = x in that case. Otherwise both scores are at most two.
So the paired scores sum to at most four (Hex.localBound).

Each of the six terms counts every good label once when summed over x.
Hence 6(n−D) ≤ 4n. Hex.twoThirds even allows an invariant multiset of labels.

**Attainment.** On the two copies of Z/19 use shifts 0, 1 and 8. They
commute, so the patch applies. Hex.sharp proves that no 4- or 8-cycle
exists by checking walks from all 19 left starts. Hex.complete proves
that every simple cycle would be found. The negative control replaces
8 by 2, creating the square L0, R1, L1, R2.

**Noncommuting test.** On 33 labels take a(x) = x+1 and b(x) = σ(x)+14
modulo 33, with σ = (0 2)(4 6 8). Hex.Twist.count proves exactly ten
defects, the largest integer strictly below 33/3. Hex.Twist.nearThreshold
applies the bound and excludes cycles of length 4 and 8. This 66-vertex
example tests the noncommuting regime. It does not establish optimality
of the density threshold.

## Verification and scope

Run `bash check.sh` with the bin directory of the pinned Lean release on
PATH. The script builds warning-fatal, checks transitive axioms, replays
all seven modules and checks the exported declarations with leanchecker-paranoid
and lean4lean. The cycle predicate uses distinct lists on each side and
checks every edge including closure. Hit permits starting on either side.

This is a structural restriction for [Erdős #64](https://www.erdosproblems.com/64).
The Lean theorems concern matching presentations and path rejection.
The finite order result has a separate verification record.
Related work includes [Tranquilli's configuration search](https://arxiv.org/abs/2608.02675),
[Ghaffari and Mostaghim’s dihedral Cayley graph theorem 2.2](https://www.academia.edu/79233552/),
and [power-of-two cycles in abelian lifts of cycle replacements](https://hexagonmath.org/pdf/2612.04340v1).
No priority or prize claim. Developed with AI assistance.
