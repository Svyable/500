# Erdős–Gyárfás · A one-third obstruction for three matchings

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

## Short proof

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
all three modules and checks the exported declarations with leanchecker-paranoid
and lean4lean. The cycle predicate uses distinct lists on each side and
checks every edge including closure. Hit permits starting on either side.

This is a structural restriction for [Erdős #64](https://www.erdosproblems.com/64).
It does not raise the [70-vertex computational bound](https://zenodo.org/records/21981786)
or settle unrestricted graphs. A candidate with few commuting labels still
escapes. Related work includes [Tranquilli's configuration search](https://arxiv.org/abs/2608.02675),
[Ghaffari and Mostaghim’s dihedral Cayley graph theorem 2.2](https://www.academia.edu/79233552/),
and [power-of-two cycles in abelian lifts of cycle replacements](https://hexagonmath.org/pdf/2612.04340v1).
No priority or prize claim. Developed with AI assistance.
