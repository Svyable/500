# The 17-vertex quarter-density endpoint

Status: **written proof**, with graph-to-arithmetic transport in `Seventeen.lean`
being built separately. Scope: equality at n=17, not an all-residue theorem.
The known quarter-grid upper construction gives cap 4. We rule out cap 3.
No priority claim, no registry submission.

## Budget

Let G be triangle-covered on 17 vertices, at least 73 edges, with at most
three pages on each edge. The certified odd arc envelope forces exactly 73 edges.
For degrees d_v set D = Σ(d_v−8)(d_v−9) (nonnegative even).
Write s_i for the number of edges with i pages, i=1,2,3.
The retained-four-set inequality gives

  18D + 16s_1 + 14s_2 + 48K_4 + 12I ≤ 132,

where I counts induced triangle+isolated-vertex sets. Indeed the oriented
triangle count is 2(219−2s_1−s_2), the page loss is 4(s_1+s_2),
and fourSlack is 24K_4+6I. Even discarding the four-set slack yields
D∈{0,2,4,6}; the degree range is [6,11].
For any triangle xyz,

  d_x+d_y+d_z + number of all-equal incidence fourth vertices
       = 17 + p_xy + p_yz + p_zx.

Hence its degree sum is at most 26, with equality saturating all three
edges and excluding a common-neighbor or isolated fourth vertex. Every
edge lies in a triangle: this is essential.

## D=0: crown reduction

There are ten degree-9 vertices H and seven degree-8 vertices L.
H is triangle-free by the degree-sum bound. Each high-high edge has a
low witness; its triangle has degree sum 26, so all three pages are low.
The three common low vertices are independent (otherwise a K4 exists).
Let ell=|E(L)|. Degree accounting gives |E(H)|=17+ell and cross=56−2ell.
Write t_i for triangles with i low vertices; t_0=0 and t_1=3|E(H)|.
The budget gives 2s_1+s_2≤16, so t_1+t_2+t_3≥68.
Low-edge page count gives t_2+3t_3≤3ell, hence t_1+t_2+t_3≤51+6ell
and ell≥3. Cross page count gives t_1+t_2≤84−3ell, hence ell≤5.

For each v∈H with H-degree d, double count its incident high edges and
their low pages. The sum of induced H-degrees over the 9−d low neighbors
of v is 3d, at most 3(9−d). Thus d≤4. Since |E(H)|≥20, H is 4-regular,
ell=3, and some low vertex is isolated in L.

For each low vertex u set M_u=H\N(u), of size 2+deg_L(u). Every high
vertex is missed by exactly two low supports (has five low neighbors).
On a high edge the two endpoint miss-sets are disjoint since exactly
three of the seven supports contain both. Thus M_u is independent.
It is dominating, because any high neighbor of u has at most three
neighbors in H∩N(u) by its edge-page cap.

For isolated low u, M_u={x,y}. Their 4-neighbor sets A,B partition the
other eight high vertices, both independent. All a∈A have x plus
exactly three neighbors in B, and conversely. Hence H is K5,5 minus
a perfect matching (sides {x}∪B and {y}∪A). Every independent dominating
set in this crown is either a missing matched pair, or a whole side.
Thus deg_L(u)∈{0,3} for every low u. Three low edges would give
exactly two positive-degree vertices, which cannot both have degree3.
Contradiction.

The auxiliary finite check enumerating H by a maximum-degree vertex,
its independent neighbor set and a sorted multiset of neighbor supports
among nonneighbors found 20 labelled-row-normalized 4-regular
triangle-free cores (not isomorphism representatives); every one
having a dominating missing pair was a crown. The argument above does
not require enumeration.

## D>0: 11 exact degree profiles

The count of degree-9 vertices is 10+2c6+c7−2c10−3c11 from total
degree 146. With six defect units available the nonzero off-band
tuples (c6,c7,c10,c11) are:
(0,0,0,1), (0,0,1,0), (0,0,2,0), (0,0,3,0),
(0,1,0,0), (0,1,1,0), (0,1,2,0), (0,2,0,0),
(0,2,1,0), (0,3,0,0), (1,0,0,0).

1. Single degree11 is impossible: every triangle through it would
   sum ≥27, but its positive degree needs triangle-cover.

2. No degree7 and any degree10: a degree10 vertex cannot be adjacent
   to degree≥9 (all possible third degrees ≥8, total ≥27). With one
   or two degree10 vertices there are only 8 or 9 degree8 vertices,
   not enough neighbors. With three degree10 vertices, all ten degree8
   vertices must be adjacent to each degree10 vertex. Every 10–8
   edge must lie in a 10+8+8 triangle; equality saturates it.
   Thus the degree8-induced graph is 3-regular. Each degree8 vertex
   has exactly two remaining neighbors, among the four degree9
   vertices. They contribute 20 cross incidences. The degree9
   vertices have total degree36 and cannot meet the degree10s;
   their own internal edge count is (36−20)/2=8>6.

3. Three degree7, no degree10: H consists of thirteen degree9
   vertices; H is triangle-free and has at least 117−73=44 edges,
   contrary to Mantel ≤42.

4. Either two degree7 or one degree6, no degree10: H has twelve
   degree9 vertices, so |E(H)|≥108−73=35 and ≤36 by Mantel.
   Choose a maximum-degree vertex with H-degree d≥6. Its neighbor
   set A is independent; B is its complement. Summing H-degrees on B
   gives |E(H)|+|E(B)|≤d(12−d), hence d=6 or 7. If d=7, B is
   independent. If d=6, any edge xy in B has disjoint A-neighborhoods
   by triangle-freeness, so together its endpoints contribute at most
   six cross edges, and the other four vertices of B at most 24.
   This would force |E(H)|≤31 (the displayed inequality gave |E(B)|≤1).
   Thus B is independent. Both sides have size ≤7, and among the
   cross edges at most one is absent. A low support has induced max
   degree ≤3. If it meets both sides, each selected side has at most
   four vertices, since the other-side witness can miss at most one
   cross edge. Both selected sides cannot have size four: each vertex
   of one side would require a missing edge, at least four holes.
   Thus every low support has size ≤7. Five low vertices give cross≤35,
   whereas high degree sum108 and |E(H)|≤36 imply cross≥36. Contradiction.

5. One degree7 and no degree10: H has eleven degree9 vertices,
   ≥99−73=26 high edges. Each high edge with a degree8 common low
   vertex is saturated; if not, its sole possible page is the
   degree7 vertex. For high vertex v let d be its H-degree and x
   its number of exceptional incident H-edges. Then
   3d−2x≤3(9−d), since each low neighbor contributes at most three
   to this page total. x≤3 by the cap on edge v–7 when it exists;
   x=0 otherwise. Thus d≤5, and d=5 only in the unique degree7
   support (at most 7 vertices). Sum H degrees ≤44+7=51<52.

6. D=6 mixed cases one degree7/two degree10 or two degree7/one
   degree10: 10–10 edges impossible (triangle degree sum ≥27).
   Every 10–9 edge has pages at most two, since its third degree
   must be ≤7. In the first case each degree10 has at most8 low
   neighbors and hence ≥2 degree9 neighbors, distinct edges; in
   the second it has at most6 low neighbors and hence ≥4 degree9
   neighbors. At least four unsaturated edges consume ≥56 of the
   retained budget while 18D=108 leaves only24. Contradiction.

7. D=4 one degree7 and one degree10: the degree10 vertex has
   seven possible low neighbors and so at least three degree9
   neighbors, each sharing the unique degree7 neighbor. Hence
   its edge to 7 is saturated by precisely those three degree9
   vertices. It has exactly three degree9 neighbors and meets
   all seven low vertices. The degree7 vertex cannot meet any
   degree8 vertex (would make a fourth page at 10–7).
   Every 10–8 edge must be covered by another degree8 and such
   a triangle saturates all its pages. The six degree8 vertices
   therefore induce a 3-regular graph. Each has degree8 with
   one degree10 neighbor, three degree8 neighbors, and no
   degree7 neighbor, thus four degree9 neighbors. Degree7 has six
   degree9 neighbors plus 10. The nine degree9 vertices have
   total degree81, with 3 incidences to 10, 24 to degree8, and
   6 to degree7. Their own internal edge count is 24>20 by Mantel.

This exhausts all 12 profiles including D=0. Together with #405's
upper construction it proves, on paper, the exact n=17 cap4 value.
The Lean contract must transport every structural count from actual
graphs (triangle-cover, high-edge pages, symmetry, degree partitions,
Mantel, and independent-dominating crown classification).
