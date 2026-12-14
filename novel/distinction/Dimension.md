# Minimum dimension from finite symmetry

For a finite set X with specified permutations, minimize d over injections into real Euclidean d-space preserving all squared distances under those permutations. For a graph use its full automorphism group. Edge lengths are free. This asks for the **least possible** dimension. Padding by zero coordinates always works. There is no claim about the physical dimension of spacetime or research priority.

## Sharp thresholds

| Resource | Minimum for dimension three | Witness |
|---|---|---|
| Points, allowing bare equality | 4 | Four interchangeable points |
| Points, nonempty noncomplete simple undirected graph | 5 | One edge and three isolated vertices |
| Edges under the same restriction | 1 | The same graph |
| Order of a prescribed symmetry group | 3 | A three-cycle fixing two points |

These minima concern different classes. The last row permits any prescribed group action. If arbitrary arities or arbitrary encodings are allowed there is no canonical cost in bits.

### Bare equality

Up to three points can use subsets of an equilateral triangle. On four points all squared distances must coincide. A regular tetrahedron works. For a planar equilateral triangle A,B,C of squared side L, four times the squared determinant of the two sides is 3 L². A point U at squared distance L from all three would give another circumcenter V=A+B+C−2U with squared separation 6L from U, impossible. See Dimension.tetraLower and tetraUpper.

### The graph threshold

On four points write the six adjacency bits in order AB AC AD BC BD CD. Color each pair by its adjacency and sorted endpoint degrees. Automorphisms preserve these colors. Small.classify checks all 64 masks in the kernel, excluding the two constant ones by hypothesis. Small.fourGraph constructs a planar table constant on every color class. Its seven choices are the four ways to choose a triangle center and the three ways to choose square diagonals. Every table has six nonzero entries, hence the coordinates separate all labels. These arguments require only preservation under graph automorphisms. In particular, they do not require all nonedges to be equidistant.

For five points let UV be the sole edge. The other three points A,B,C are freely interchangeable with U and V fixed individually. Even their cyclic permutations suffice. A,B,C must be equilateral, and U,V both circumcenters. Dimension.noPlane excludes this configuration by subtracting squared distances and applying the determinant identity above. Dimension.bipyramid attains it with

$$
(2,0,0),\quad (-1,\pm\sqrt3,0),\quad (0,0,\pm\sqrt8).
$$

UV has squared length 32 and all nine nonedges have squared length 12. The full graph group acts by isometries. The same proof works for the complementary graph. This construction even distinguishes edges from nonedges by distance.

### A weaker requirement suffices

Let T³ be the identity with T moving at least one point. Then the minimum is **three iff T fixes at least two points**. A moving orbit supplies the triangle. For the upper bound label points injectively by numbers n(x) and use (n(x),n(Tx),n(T²x)). For an involution just use the first two entries, which also covers the trivial action. Thus no group of order below three suffices.

For the converse take distinct natural labels and change the least in each orbit to zero, increasing the others by one. Take the three successive codes a,b,c and project to

$$
(\sqrt3(a-b), a+b-2c).
$$

Cycling coordinates preserves the projected distances. Equal projections require the two triples to differ by a constant vector. Both have minimum zero, so the vectors agree. A nonzero slot recovers the original point by undoing its shift. The all-zero triple can only come from a fixed point. This proves injectivity precisely when there is at most one fixed point. The moving triangle excludes the line in the planar case.

## Formal scope

Run `bash check.sh` with Lean 4.36.0. The three files use Init. The coordinate arguments are polymorphic over fields, with characteristic zero, square roots and separation by squared distance supplied where needed. Real numbers meet those hypotheses. CyclicDimension.Embeds uses the generator directly. Preservation for powers follows by iteration. The graph-to-color argument, the interpretation of positive tables as injections, real specialization and zero padding are written steps. No claim of a bundled Mathlib graph or EuclideanSpace formalization.

## Written extension to every single permutation

Let T permute a nonempty finite set. Write L for the set of distinct cycle lengths greater than one, f for the number of fixed labels, and N for the order of T. Take a set D of divisors of N greater than one. Call it admissible when

$$
\forall l\in L,\qquad \operatorname{lcm}\{d\in D:d\mid l\}=l,
$$

where the empty lcm is one. Then the exact least dimension, allowing dimension zero, is

$$
d_{\min}=\mathbf 1_{f\ge 2}
+\min_{D\text{ admissible}}\big(\mathbf 1_{2\in D}+2|D\setminus\{2\}|\big).
$$

**Necessity.** Translate the image by its centroid. All inner products are now determined by the squared distances by double centering. Permuting the centered vectors preserves the Gram matrix and hence every linear dependency (take squared norms). Thus it defines an orthogonal map on their span, with Nth power the identity. Decompose it into fixed lines, sign lines, and real rotation planes by pairing nonreal conjugate eigenvalues. Each nonzero component has period equal to its block order. The period of a vector is the lcm of the orders it uses. Injectivity gives each point its exact original period. Taking the distinct nontrivial block orders gives an admissible D. Each such order costs at least the dimension charged above. Two different fixed images require at least one fixed line by subtraction.

**Sufficiency.** Use one sign line for order two if selected, and one plane rotating through 2π/d for each selected d greater than two. Include one fixed line exactly when f ≥ 2. For each moving cycle of length l, take a vector supported on precisely the selected blocks dividing l, nonzero in every one. It has period l. Rescale the representatives to mutually distinct positive norms and take their orbits. Place the fixed labels at distinct points on the fixed line, or use the origin for a sole fixed label. Orthogonality and the periods guarantee the required injection. Repeated moving cycles cost no additional dimension.

**Exactly three** occurs in precisely these two cases.

1. There are at least two fixed labels and L is a singleton {m} with m ≥ 3.
2. There is at most one fixed label, L contains at least two lengths, and for some m ≥ 3 it is contained in {2, m, lcm(2,m)}.

Indeed a moving budget of two with a period above two buys a single rotation order. A moving budget of three can add one sign line. In the second case m can be taken to divide N, since L contains m or lcm(2,m). For example the cycle types (3,1), (3,1,1), (2,3), (2,3,6), and (3,5) require dimensions 2, 3, 3, 3, and 4 respectively. The last example rules out any general three-dimensional ceiling from specifying one permutation.

This section uses the real orthogonal spectral theorem and is a written proof only. The Lean proof of the order-three threshold above is independent of it.
