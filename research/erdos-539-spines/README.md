# Directed shadow budgets: paths, corners and coupled multiplicities

This is a reusable structural development for the cofactor shadow
problem (Erdős #539), not a claim to settle its unrestricted asymptotic
question or the twelve-point threshold. It uses the same vector model
as the earlier finite-threshold development: for a finite set
\(F\subset\mathbb Z^I\), write
\[
D(F)=\{(x-y)_+:x,y\in F\}.
\]
No bound on the ambient dimension or coordinate magnitudes is imposed.

## 1. A path consumes the zero budget

Fix a coordinate \(i\), and let
\[
B=|\{d\in D(F):d_i=0\}|.
\]
Suppose \(t_0<\cdots<t_{r-1}\) are occupied \(i\)-levels,
each fibre has strictly more than \(B/2\) points, the first fibre
contains at least two points, and every consecutive positive gap
\(t_{k+1}-t_k\) carries exactly one full shadow.

Then
\[
\boxed{r+1\le B.}
\]

**Book proof.** Choose a coordinate \(j\) distinguishing two points in
the first fibre. If the next fibre were constant in \(j\), translating
it by the two differently labelled points would give two disjoint
copies of that fibre; their ordinary differences cannot fit into the
zero-shadow bucket paired with the singleton forward bucket. Thus the
variation propagates along the path. Uniqueness of the forward shadow
forces every point of a higher fibre to have \(j\)-coordinate at most
every point of the preceding fibre. The fibre minima in \(j\) therefore
decrease strictly along the path. Subtract their representatives from
one nonminimal \(j\)-point in the first fibre. These give \(r\) distinct
nonzero shadows with zero \(i\)-coordinate. Add the zero vector.

Crucially, **no uniqueness condition on nonconsecutive gaps** is needed.
The clique form, for a chosen set of large fibres, is also proved.
The odd thin-projection corollary says that when \(B=2c+1\), \(c\ge1\),
and every positive gap carries one full shadow, then for \(r\ge2\)
occupied levels,
\[
|F|\le cr+2c.
\]
For each pair of fibres the ordinary difference bound gives sizes
summing to at most \(2c+2\). Either one fibre exceeds \(c+1\), forcing
all others below that size, or the large fibres have size \(c+1\)
and the singleton-gap budget allows at most \(2c\) of them.

## 2. The coupled multiplicity invoice

Project points and their shadows to arbitrary finite codes, with the
compatibility that the directed shadow code of a pair depends only on
the two point codes. Let \(A,B\) be distinct occupied point-code
fibres. If \(w_+,w_-\) count the full shadows in their two directed
projection buckets, then
\[
\boxed{|A|+|B|-1\le w_+w_- .}
\]
Indeed \(|A-B|\ge |A|+|B|-1\) in the torsion-free ambient group.
The map \(z\mapsto(z_+,(-z)_+)\) is injective and lands in the
product of the two full buckets. This pays both directions with the
same global budget, rather than independently balancing each coordinate.

For bounded positive integer weights, the constraint \(ab\ge t\)
is exactly the conjunction, for \(1\le k\le Q\), of
\[
a\ge k+1\quad\text{or}\quad b\ge\lceil t/k\rceil.
\]
Unary threshold bits charge exactly the total weight. This is an exact
arithmetic encoding, not a relaxation or a solver-trust assumption.

## Verified endpoints

- `Erdos539Stack.singleton_gap_path_budget`
- `Erdos539Stack.singleton_gap_large_fibers`
- `Erdos539Stack.odd_thin_projection_bound`
- `Erdos539Projection.projected_cross_budget`
- `Erdos539Threshold.product_threshold_cnf`
- `Erdos539Threshold.unary_total_card`

Local Lean 4.36 builds are warning-fatal; the named endpoint audits
allow only the standard three axioms and independent leanchecker
replay. The classical torsion-free Cauchy–Davenport lower bound is
explicitly imported. AI-assisted development; historical priority for
these formulations has not been established.
