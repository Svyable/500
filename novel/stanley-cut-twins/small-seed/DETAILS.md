# A 42-vertex restricted U-polynomial counterexample

**Statement.** For each integer d ≥ 1, there are nonisomorphic trees on
(42,170,682,ldots), in general (N_d=(32cdot4^d-2)/3) vertices, with
equal (U_{4cdot2^d-2}), where (U_k) keeps terms with at most (k+1)
components. In particular (Phi(6)le42<46) and (Phi(14)le170<766).
This refutes [Aliste-Prieto–de Mier–Zamora, Conjecture 15](https://arxiv.org/pdf/2002.08186#page=11).
It does not determine either minimum or refute unrestricted Stanley.

## Two savings: a better seed and no unnecessary connectors

Represent a rooted tree by the rooted trees attached to its root. Let
(L=[]), (P=[L]), (A=[[L,L,L,L],[P,P]]), and
(B=[[L,L,P],[L,L,P]]). They have 11 vertices each and are not rooted
isomorphic: a child of A has four children, unlike both children of B.
Each rooted cut monomial records a root component and a multiset of
remaining sizes. For 0, 1 and 2 cuts those multisets of monomials agree;
`seed_agrees` checks the exact parents and every one of the 56 cut sets
per seed. The third grade differs (independent negative control).

Write (F) for the rooted cut polynomial with weight (t) per cut,
(z^{s-1}) for a root component of size (s), and (x_s) for a
detached component of size (s). Let (D(z^{s-1})=x_s), extended
linearly over the other variables. With the one-vertex offset in the
root exponent, **identifying two roots** multiplies their polynomials.
Let (a=F_A,b=F_B). Pair four copies as (AA|BB) and (AB|AB) using
root identification, so the halves have polynomials (p=a^2,s=b^2,q=ab).

For intermediate rounds join both halves to a fresh root by two edges.
The two new polynomials are (Jp,Js) and ((Jq)^2), with
(Jx=zx+tDx): a kept child edge contributes the extra (z) for its
child root, while a cut child edge contributes (tD). If (t^rmid a-b),
then (p-q,s-q) are both multiples of (t^r) and
(p+s-2q=(a-b)^2) is a multiple of (t^{2r}).
The identity
[
Jp,Js-(Jq)^2=J(p-q)J(s-q)+Jq,J(p+s-2q)
]
therefore gives order at least (2r). Replacing the (t) in (J)
by a fresh variable first, the constant coefficient in that variable
is zero because (ps=q^2). Thus the order is at least (2r+1).
This is `wedge_round_gap`.

For the final round put a **single edge between the two wedge roots**.
The uncut contribution (D(z,ps)) equals (D(z,q^2)) exactly.
The cut contribution differs by (t(Dp,Ds-(Dq)^2)), a multiple of
(t^{2r+1}) by the same identity with (J=D). This is `bridge_gap`.

## Counting and nonisomorphism

The rooted pair starts at ((r,n)=(3,11)). An intermediate round
maps this to ((2r+1,4n-1)); a final bridge produces (4n-2)
vertices with agreement through (2r) cuts. Solving these recurrences
gives the displayed sequence and cut budgets.

If (A,B) differ as rooted trees, their root child multisets (X,Y)
differ. The three identified-root halves have multisets (2X,2Y,X+Y),
and none of the first two can equal the third by cancellation.
This proves rooted nonisomorphism at each intermediate round. At the
final bridge, both halves have the same order; the bridge endpoints
are precisely the two centroids. Indeed, deleting either endpoint
leaves the opposite half and components smaller than half, while
deleting any other vertex leaves a component containing the opposite
half and the nearer bridge endpoint. Any unrooted isomorphism must
preserve the central edge, hence must match rooted halves. They cannot
match, by the same child-multiset cancellation.

## Evidence and scope

- `Seed.lean`: finite rooted seed, kernel reduction; no admissions.
- `Lift.lean`: algebraic lift for an arbitrary commutative ring and
  additive closing map commuting with the old grade; standard axioms.
- `audit.py`: two independent seed formulations and an exact
  component-multiplicity replay for the 42-vertex ordinary pair, with
  a held-out seventh-cut grade that distinguishes the trees.
- Rooted-polynomial semantics, centroid transport, and instantiation
  as a single ordinary graph theorem are proved in writing,
  not claimed as an end-to-end Lean endpoint. No literature priority claim.
