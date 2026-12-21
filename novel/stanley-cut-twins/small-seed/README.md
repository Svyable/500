# 42 vertices, six cuts, one bridge

Two nonisomorphic trees on **42 vertices** have the same restricted
(U_6)-polynomial. The predicted minimum was 46.
This refutes [Conjecture 15](https://arxiv.org/pdf/2002.08186#page=11),
not Stanley's unrestricted conjecture. It proves (Phi(6)le42),
not that 42 is minimal.

**The seed.** Brackets denote a root with the listed children. Put
(L=[]), (P=[L]), and take
[
 A=[[L,L,L,L],[P,P]],qquad B=[[L,L,P],[L,L,P]].
]
Both have 11 vertices. Exactly one child of A has four children;
neither child of B does.

Let (a,b) be their rooted cut polynomials: a deleted edge contributes
(t), the root component of size (s) contributes (z^{s-1}), and
each detached component of size (j) contributes (x_j).
The shared grades are shown below. The notation (s:S) records the
root size and the sorted detached sizes; a superscript is a multiplicity.

| Cuts | Common rooted deck |
|---|---|
| 0 | (11:arnothing) |
| 1 | (6:5) (2), (9:2) (2), (10:1) (6) |
| 2 | (1:5,5) (1), (4:2,5) (2), (5:1,5) (6), (6:1,4) (6), (6:2,3) (2), (7:2,2) (1), (8:1,2) (10), (9:1,1) (17) |

Thus (t^3mid a-b). The table follows by cutting the seed branches
and is checked from the explicit parents in [Seed.lean](Seed.lean).

**The bridge.** Identifying two roots multiplies their polynomials
(the exponent (s-1) accounts for the shared vertex). Make one tree
by bridging (AA) to (BB) and the other by bridging (AB) to (AB).
Here juxtaposition means identifying roots. Each half has 21 vertices.
Let (p=a^2, s=b^2, q=ab). Let (D) close a root by replacing
(z^{s-1}) with (x_s) linearly while leaving (t,x_j) as coefficients.

When the bridge is kept, the two contributions agree exactly:
(D(zps)=D(zq^2)). When it is cut, the difference is
[
tigl((Dp)(Ds)-(Dq)^2igr)
=tigl(D(p-q)D(s-q)+Dq,D(p+s-2q)igr).
]
Both (p-q) and (s-q) are multiples of (t^3), and
(p+s-2q=(a-b)^2). The displayed difference is therefore divisible
by (t^7). This is agreement through six cuts.

**Why the trees differ.** In each tree, the bridge is the unique
edge splitting it into equal halves. Any isomorphism must send
a rooted half to a rooted half. If the child multisets of the two
seeds are (X
e Y), the halves have multisets (2X,2Y) in one
tree and (X+Y,X+Y) in the other. Neither (2X) nor (2Y) can
equal (X+Y). This proves nonisomorphism.

[Details and the 170-vertex extension](DETAILS.md).
[Lean](Lift.lean) checks the bridge identity; the ordinary-graph
interpretation is the written argument above. [Exact replay](audit.py)
checks all multiplicities through six and a disagreement at seven.
No priority or minimality claim.
