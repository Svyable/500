# Finite projection bridge (25–38)

Parent: #59 @ acf5217011b87ec114170c93ce3a67615e590841.
The original isolated Palomar snapshot is not changed.

Let M be the code cardinality and z(j) the total ordered distinct-pair
collision count over all subsets of size j. The existing census yields
a signed moment bound. For each j<4 the upper count is
choose(n,j)*(M²−M); for j≥4 the projection lower bound is
3^j*z(j)≥choose(n,j)*(M²−3^j*M). Drop the positive tail above
K=floor(n/3)+1, and multiply through by 3^K.

ProjectionSum.lean derives exactly Q(n,M)≤0 from these three explicit
integer input inequalities. ProjectionFinite.lean proves Q(n,M)>0
whenever n*M²*4^n≥32*9^n, 25≤n≤38 and M*2^n≤2*3^n.
The binomial recurrence is proved equal to Nat.choose for all n,k,
and every one of the fourteen coefficient/endpoint/shape checks is
kernel-reduced (not native_decide). The interval lemma works for
both concave and increasing convex quadratics.

The two files compiled on Lean 4.33.1, Mathlib
0df444a360eaa60ab8c11dca51a86af692955474, warnings fatal, exit 0.
Five printed axiom reports, only standard axioms. Dedicated exact-head
CI added. This is not yet the code-level trifference theorem at 25:
the subset-cardinality grouping, conversion of rational coll to literal
integer ordered-pair count, and transport to the existing 4.36.0 code
package remain. A local grouping attempt was blocked by a missing
Mathlib.Data.Fintype.Fin olean. It is not included in the checked core.
Once composed with #59, this covers all n≥25. The published small-length
route in #57 is separate. No priority or exponential-rate claim.

## Additional written bridge: Rota score slices

Pin #55, 0f996547ae14ed6193ad6c8779a89fbaab66228c, SecondVeto.lean,
TwoMoment.one_mark and Opening.filter_proj.

For normalized first basis I and second basis B, let
w(r)=placed(couple a b 1 B r) and Y=B^-1. For fixed position i,
choose j≠i. The exact single-position slice identity is
sum_{r:r(i)=x} w(r) =
det(B) * (M a b i j : K) * (1−B[x,i]*Y[i,x]).

Proof: in the grid of one_mark put proj B Y x at position i of
row b, identity at all other unmarked positions. Multiply row b by B.
By B*Y=I this masks out every row except row x at the marked position;
the surviving row equals the original B row. Partition placed into
frozen second-row permutations, as in sum_couple. The permutations
with r(i)≠x contribute zero, those with r(i)=x contribute exactly
w(r). The transfer theorem pulls out det B and one_mark evaluates the
remaining grid. M_ne supplies the nonzero scalar.

Consequently the number of certified viable second choices is at least
the largest number of entries B[x,i]*Y[i,x]≠1 in any row OR column.
For each fixed position or fixed vector label, the nonzero-slice
witness permutations are pairwise distinct. In particular if B is
monomial this guarantees at least p viable permutations, hence permits
p−1 adaptive second-round vetoes in that class. If B is Flat, all
one-coordinate slices vanish, and the existing #55
exists_four_of_zero_slices applied to the nonzero score family proves
at least four viable choices, hence three vetoes in that class.
Do not conflate these two classes with a uniform bound for all B.
The general two/three-support nonflat wall remains. The slice identity
and its consequences are written only; the next Lean target is
sum_couple_slice using the existing freeze partition proof.

## Transfer to extremizer rigidity

Svyable/erdos-650 PR #69 supplies BridgeLab.rigid_slack, a compiled
generic lemma: if w*d is a term of a nonnegative integer slack budget,
d≥0 and w exceeds the total slack, then d=0. This is the exact dual
rigidity rule used in #52's membership propagation for e(13,4) and
e(14,4). The finite propagation trace and inverse-compression proof
still need their own Lean adapters; importing this lemma is not
certification of the classification.

## #460 and other walls

The existing fixed-power localization and #261 prime-tail bridge do
not control the middle band. The new #262 local cone bridge is a
promising same-endpoint route, but its uniform shell moment estimate
is not supplied here. No new pointwise #460 or #517 proof is claimed.
