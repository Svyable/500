# Frontier sweep II — 2026-12-13

Stacked on #52 at 92e054f21bd488ef5fc93fbfa3a11ae65ca32cf9. No registry action,
no changes to earlier certified snapshots. New written results do not inherit the
Lean status of their donors. Historical priority remains provisional except where
known prior work is explicitly identified.

## 1. Rota: exact local-ring boundary (written)

The field no-lookahead theorem at #40 and second-round veto extension #55
(0f996547ae14ed6193ad6c8779a89fbaab66228c, dedicated run 49175050192 SUCCESS)
are stronger starting points than the original portfolio.

For any nonzero commutative ring R and n≥2, the offline vector-basis
rearrangement property over R holds iff R is local and the same property holds
over its residue field. The analogous equivalence holds for the no-lookahead
game. Here a basis is an invertible n×n matrix, and each terminal column must
be a basis over R. For a local ring, reduce entries modulo the maximal ideal;
a determinant is a unit iff its residue is nonzero. Conversely every
invertible matrix over the residue field has an invertible lift, since
arbitrary entry lifts have determinant a unit. Thus both offline and online
strategies transfer, including the same second-round veto.

For the converse, take two distinct maximal ideals m1,m2. CRT gives t∈R
with t=0 mod m1 and t=1 mod m2. Let E_ij(t)=I+t e_ij and
A=E_12(t) E_21(-t) E_12(t). A is invertible, reducing to identity in
the first residue field and to a signed swap of the first two labels in
the second. Give n−1 identity bases and A as the final basis. In every
column, the identity bases must use n−1 distinct labels (otherwise neither
residue determinant could be nonzero), leaving the same unique missing
label in both fields. The final row uses every label once, including a swapped
one, which cannot fill the same missing label in both fields. No rearrangement
exists even offline. Thus a nonlocal ring fails even with only one nonidentity
input. In dimension p+1 with odd p, this gives an exact ring classification
for rings with residue field of characteristic p in the local case.
This elementary transfer is not asserted to be historically novel.

## 2. Trifference: finite projection bound, exact Walsh cost

Pin isolated snapshot a8e96a3fc66923f655dbe0fd1c0a48ada308d3a2,
Census.signed_moment, Projection.projection, FiniteBound.density_bounds.

Write M=|C|. For each k, the projection count B_I of ordered distinct
pairs agreeing on I obeys 0≤B_I≤M(M−1) and B_I≥M²/3^k−M.
The signed census upper bound is sum_I (|I|−4) B_I ≤ 8(3^n−M2^n),
dropping a nonnegative defect. For k<4 apply the upper count, for
5≤k≤K apply the projection lower count, and for k>K use zero.
This implies A M²+B M−8*3^n≤0, where
A=Σ_(j=0..3) (j−4) C(n,j)+Σ_(j=5..K)(j−4) C(n,j)/3^j,
B=8*2^n−Σ_(j∈{0..3}∪{5..K})(j−4) C(n,j).
For K=floor(n/3)+1 and every integer 25≤n≤72, the BigInt checker
scales by 3^K, finds the least integer l satisfying
n*l²*2^(2n)≥32*3^(2n), and the largest u satisfying
u*2^n≤2*3^n. It checks positive polynomial values at l,u, and
either a nonpositive quadratic coefficient or nonnegative derivative
at l. The generic interval positivity lemma is Lean-certified below.
All 48 length checks PASS. Therefore n*M²*(2/3)^(2n)<32 in this range.
For n≥73 use the #52 moment threshold. For 1≤n≤7 use the Elias bound.
For 8≤n≤24 use Kurz's published T(7)=16 (arXiv:2310.13563) and
T(n)≤(3/2)T(n−1): restrict the first letter to each two-symbol pair,
project onto the remaining coordinates, and sum the three bounds.
The projection is injective if the restricted set has at least three words,
since a duplicate projected pair would violate trifference with any third;
if at most two words the bound holds directly. This proves the all-positive-
length strict leading bound, on paper using the published small-length result.
The 48 finite checks are not yet Lean, nor is the code-level wrapper.
No priority claim for the all-length inequality.

### Exact local projective norm
Pin #54 (db60da42359cbb30590512a1102f5cda6d9aed36, dedicated run
49174605828 SUCCESS). Its signed kernel has leading exponent cost 2R.
For a≥1, set K(x,y,z)=a^([x≠y]+[x≠z]−1). Under simultaneous letter
permutations and swapping y,z its orbit values are (a^-1,1,a,a)
on all-equal, mixed (x equals exactly one), y=z≠x, all-distinct.
Each sign atom f(x)g(y)h(z) symmetrizes to an orbit vector.
The following four atoms suffice; entries are twelve times the values:
  (12,12,12,12), (12,−4,12,−4), (−12,−4,4,4), (−4,−4,−4,12).
Their nonnegative coefficients are respectively
(1+a)/2, 3(a−1)²/(8a), 3(a²−1)/(4a), 3(a−1)²/(8a).
Direct algebra gives K and total mass 2a−1. The functional
−mixed + repeated + distinct has absolute value at most one on all
512 sign atoms (the scaled finite check is Lean), and evaluates on K
to 2a−1. Since every bounded three-vector is a convex combination
of sign vectors, and symmetrization cannot increase coefficient mass,
this proves the exact real separable signed coefficient norm.
Tensoring gives the factor (2e^t−1)^n rather than e^(2nt).
The first-order local exponent cost 2 is optimal within this class.
No new composed exponential code-size rate is claimed; the December 12
Girardi–Della Fiore–Lami–Dalai proof and #54's retuned argument have
separate dependencies.

VerifiedCore.lean was compiled, Lean 4.33.1 / Mathlib
0df444a360eaa60ab8c11dca51a86af692955474, warnings fatal, exit 0.
walsh_dual uses only propext; mass_scaled and quadratic_positive use
propext, Classical.choice, Quot.sound. replay.mjs independently confirms
the four orbit vectors, all 512 sign cases, and the 48 projection certificates.
No external solver or native evaluation is used for these checks.
The real norm adapter and tensor-product transport are written only.

## 3. Erdős–Kleitman: exact one-outsider stability (written)

Priority correction: #53 credits Frankl–Kupavskii (arXiv:1701.04107v2)
for e(14,4)=15992. Do not market that exact value as new. The #52
classification and the following local stability question are distinct.

For n=13,14 and |A|=15−n, let P_A={F: |F|+|F∩A|≥4}.
If a no-four-matching family has exactly one member F outside P_A,
then its cardinality is at most 7908 for n=13, or 15948 for n=14,
and both are attained for every fixed A. This is NOT a global
Hilton–Milner theorem (more than one outsider is not covered).

Give special elements weight two and all others weight one. Total weight
is 15. Enlarge F to weight exactly three (add ordinary elements; there are
enough), yielding F'. All three weight-four sets partitioning the
complement of F' are in P_A; at least one must be deleted from each
such partition, or they and F form a four-matching.

The complement has weight 12. If it contains no special element, it has
12 ordinary elements; under uniform partitions into three 4-sets each
specific set occurs with probability 3/C(12,4)=1/165. At least 165
deletions are necessary, and removing all 4-sets through one fixed point
attains it. With one special, there are ten ordinary elements:
a uniform partition has one special-plus-two set and two ordinary
4-sets. Occurrence probabilities are 1/C(10,2)=1/45 and 2/C(10,4)=1/105.
At least 45 deletions are necessary, attained by deleting all 45 sets
containing the special. With two specials, there are eight ordinary
elements. Mix uniform partitions with specials together (probability
1/29) and split (28/29). The both-special set has probability 1/29;
each given one-special-two-ordinary set has probability (28/29)/28=1/29;
each ordinary 4-set has probability (1+1/29)/70≤1/29.
At least 29 deletions are necessary, attained by deleting the 29
weight-four sets through a chosen special.
For the global minimum over F' choose a triple of ordinary elements,
so both or all specials remain. The attaining family removes exactly
these 29 or 45 sets disjoint from F and adds F. Any matching involving
F must partition its complement into three weight-four sets, so the
chosen deletion blocks it. This proves |P_A|−29+1 and |P_A|−45+1.
The finite partition probabilities and counting proof need Lean closure.

## 4. Contact extensions: a new shared-direction cap (written)

Use #50 and #52's Costs argument. Write t for the number of extendible
triples and L for all alternate-mask/extra-direction incidences. Each
extra k is outside the original paired directions, can be used by at
most two triples, and has unique singleton-zero word Q_k. Each incident
triple S has a word P_(S,k) with zero set S∪{k} and entries opposite Q_k
outside that set. Suppose two distinct triples S,T share k and k'.
The three distinct words P_(S,k),P_(T,k),P_(S,k') can separate only on T:
on S two are zero, at k two are zero, at k' the first two agree,
and outside these sets they all avoid zero. Thus Q_k and Q_k' must
differ on T. For a given triple the two alternate representations force
one of two complementary patterns for Q on that triple, by the frame
normalization. Three shared directions are impossible. Hence each
unordered pair of triples shares at most two extra coordinates.
If U denotes the number of used extra directions, L−U counts double uses,
so L−U≤2*C(t,2). Together with U≤n−d and the prior bound:
  L ≤ min(2(n−d), n−d+2*C(t,2)).
This improves the multiplicity budget at fixed t and large n.
Attainment for arbitrary L remains open. No global size improvement yet.

## 5. Erdős #460: sharp growth for single-blocker exchange; tail reduction

#260 at cca0e4bb27758aee2e04ec3a6d95d1afc89d3b32 has a passing dedicated
run 49175026652. #259 polylog-prefix theorem also green. #261 at
a4bc22039521a9a3a9a991c16d574b2b03797b28 has passing rejected-loss job
49177157323, but unrelated jobs were still queued at inspection.

For any compatible batch rejected uniquely by one selected b, each
inserted a>b has a distinct prime p|gcd(n−a,n−b); then a≥b+p,
so sum 1/a≤sum_(p|n−b)1/p. Split that prime sum at log n.
The small terms sum to log log log n+O(1) by prime Mertens.
There are at most log n/log log n large factors, each contributing
at most 1/log n. Thus every such exchange gain is at most
log log log n+O(1), uniformly in b. #52's construction with b=1
attains the same leading coefficient, with arbitrarily small additional
displaced weight. Consequently the limsup of maximal single-blocker
compatible gain divided by log log log n is exactly 1.
This is a written asymptotic composition, not an unrestricted greedy theorem.

The #261 tail sandwich also gives a uniform constant upper bound for the
full greedy tail a≥ceil(sqrt n): use Brun–Titchmarsh at modulus 1,
count primes in (n−y,n] by ≤2y/log y, and partial summation. The prime
reciprocal tail is at most 2 log(log n/log X)+O(1/log n) at X≥sqrt n,
plus the unit contribution O(1/n). The composite correction π(sqrt n)/X=o(1).
Thus limsup of the tail at sqrt n is ≤2 log 2. This is an analytic
corollary needing formalization; the bounded polylog prefix still leaves
the whole middle range up to sqrt n, so original #460 is open.

## 6. #650: tensor-power upper witness (written with exact checks)

#37 head 4f9fce31dcb39434358aa63336cdccdfee42da70 has passing exact
f3_thirteen workflow 49137713304, and #45 certified f3(17)≤16.
The first failing size is in [14,17]. The 14–16 computational exclusions
do not yet close the Lean adapters.

Tensor the exact P17 gadget from FinalGadgets.lean at f1e9dfc... in
base 64. Each pair (w,v) of k-digit strings has distinct 2w+v,
and the three pools w,v,w+v have sizes 6^k,4^k,6^k (no carries).
For arbitrary k let D bound all 2w+v, Q=D!, M sufficiently larger
than 3DQ, N=M+DQ. CRT gives X>M such that X≡2Qw mod M+Q(2w+v).
The three multiples are X−2Qw, X+M+Qv, X+2M+2Q(w+v); the preceding
and following multiples lie outside the open 3N window. Thus
  f3(17^k) ≤ 2*6^k+4^k.
In particular f3(289)≤88 and f3(4913)≤496. The digit counts for
k=1,2,3 passed replay.mjs exactly. This is explicit finite amplification,
not a claim of a better known Katz–Tao exponent or of a new CRT mechanism.
The existing comparison with distinct-gap progression kits and the
historical Green–Ruzsa donor must be credited.

## 7. Other high-value lanes

- Sidon insertion repair (#36 certified, #42 exterior forest dedicated
  run 49159496761 FAILED): the two-role uniqueness gives a directed
  graph on collision certificates with outdegree ≤1 even for interior x.
  Every undirected connected component has at most one cycle (each edge
  is a head-tail sharing; heads and tails each have unique ownership).
  The mixed minimum cover = number of vertices − maximum matching (#36).
  In a pseudoforest a maximum matching can always take a leaf edge:
  swap the neighbor's existing matching edge if necessary, then remove
  both endpoints. After exhausting leaves, discard isolated vertices;
  each remaining cycle of length h contributes floor(h/2). Thus an exact
  algorithm works for all x, using the two midpoint endpoint choices
  from #36. Written; not a global Sidon asymptotic improvement. Repair
  failed #42 CI first.
- Atlas 391 (#56 head 113ec4f..., run 49176451779 SUCCESS):
  for a twin-prime-specific sequence, the existing admissible template
  packing lemma can pack floor(k/2) disjoint translated copies of {0,2}
  beyond any cutoff. Fewer misses force a surviving twin pair. The
  1/2 limiting tolerance is sharp for arbitrary deletion: color the
  integer offsets by floor(a/2) mod 2; every edge of difference 2
  crosses colors, so deleting the smaller color eliminates all twin pairs.
  This is a target-specific sharpening, not a new claim about #56's
  single universal sequence or an unconditional twin-prime theorem.
- #514 #100–102 and #517 #88–90: no new resolution from this pass.
  Preserve the existing registry entries and exact scope. #517's
  unconditional global Fabry gap closure remains open.
- Atlas 339 #47: still computational+written full dual certificate;
  no new end-to-end Lean. Atlas 426 #39/#46: donor/provenance and
  exact period theorem gates remain separate. No promotion here.

## Rerank by mathematical impact, then distance to certification
1 Rota no-lookahead + second-round veto (green); local-ring boundary written.
2 #650 sharp first-failure frontier (certified sandwich [14,17]).
3 #460 actual greedy exchanges + prime-tail reduction (finite core green).
4 Trifference all-length and exact signed-norm obstruction; composed rate
  remains unverified, prior exponential result explicitly credited.
5 Erdős–Kleitman classification + one-outsider stability, not known e14 value.
6 Atlas 391 universal sequence and target-specific resilience.
7 Contact extensions multiplicity.
8 Sidon insertion repair (existing #36 green, #42 red), broader #30 still open.
9 Atlas 339 / 426 / #514 revision candidates pending respective audits.
10 #517 deep global research, no unconditional headline.

For Palomar readiness, the isolated trifference snapshot remains the
first fully packaged candidate, but user requested attack before submit.
Rota #55 and #650 #37/#45 should be next standalone packages. No
registration, merge, or exact-head CI claim for this new research branch.
