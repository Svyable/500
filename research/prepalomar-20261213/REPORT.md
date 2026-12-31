# Pre-Palomar sharpening pass — 2026-12-13

Research branch only. No submitted or previously certified snapshot is modified.
No priority claim. New conclusions below are **written** or **computational + written**
unless explicitly identified as a compiled Lean lemma. The original theorem/axiom/CI
statuses do not transfer to these extensions.

## 1. Trifference: strict bound from n = 73 (previously 768)

Pin: Svyable/500 @ a8e96a3fc66923f655dbe0fd1c0a48ada308d3a2,
FiniteBound.lean, Contact399.finite_bound, density_bounds, defect_nonneg.

Let m=|C|(2/3)^n. The signed moment theorem gives
`(n-16)m^2+32m+defect ≤ 32 + a(n)m^2+b(n)m`,
where a(n)=2n(28/29)^n+256(15/16)^n and b(n)=2n(29/30)^n.
All terms in a,b are decreasing for n≥73. Exact rational evaluation gives
a(73)<68/5 and b(73)<123/10. Hence
`(n-148/5)m^2+(197/10)m≤32`.
If nm²≥32, then m>0 and (197/10)m≤(148/5)m², so m≥197/296.
The latter inequality forces the left side above 32 at n≥73, contradiction.
Therefore n*m²<32, equivalently sqrt(n)*m<4sqrt(2).
The raw finite inequality does not force the strict bound at n=72:
its positive quadratic root is about 0.67122003, whereas sqrt(32/72)=2/3.
At n=73 the corresponding root is about 0.66095109 < sqrt(32/73).
This is an obstruction to the same raw inequality alone, not a trifferent code counterexample.

**Compiled core:** Threshold.lean, PrePalomar.finite_moment_threshold,
Lean v4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474,
warnings fatal, exit 0; printed [propext, Classical.choice, Quot.sound].
No proof placeholders. The exact 4.36.0 isolated code-level wrapper and
Comparator have NOT been run. Next: port this lemma and apply it to
finite_bound, density_bounds and defect_nonneg; cast to real and add a fresh Challenge.

Also sharpen the old explicit remainder at n≥768. Put r=4sqrt(2), s=sqrt(n).
The old square-bound proof already yields s((n-16)m+16)≤r(n-4), hence
m≤r/s-16/(n-16)+12r/((n-16)s).
Subtract the original envelope r/s-16/n+12r/(ns).
The difference is (-256+192r/s)/(n(n-16))≤-216/n², because
r/s≤5/24 at n≥768. This extra fourth-order saving is written only.

## 2. Erdős–Kleitman: classify every extremizer at n=13 and n=14

Pin #34 (4b3f20c2457cd1696d9291aaf518701586cdee27) and
#44 (48e0cb200787418207e1aae2b8a356bef8c7b42f).

Candidate full theorem: every maximum no-four-matching family is
P_A={E: |E|+|E∩A|≥4}, with |A|=15-n. Thus there are C(13,2)=78
labelled extremizers at n=13 and 14 at n=14.

**Exact computational propagation** (audit-extremizers.mjs).
For an extremizer equality forces all sets of size at least five,
and exactly S=837 (n=13) or 1079 (n=14) small masks. Write the existing
valid dual rows as a_j·x≤b_j with integral positive weights w_j;
c=sum w_j a_j≥D entrywise and B=sum w_j b_j.
Then
`B-D S = Σ_j w_j(b_j-a_j·x)+Σ_i(c_i-D)x_i`.
All summands are nonnegative integers. Every row with weight larger than the
slack is tight; every coefficient excess larger than the slack forces x_i=0.
Together with all valid downward shift implications and Σ x_i=S,
ordinary binary bound propagation determines all variables.
Replay over the pinned cert.json data:
- n=13: slack 286, all 1093 small masks determined in six passes, 837 ones.
- n=14: slack 18, all 1471 small masks determined in six passes, 1079 ones.
In both cases these are exactly the P_A memberships with A the first 15-n labels.
The JS checker is exact integer and checks coverage, RHS, slack, propagation,
and the final membership vector; it relies on the prior certified row validity,
not on a new LP solve. The propagation itself is not kernel-checked yet.

**Written inverse-compression lemma.** Let S_ij be the standard downward
compression (replace j by i where possible). Suppose S_ij(F)=P_A and F
has no four matching. Two-element fibers under transposition of i,j
preserve membership cardinality under the shift. If i,j have equal special
status, P_A is invariant on each fiber, so F=P_A. If j is special but i is
not, P_A cannot be the shifted image (the singleton fibers would point up).
Otherwise i is special and j is not, and every nontrivial fiber chooses
either its i-member or j-member; all other memberships are fixed.

At n=14, the flexible fibers are triples i∪B, j∪B, for B a 2-subset of
the remaining 12 labels. Two disjoint B,B' cannot choose opposite sides:
the resulting disjoint triples leave eight labels, partitionable into two
4-sets, both in F, a contradiction. The graph of disjoint 2-subsets is
connected: for any two pairs, choose a pair outside their union.
Thus every flexible fiber chooses the same side.

At n=13, let k be the other special label. The flexible fibers are the
2-sets {i,k},{j,k}, and the triples i∪B,j∪B for B a 2-subset outside i,j,k.
Opposite choices between the 2-set fiber and any triple fiber yield two
disjoint sets with total size five, leaving eight labels for two 4-sets.
Therefore all flexible fibers again choose the same side.
It follows that F=P_A or its i,j relabelling. Reverse each step in the
existing finite compression induction to classify every extremizer.
The inverse argument is written, not Lean. Priority remains provisional.
Compare Chi–Wang arXiv:2605.06389 Theorems 1.2 and 1.4 (the latter for
sufficiently large s), and arXiv:2612.09792.

## 3. Online Rota: local-ring lift and a sharp obstruction to a naive ring lift

Pin #40 dadd99a6cfc919597643877a1d0997d4ebc90d0e, PrimeRota.Two.no_lookahead.
For any commutative local ring R whose residue field has odd prime
characteristic p, in dimension p+1 the same online game is winnable on
invertible R-matrices. Reduce each arriving matrix modulo the maximal ideal,
choose the winning permutation in the residue field, and apply it to the
original row before the next arrival. The terminal column determinants
are units because they are nonzero modulo the maximal ideal. This is a
direct written corollary, not a claim of historical novelty.

Not valid for arbitrary commutative rings, even products of good fields:
take n=p+1 and R=(F_p)^n. First basis standard in every factor; second
basis in factor t is the cyclic shift by t of the standard basis.
Whatever second-row permutation is chosen, at any fixed column there
is a factor in which the second vector equals the first. The terminal
determinant in that factor is zero no matter how later rows arrive.
This gives a concrete obstruction to a common permutation over a product.

Rank-three boundary: for an invertible second basis B in standard
coordinates, all six column-normal determinants vanish exactly when
the six transversal entry products are constant on each parity class.
Let the two values be E,O. Then E³=O³ and det B=3(E-O).
Invertibility forces a primitive cube root E/O. Conversely a 3x3 Fourier
matrix over a field containing such a root produces the obstruction.
Independent normals imply Hall completion for every third basis.
This boundary is **known**, explicitly Bollen–Draisma (2015), Remark 4.1,
arXiv:1312.5953; not new. It can provide the p=2 local-ring/residue-field
boundary after formalization. All ring and rank-three additions are written.

## 4. Contact extensions: total multiplicity budget

Pin #50 fbc2a0283a5dde1a9ffffb1eade96b87932a8b89, in particular Costs.md.
At a mask q of degree d≥5, let L be the number of pairs (r,k) where r
is an alternate mask on an extendible triple S and k is an extra paired
direction for r outside S. The triple S is uniquely determined by r
(the frame theorem says r differs from q in all three positions).
Claim:
`L ≤ 2(n-d)` and `|C| ≥ 2d+L+ceil(L/2)`.

The written cost argument already shows every k is outside J(q), and
the two contacts at r in direction k have zero sets relative to q equal to
S∪{k} and {k}, denoted P and Q. The Q is unique for this k, because k is
not paired at q. For a fixed S,k the two alternate masks would demand
different Q projections (the two constant nonzero choices), so at most
one alternate can use S,k. Distinct extendible triples are disjoint.
If three different triples use k, their P words fail trifference:
on each triple the other two words agree (both opposite the common Q),
at k all three are zero, and everywhere outside these triples and k all
three avoid zero. This is the argument in Costs.md, now applied to *all*
incidences, not merely one chosen per triple.
Thus each k is used at most twice. All L P words are distinct by their zero
sets; the Q words at the used directions are distinct and disjoint from
the P words and the 2d original contacts. This proves both bounds.
The existing single/double blocks attain the bound at L=t, with t
extendible triples; attainment at arbitrary larger L and a global density
consequence are open. Written only, based on the written Costs lemma.

## 5. Erdős #460: quantitative exchange gain

Pin Svyable/erdos-460 #257, d08ef7ddc3265fa6a346bdb1d1b8bcec70843ceb.
For fixed positive b,L, one can find arbitrarily large endpoints n, with
b selected, uniquely rejected compatible insertions, and extra removed
weight ≤1/L, such that
`W(T)-W(G) ≥ (1/b!) log log log n - O_(b,L)(1)`.
This is a written strengthening using the classical prime reciprocal
Mertens theorem; it is NOT yet a Lean theorem or proof of #460.

Use the previous construction with F={b+b!p : b<p≤P prime}. Choose D
a multiple of b! in [P^A,P^A+b!] for a fixed sufficiently large A>1,
and n=b+(D+1)∏_(b<p≤D) p. For large P, D exceeds all targets and any
specified cutoff. The old CRT uniqueness/compatibility argument applies.
Each displaced extra selection a>D shares a distinct prime q>D with
one target f∈F. Since q divides a-f and a>f, 1/a≤1/q.
The product of these distinct primes divides the product of n-f over F;
its log is at most O(D|F|), from the same primorial bound as #257.
Set Q=D P². Primes q>Q contribute at most
O(D|F|/(Q log Q))=O(1/(P log Q)).
Primes D<q≤Q contribute at most
sum_(D<q≤Q) 1/q = log(log Q/log D)+o(1)
=log(1+2/A)+o(1), by the prime reciprocal Mertens theorem.
Choose A so this limit is below 1/(2L), and then P large.
Thus extra removed weight ≤1/L with polynomial D, not exponential D.
Also W(F)=(1/b!) log log P+O_b(1); log n=O(D) implies
log log log n≤log log P+O_A(1).
The exchange identity W(T)-W(G)=W(F)-1/b-W(R) proves the asserted rate.
The missing Lean bridge is a uniform interval prime reciprocal bound
(or the standard Mertens theorem) and the quantitative parameter selection.
No bound on the greedy sum itself follows; pointwise divergence stays open.
