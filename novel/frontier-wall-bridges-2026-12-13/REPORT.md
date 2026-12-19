# Wall-breaking and bridge-building — 2026-12-13

Research branch after #58. The dedicated exact-head workflow for #58 at
c89bcaf982a8a0458bb327b8b6d57b30c149e4df returned SUCCESS. That proves its finite core, not its written apex claims. #59 at acf5217011b87ec114170c93ce3a67615e590841 also has successful dedicated "Trifference upper bound" and "verify" jobs. No existing submission snapshot changed, no priority or registry claim.

## 1. Erdős #514: order-zero fixed-fraction obstruction, with sharp decay scale

This is a new written construction relative to Svyable/erdos-514 #100–#102
(order four and sharp fixed additive width 2pi) and our #58 (written order
three). It concerns the stronger fixed-positive-fraction of maximum modulus
path condition, not the outstanding M^epsilon question or the escape-length
question. The annular width below is multiplicative, not the earlier fixed
additive width.

Let R_j=4^j, s_j=(-1)^j, j>=1. Define

    B(z) = product_{j>=1}(1+z^2/R_j^2)^j
    P(z) = product_{j>=1}(1-s_j z/R_j)
    F(z) = B(z) P(z).

The product converges locally uniformly: on each disk the sums of the
absolute perturbations of individual linear/quadratic factors, with the
quadratic repeated j times, are bounded by convergent sums
sum 1/R_j and sum j/R_j^2. Thus F is entire, F(0)=1, and its infinite
distinct real zeros make it transcendental. Splitting the product at
J=floor(log_4 r), each j<=J contributes O(j log r) to log B(r); the
tail j>J contributes O(J+1) using log(1+x)<=x and the geometric series.
Likewise log P*(r)=O((log r)^2), where P*(r)=product(1+r/R_j).
Hence log M_F(r)<=O((log r)^3) and the order is exactly zero.

### A common comparison scale for both halves

For r>=4 choose j>=1 nearest to q=log_4 r, so r/R_j lies in [1/2,2].
For l≠j put x_l=min(r/R_l,R_l/r), so
x_l<=2*4^(-|l-j|)<=1/2 and sum_{l≠j} x_l<=4/3.
For either real sign and every such l, the ratio of (1+r/R_l)
to |1-s_l (+/-r)/R_l| is <=(1+x_l)/(1-x_l).
Since log((1+x)/(1-x))<=4x for 0<=x<=1/2, their product is <=
K=exp(16/3). Choose the good real sign -s_j. The central linear factor
then exactly equals 1+r/R_j. Thus, with M=M_F,

    K^(-1) B(r) P*(r) <= M(r) <= B(r) P*(r).

All products used in division converge with positive denominators; the
selected real point is not a real zero.

### Bad half-circles and angular separator

At r=R_j write z=s_j r exp(i theta), |theta|<=pi/2.
The jth normalized quadratic factor has modulus |cos theta|^j.
The jth normalized linear factor has modulus |sin(theta/2)|.
All other factors have modulus at most their positive majorants. Thus

    |F(z)|/M(r) <= K |sin(theta/2)| |cos theta|^j
                <= K / sqrt(j+1).

For the last inequality put u=cos^2(theta); sin^2(theta/2)<=1-u
on this half-plane, and (1-u)u^j<=1/(j+1) because
(j+1)u^j<=1+u+...+u^j.

For all r>=4, choose nearest j as above and write z=r exp(i theta).
With v=(r/R_j)^2 in [1/4,4], the square of the normalized jth quadratic
factor before raising to j is

    1 - [4v/(1+v)^2] sin^2(theta).

The bracket is >=16/25. In the two angular bands |sin theta|>=1/sqrt(2),
we obtain |F(z)|/M(r)<=K (sqrt(17)/5)^j.
In particular the imaginary axis is uniformly suppressed.

Every continuous escaping path either meets the imaginary axis at
arbitrarily large radii, or eventually stays in one open half-plane. In
the latter case it crosses every sufficiently large radius R_j of the
corresponding parity, by continuity of the radius. Therefore every
escaping path gamma satisfies

    liminf_{t->infty} sqrt(1+log_4 |gamma(t)|) *
                       |F(gamma(t))|/M(|gamma(t)|) <= K.

In particular a fixed positive fraction is impossible.

### Quantitative crossing of annuli by preconnected sets

For R sufficiently large, choose the next bad radius of each parity in
[R,16R], and define a continuous positive angular function h by taking the
appropriate radius in the two central sectors and interpolating in the
bands |sin theta|>=1/sqrt(2). Every point of its radial graph has normalized
modulus <=O(1/sqrt(log R)), by the preceding uniform angular and half-circle
bounds. The function |z|/h(arg z)-1, extended at z=0 by -1, is continuous.
Any preconnected set meeting radii <=R and >=16R therefore intersects
the graph. This is a uniform multiplicative-width barrier. No assertion
of a bounded additive width at order zero is made.

### Reverse attack: the decay scale is attained by one escaping path

For r>=4^3 put theta(r)=1/sqrt(1+log_4 r) and
gamma(r)=r exp(i theta(r)). For each l let
kappa_l=4(r/R_l)^2/(1+(r/R_l)^2)^2.
With nearest j, kappa_j<=1 and kappa_l<=16*16^(-|l-j|) for l≠j.
Summing geometric series gives sum_l l*kappa_l<=4(j+1).
As sin^2(theta)<=1/(1+q)<=1/4, log(1-x)>=-2x gives

    log(|B(gamma(r))|/B(r))
       = (1/2) sum_l l log(1-kappa_l sin^2(theta))
       >= -sum_l l*kappa_l sin^2(theta) >= -6.

For l≠j the same ratio estimate used for the good real ray gives
|P(gamma)|/P* at least K^(-1) times the central ratio.
For either sign of s_j that ratio is at least sin(theta/2), since
|1-rho exp(i theta)|^2 >= (1+rho)^2 sin^2(theta/2), and
cos(theta/2)>=sin(theta/2). Consequently

    |F(gamma(r))|/M(r) >= e^(-6) K^(-1)/(pi sqrt(1+log_4 r)).

Together with the universal liminf upper bound, this gives the sharp
order of the best achievable ratio along escaping paths for this
particular explicit F: (log r)^(-1/2), up to absolute constants.
Also M(r) grows faster than every fixed power (nonpolynomial entire;
or direct lower product bound); hence along gamma the weaker M^epsilon
condition holds for every fixed epsilon<1. This exhibits the distinction
between fixed fraction and power comparison explicitly.

Certification gate: infinite product convergence and nonzero comparisons,
complex-angle identities, geometric sums, asymptotic growth and connected
crossing must be composed in Lean. The new finite core and replay only
address scalar inequalities. The order-four fixed additive-width result
in #101/#102 is not inherited by this construction. Historical priority
of the order-zero path obstruction is unaudited.

## 2. Trifference: complete the all-positive-length leading envelope

Pin Svyable/500 #59 (acf5217011b87ec114170c93ce3a67615e590841):
Trifference.four_sqrt_two_39 is now green at its exact head and handles n>=39.
Use Sascha Kurz, "Trifferent codes with small lengths", arXiv:2310.13563,
Examples and Counterexamples 5 (2024), for T(8)=20.

The elementary binary-box incidence bound gives T(n)(2/3)^n<=2,
hence n[T(n)(2/3)^n]^2<32 for 1<=n<=7.
For every coordinate the three symbol fibers shorten injectively to
trifferent (n-1)-codes. Therefore T(n)<=floor(3 T(n-1)/2).
Starting B_8=20 and B_(n+1)=floor(3 B_n/2), exact integers show

    n*(B_n*2^n)^2 < 32*3^(2n)       (8<=n<=38).

All 31 cases independently replayed. Combining with #59 proves, in written
mathematics, the strict 4sqrt(2) envelope for every n>=1. No T(10)<=39
improvement is necessary for this leading-bound goal. (In fact even a
seed upper bound T(8)<=23 suffices by the same arithmetic.) The exact
small-code theorem from Kurz is a published finite result, not imported
as a trusted Lean hypothesis in any claimed PURE apex. It must be
independently certified or replaced by a smaller combinatorial upper bound.
Do not overwrite the existing Palomar snapshot.

## 3. Erdős #460: bridge pairwise-coprime packings to all fixed-power tails

Sources: anchored packing and actual greedy #257/#259/#261; #262 local
moment-to-greedy lane. The following direct elementary Selberg weight
argument does not need the prime-tail approximation, causality, or any
average over n. It applies to every pairwise-coprime packing, and hence
to the actual anchored scan. It does NOT prove a lower bound or resolve
divergence.

Let I be any interval of H consecutive positive integers, and A a
pairwise-coprime subset. For integer z>=1, remove from A the marks having
a prime factor <=z. At most pi(z) marks are removed, since each small
prime can divide at most one mark.

For the remaining sifted count choose squarefree-supported Selberg
weights lambda_d, d<=z, with lambda_1=1. Every sifted integer contributes
one to (sum_{d|m,d<=z}lambda_d)^2; all other contributions are nonnegative.
Expansion and the floor count yield

    sifted <= H sum_{d,e<=z} lambda_d lambda_e/lcm(d,e)
               + (sum_{d<=z}|lambda_d|)^2.

Here is a fully specified choice, with no optimizing solver:

    G = sum_{r<=z} mu(r)^2/phi(r)
    y_r = mu(r)/(phi(r) G)
    lambda_d = d sum_{k<=z/d} mu(k)y_(dk).

Möbius inversion gives y_r=sum_{r|d<=z}lambda_d/d and lambda_1=1.
Since gcd(d,e)=sum_{r|gcd(d,e)} phi(r), the quadratic is
sum_r phi(r)y_r^2 = 1/G.
For squarefree d,
|lambda_d| = [d/(phi(d)G)] sum_{k<=z/d, gcd(k,d)=1}mu(k)^2/phi(k).
Each product a*k, a|d, is <=z, and different pairs (a,k) are distinct.
Summing their contributions to G and using
sum_{a|d}mu(a)^2/phi(a)=d/phi(d) proves |lambda_d|<=1.
For nonsquarefree d it is zero.

Finally G>=H_z=sum_{m<=z}1/m: group those m by their squarefree radical r.
The sum of 1/m over ALL m with radical r is the product of geometric
series prod_{p|r}1/(p-1)=1/phi(r), including r=1. Thus the exact uniform
finite bound is

    |A| <= pi(z) + z^2 + H/H_z.

Choosing z=floor(sqrt(H)/log H) for large H gives

    |A| <= (2+o(1)) H/log H,

uniformly in the location of I and in the packing. In particular for
every fixed alpha in (0,1), let A_n(t) count selected positive offsets
a<=t at a single endpoint n. The same bound applies to the corresponding
mark interval. Partial summation (dropping the negative lower endpoint
term) gives

    sum_{a selected, n^alpha<=a<n} 1/a
           <= 2 log(1/alpha)+o(1).

The error is uniform in n and the packing. Thus for every fixed
positive alpha<1, full greedy divergence is equivalent to divergence
of its actual prefix below n^alpha, and bounded-cost subsequences are
equivalent to bounded such prefixes on the same endpoints. This extends
the sqrt(n)/polylog tail reduction of #58 down to any fixed power.
Combining with #259's bounded polylogarithmic prefixes, the decisive
middle band is now polylog(n) to n^alpha, for arbitrarily small fixed
alpha. One must not replace "fixed alpha" by alpha(n)->0 and claim the
tail stays bounded; log(1/alpha) prevents that. The proof is purely an
upper bound and cannot resolve causal lower selection.

Finite exact replay: for z=1..40 verified inversion, |lambda_d|<=1,
quadratic identity, G>=H_z, sifted and packing inequalities in 1200
translated intervals. Kernel bridge requires finite Möbius inversion,
totient divisor sum, radical harmonic grouping and Abel summation.
No claim of novelty for classical Selberg sieve; contribution here
is applying the fully specified uniform estimate to all same-endpoint
packings and the #460 reduction.

## 4. Rota: sharp eight-veto theorem over F_3^4 and generic readiness

Source: #40 exact field strategy, #55 signed cancellation and single-veto
result, #58 depth cancellation. Use their actual definitions in
Transfer.lean, Freeze.lean, Opening.lean and Strategy.lean.

### Rank-four exact finite bridge

Normalize the first basis to the identity by coordinate change. For each
second-row permutation r of {0,1,2,3}, its signed readiness score has the
form

    sign(r) sum_{t in S_4} c_t prod_{j=0}^3 B[r(j),t(j)].

Indeed, in each column the three standard vectors from rows one, three
and four must be distinct or the column determinant vanishes. The missing
coordinate t(j) is a permutation (each standard label occurs three times
across those rows), and t(j)≠j. Expanding the second vector in the missing
coordinate gives the stated monomial. The integer coefficient c_t is
the sum over permutations u,v in rows three/four, with every column a
permutation, of sign(u)sign(v) times the product of the four column
signs. This is the literal specialization of placed(couple ... B r).

Exact enumeration of the 24^3 possibilities gives c_t=0 on permutations
with fixed points, 4 on the three double transpositions, and -2 on the
six 4-cycles. Hence over characteristic three all nine derangement
coefficients equal 1; ignore the nonzero sign(r) for support counts.

For F_3, row multiplication by nonzero scalars multiplies each readiness
score by the product of the scalars, and row relabeling permutes the
scores up to signs. Thus normalize each row's first nonzero entry to 1
and take unordered sets of four of the 40 projective points in F_3^4.
An exact C++ enumeration (no floating arithmetic, no solver) tests every
four-subset for invertibility and all 24 second placements. The count of
invertible unordered sets is 63,180, matching |GL_4(F_3)|/(2^4*4!).
The support histogram is:

    9:9449, 10:8502, 11:768, 12:11298, 13:3264, 14:6504,
    15:6080, 16:7560, 17:2496, 18:4080, 19:1608, 20:1059,
    21:416, 24:96.

Every basis has at least nine nonzero scores; by the existing ready.step
and ready.finish invariant, at least nine second permutations can
withstand every later adversarial basis. Hence any eight second-round
vetoes can be survived over F_3 in dimension four. Nine is sharp:
for the second basis also equal to the identity, every nonderangement
repeats a first-row vector in a column and cannot be completed. Veto
all nine derangements. This is an exact computational + written theorem;
not yet a kernel-certified universal theorem, not claimed for larger
characteristic-three fields. The coefficient computation and finite
normalized enumeration need a kernel reflection bridge.

### Generic full freedom after a ready prefix

For any field and any fixed ready prefix of a board, at the next row the
score for each possible permutation is a polynomial of total degree n
in the entries of the newly arriving n by n basis matrix. Each determinant
uses one vector from that row, once per column, so it is multilinear in
the row vectors. By ready.step at least one score is nonzero at some
invertible B (in fact for each B some score is nonzero). Relabel the input
basis vectors to transport that nonzero value to each prescribed
permutation; the sign only changes by a unit. Thus every score polynomial
is nonzero. The same argument applies to second-row scores after the
first row using #40. Their product times det(B) is a nonzero polynomial
over the field.

Over an infinite field the complement of its zero locus is a nonempty
Zariski-open set, and every permutation in the new row preserves readiness
on that set, even against arbitrary subsequent adversarial bases.
For a uniformly random invertible B over F_q, q>n, the elementary
Schwartz-Zippel bound and P(det(B)≠0)>=1-n/q give probability of at least
one vanishing score <= n*n!/(q-n) (truncate at 1). This is a generic or
probabilistic theorem, not a universal veto count for arbitrary fields
or arbitrary bases. It transports the exact determinant invariant,
not merely existence of an offline arrangement.

## 5. Atlas #391: complete two-gap resilience Pareto frontier

Extend #58's exact diagonal 2/5 resilience. For prescribed nonnegative
integer x,y, the minimum cardinality of an admissible offset set U with
tau_2(U)>=x and tau_4(U)>=y is

    K(x,y)=max(2x, 2y, ceil((3x+2y)/2)).

Moreover equality x,y (not just >=) is simultaneously attainable.
Here tau_g is the minimum deletions to hit all pairs at difference g.
The lower bound uses #58's path decomposition: the two gap graphs are
matchings, and 3 tau_2+2 tau_4<=2|U|.

For the upper bound use admissible consecutive alternating path blocks
with (x,y,vertices) equal to (1,0,2),(0,1,2),(1,1,3),(2,1,4),(1,2,4),
(2,2,5),(2,3,6). Each is a prefix of the appropriate gap-2 or gap-4
alternating block; mod 2,3,5 directly proves admissibility (larger primes
are automatic). If y<=x/2, take y copies of (2,1,4) and x-2y gap-two
pairs. If y>=ceil(3x/2), take floor(x/2) copies of (2,3,6), a (1,2,4)
block if x odd, and enough gap-four pairs. In the middle, x=2m even:
allocate m two-gap-two blocks with y contributions 1,2,3 to sum to y,
possible for m<=y<=3m, cost 3m+y. If x=2m+1, take one x=1 block with
y contribution 0,1,2 and allocate the m two-gap-two blocks similarly;
cost 3m+2+y. These attain the maximum expression. Boundary x=0,y=0
is the empty set.

To combine different blocks while preserving global admissibility, for
every prime p<=K choose a residue missed by each block independently.
Translate each block by CRT to make its missed residue 0 modulo all
such primes. Add large distinct multiples of their common primorial
to separate the blocks by >4. This creates no cross-gap edges and
preserves admissibility; p>K automatic. Thus the construction is
uniform for all x,y. Padding with isolated CRT offsets yields the exact
feasible region at any larger cardinality. Independent integer DP
verified all 10,201 pairs x,y<=100. At x=y the formula recovers floor(2k/5).
This is a finite extremal test-set theorem, NOT a conclusion about
existence of twin or cousin primes without a near-complete-shift premise.

## 6. Remaining walls, bridge hypotheses and priorities

- #650: #37 through-thirteen, #45 upper witness seventeen, #68 exact
  fourteen packets. The actual-window -> complete enumerator adapter
  and kernel proof of the 14..16 exclusions remain. #58's CRT amplification
  is a written upper bridge; it does not prove a lower bound.
- #517: #91's imaginary-translation defect gives a log-curvature density
  floor under an analytic extraction premise. The new #514 product has
  infinitely many zeros, so it cannot be cloned into the finite-fiber
  Fabry counterexample lane. Indeed a finite-fiber entire function of
  finite order reduces by factorization to a polynomial times exp(polynomial);
  the order-zero case is polynomial. No new global curvature extraction.
- Contact extensions: #50 local maximum and #52/#57 incidence work still
  need global mask-density control to feed the exponential moment.
- e13/e14: numerical e14 prior art is Frankl–Kupavskii, #53; equality
  propagation and inverse shifting still need independent kernel closure.
- #426: unrestricted cyclotomic characterization donor audit remains.
- #339: exact LP computational certificate must be kernel-composed.
- #1168/#1218: distinguish local ZFC statements from conditional apex.

Priority for new proof effort: (1) #514 order-zero sharp path scale,
(2) Rota rank-four sharp veto (kernel reflection), (3) #460 uniform
fixed-power tail + genuinely causal middle-band lower bound,
(4) trifference all-length bridge + independent small code upper proof,
(5) #391 Pareto theorem, (6) #650 adapter, (7) global exponential
trifference composition. Existing standalone Palomar snapshot remains
unchanged; no Palomar action.
