# Markov uniqueness with a large prime power in 3m − 2

[ProofAtlas v36, December 17, rank 468](https://www.proofatlas.ai/data/open-problems/top500-v36-status-6-neon-1.json).
The full conjecture asks whether a common maximum determines a positive Markov
triple up to permutation. This directory proves a subcase. No priority claim.

Take any two triples with 0 < a ≤ b ≤ m and 0 < c ≤ d ≤ m satisfying
a² + b² + m² = 3mab and c² + d² + m² = 3mcd. Write Q = 3m − 2.
For any odd prime p and positive n with P = pⁿ dividing Q,

* `Markov.unique` proves (a,b) = (c,d) if Q ≤ 5P.
* `Markov.unique_scaled` also permits 4Q ≤ 15 min(a,c) P.
* `instanceFive` checks the boundary Q = 5 × 8269589 at m = 13782649.
  The pair is (34,135137). The proof supplies the triple and checks primality
  by kernel reduction of trial division through 2876.

## Argument

The prime hypothesis excludes m = 1,2. Equal first entries force equal
second entries since otherwise b+d = 3ma > 2m. Order the competitors by a < c.
Write x = b−a, y = d−c. Then x² + m² = Q a(a+x), and likewise for y.
First 5x < 2m by comparing Q(1+x) with x²+m² on [2m/5,m].
Indeed 25 times their difference is
(5x−2m)(13m−5x) + m² + 25Q − 50x, strictly positive there.
Squaring the bound and using a² ≥ 1 gives 5ax + 2 < 2m.
Apply this twice. Since c ≥ 2, we get 5(x+y) < Q.
Also 15a(x+y) < 4Q. Either hypothesis gives x+y < P.

Yet P divides (x−y)(x+y). Its prime cannot divide both factors, since
that would force p to divide x, then m, then 2. Thus x = y. The norm
identity gives a(a+x) = c(c+x), impossible for a < c.
The remaining case requires ruling out collisions for which every such P
fails both size tests.

## Provenance and replay

See [Baragar](https://doi.org/10.4153/CMB-1996-001-x) and
[Zhang, Theorem 2](https://arxiv.org/abs/math/0612620) for prior companion
tests, including Zhang's factors 1, 4 and 8. See also the
[written power bounds](https://itsdavis.com/solved-conjectures/results/markov-uniqueness/power-bounds/)
for related sum and difference arguments. This proof uses only Lean 4.36.0 Std.

Run `bash check.sh` with the pinned toolchain. The script builds into a fresh
directory, audits the expanded statement and transitive axioms, replays both
modules with leanchecker and requires rejection of a wrong coordinate.

## Coupling both companions

For arbitrary odd primes p,r and positive exponents n,k write

    3m − 2 = pⁿ f,    3m + 2 = rᵏ g,    L = lcm(f,g).

`Markov.collision_bound` proves that distinct sorted triples with maximum m
force **m ≤ 8L⁴**. Hence `Markov.unique_coupled` proves uniqueness for
**8L⁴ < m**. The strict inequality matters. Both statements use the original
positive Markov equation. No height estimates or finite verification ranges
are assumed.

### Why the signs can be coupled

Assume a < c after exchanging triples. Equal first entries were handled in
`sameLeft`. The Markov equations give 2ab,2cd ≤ m here. Indeed ab ≤ m
first, and a²+b² ≤ 1+(ab)² ≤ 1+mab, so 2mab ≤ m²+1.

Modulo each odd prime power the corresponding squares agree. Each power
divides a difference or a sum, since a common prime divisor of both would
divide m and then 2. Clear both denominators with L. Write X for the chosen
combination of b−a and d−c and Y for that of b+a and d+c.

| Signs on the second triple in X,Y | z | t |
| --- | --- | --- |
| −,− | −d | a−c |
| −,+ | c | a+d |
| +,− | −c | a−d |
| +,+ | d | a+c |

In every row X=b+z−t and Y=b+z+t. Put Z=|z| and let W be the other
coordinate of the second triple. There are integers J,K with
LX=(3m−2)J and LY=(3m+2)K. Subtract to get

    (3m+2)(K−J) = 2Lt − 4J.

Since −L < 2J and J < L, equality K=J would force −1 < t < 2.
All four rows exclude that. Using |t| ≤ 2W−1 and W ≥ 2 gives
3m+2 < 5LW, so 2WZ ≤ m forces Z < L. The same identity gives |K−J| < L.

Adding instead gives 2Lb ≡ 2(K−J)−2Lz modulo m. Therefore m divides

    (2La)² + (2(K−J)−2Lz)².

This positive integer is at most 8L⁴ because a ≤ Z < L. The same two
numerators occur in both steps.

### Checks and limitations

* `instanceCoupled` proves the pair at 48928105 is (433,37666), including
  kernel-checked primality. Run `bash check.sh` for all ten modules.
* `coverage_limit` checks (1,10946,28657) and proves no eligible choice of
  powers passes this size test. This is a limitation of the criterion.
  It gives no pair of distinct triples.
* `python3 example.py` separately checks the arithmetic at 36332699889481
  with cofactors 17 and 65. This larger illustration uses Python trial
  division and is outside the Lean audit.

The two-companion argument alone leaves the region
m ≤ 8L⁴ for every available choice, including maxima without an eligible
pair of odd prime powers. Compare the individual companion power bounds
linked above. No claim of mathematical priority is made.

## Three factorizations at one maximum

Keep the same two factorizations and additionally write m = sᵉ h for any
odd prime s and positive exponent e. For distinct triples, all the following
hold for the **same** choices of prime powers.

| Declaration | Necessary condition |
| --- | --- |
| `collision_three` | m = uv with u ≤ 2L² and v ≤ 5L³, and sᵉ ≤ 5L³ |
| `cross_bound` | 4 max(a,c) < h² |
| `collision_cofactors` | m < L²h⁴ |

The last inequality is strict. Equality is covered by `unique_cofactors`.
The first row's prime-power inequality and the second row also have
uniqueness corollaries `unique_three` and `unique_cross`.

### Factoring the norm

Assume a < c as above. Put B = K+J, D = K−J, w = t−a, so the second pair
(z,w) is a simultaneous sign change or permutation of (c,d), possibly both.
The two cleared equations read

    2L(b+z) = 3mB + 2D
    2L(a+w) = 3mD + 2B.

Subtracting the Markov equations and cancelling 9m²−4 gives
B(2La−B) = D(2Lz−D). Consequently the exact norm factors as

    D² [(2La)² + (2D−2Lz)²] = (B²+D²) [(2La−B)²+D²].

Both factors are positive since D ≠ 0. We have |aB|, |aD| ≤ L.
The difference B²−D² = 2L(aB−zD) is nonzero since |z| > a.
Thus 2La² ≤ L² and the two factors are at most 2L² and 5L³.

An odd prime dividing m cannot divide L. If it divided both factors,
subtraction would force it to divide a or La−B. The second cleared
equation would then force it to divide w in the latter case. Both are
excluded by descent in `Coupled.lean`, replacing m by 3ab−m and reordering.
So the entire prime power divides one factor.

### Crossing the original pairs

The identity

    (bc−ad)(bd−ac) = m²(ab−cd)

places s²ᵉ in one of the two positive factors. A shared odd prime would
divide both a²+b² and b²−a², contradicting the same descent. Both factors
are strictly below bd. Since 2b ≤ m and 2cd ≤ m, this gives 4c < h².
The companion proof also gives m ≤ 16L²c². When |z| = c this comes from
the original norm, and when |z| = d it follows from d < L and m ≤ 3cd.
Together these yield m < L²h⁴.

### What these tests decide

* `close_previous_escape` settles m = 28657 using the crossed products.
* `joint_example` settles m = 111242465 with pair (29,1278818).
  Here f = 337, g = 1, h = 5. Both the old quartic and the new cubic
  inequalities allow this value. The joint bound excludes a collision.
  This example does not assert independence from every other criterion.
* `size_escape` checks (1,75025,196418). For every eligible choice of
  powers the quartic, cubic, crossed size and joint size inequalities
  are all compatible with this maximum. This refutes universal coverage
  by those inequalities. It supplies no second triple.

Unrestricted uniqueness remains unresolved here. The numerical tests lose
the requirement that the two exact factors, the signed coordinates and
the crossed products all come from one pair of triples. For prior work on
the prime-power case see [Zhang's elementary proof](https://arxiv.org/abs/math/0606283).
The checked examples illustrate the criteria and carry no record claim.

## Exact realization and the 196418 escape

`kill196418` proves that every sorted positive triple with maximum 196418
has smaller entries 1 and 75025. This resolves the earlier size-test escape.
It makes no finite verification record claim.

If a competitor (c,d) has c = 1, use `sameLeft`. Otherwise 2cd ≤ m
and 2 ≤ c ≤ d give c ≤ 313 and d ≤ 49104. For each of 17, 53 and 109
the prime's square divides either 75025c−d or 75025d−c. Thus each of
the eight choices imposes three linear congruences on the same point.
For each choice `Realize.lean` supplies positive u,v such that

    0 < uc + vd ≤ 313u + 49104v < (17 · 53 · 109)² = 9645007681.

The three congruences imply that the rightmost modulus divides uc + vd.
For example, when all three choose the first form the weights are
(18756,128557). The kernel checks divisibility and the bound for all eight
rows. The proof works on the entire rectangle. The negative control changes
18756 to 18757 and requires rejection.

## Exact reduction for arbitrary maxima

For m ≥ 2, take any integer root t of

    t² − 3mt + 1 ≡ 0 (mod m²).

Find the **least** v in 1 through m admitting an integer u with
−m < u < m and u ≡ tv modulo m². This always exists by placing the
m+1 residues of 0,t,…,mt in m intervals of length m and taking a difference.
The test is

    v ≤ u   and   2vu ≤ m.

`first_hit_reduction` proves that unrestricted uniqueness is equivalent
to at most one passing root class modulo m² for every m ≥ 2. It includes
the original small cases m = 0,1 on the triple side.

1. A sorted triple (a,b,m) gives t ≡ b/a modulo m² by coprimality.
   Conversely if 0 < a ≤ b, 2ab ≤ m and b ≡ ta modulo m², the positive
   multiple 3mab−a²−b² of m² is below 2m². Hence it equals m².
2. Any hit (v,u) for this root satisfies ua = vb. The determinant is
   divisible by m² and its magnitude is strictly below m². Minimality gives
   v ≤ a and hence u ≤ b. Thus the first hit passes whenever any triple
   exists for this root. A passing hit itself yields a triple.
3. Two triples give the same root class exactly when they agree.
   The remaining implication is to exclude two different passing root
   classes at the same m. The reduction alone does not establish this.

See `Slope.lean` for the two directions and `First.lean` for the first-hit
test. The proof uses only Lean Std. No priority claim is made.

## Two passing roots and the two norm equations

`Gap.lean` works with arbitrary m ≥ 2. Suppose t and u both pass and
are distinct modulo m². For every positive Q dividing m² and dividing
either t−u or t+u−3m, put H=m²/Q. Then

    x² + y² + 3mxy = H²

has a positive integral solution (`pass_norm`), and H² ≥ 9m+10
(`pass_spacing`). In particular, equal or conjugate roots modulo m²
cannot give two distinct passing classes.

The two orientations occur together. Since m² divides
(t−u)(t+u−3m), `paired_norms` gives positive A,B with AB=m²,
A dividing t−u, B dividing t+u−3m and gcd(A,B) dividing 4.
Both H=A and H=B must solve the norm equation. The gcd restriction
follows by squaring 2t−3m and using the root equation.

### Transport from the actual hits

Write the triples as (a,b,m),(c,d,m) with a<c. For the first orientation
take (z,w)=(c,d), and for the second take (z,w)=(d,c). Set

    U = bz−aw,   V = 3maw−bw−az.

Then U,V are positive and U²+V²+3mUV=m⁴. The orientation gives Q | U.
The identity aV=(b−3ma)U+m²z and the inverse of a modulo m² give Q | V.
Divide both entries by Q. This argument allows composite Q without choosing
prime powers individually.

### Converse for the norm and a numerical test

`squares_iff` proves the norm equation is equivalent to the existence of
one positive multiple k of three for which both H²−(3m+2)k and
H²−(3m−2)k are squares. Forward, use k=xy and reduce modulo three.
Backward, add and subtract the two square roots and divide by two.
Their parities agree and the larger absolute root gives positivity.

For m=pⁿh with p odd prime and n positive, the crossed products put
Q=p²ⁿ in one orientation. Hence H=h². Since (x²−1)(y²−1) ≥ 0,

    (3m+2)k ≤ h⁴ ≤ 3mk+k²+1.

`unique_gap3` excludes the gaps between consecutive multiples of three.
At m=205272962, h=1682, the integer 12997 satisfies this interval but
is inadmissible. The target lies strictly between the upper endpoint for
12996 and the lower endpoint for 12999. `gap_roots` proves uniqueness
of the passing class, and `gap_example` gives (1325,51641). A second
checked example at 298045301 gives (233,426389). These illustrate the
criterion and carry no verification record claim. The separate
`unique_power` test uses the necessary inequality 9m²(h−1) < h⁸.

The simultaneous square conditions are necessary for a collision.
Their sufficiency for producing two passing roots is not proved.
`exclude_pair` exposes a sufficient exclusion hypothesis. The general
first-hit uniqueness implication remains open here.

The two norm equations and power-bound strategy follow the
[written derivation crediting Webster Heffern](https://itsdavis.com/solved-conjectures/results/markov-uniqueness/power-bounds/).
The stronger exponent in that source is outside this formalization.
Run `bash check.sh` to replay all ten modules and the negative controls.

## Exact compatibility of the two norms

`Glue.lean` gives the converse with explicit compatibility tests.
For m ≥ 2 the following are equivalent by `paired_iff_collision` and
`paired_iff_two_pass`.

* Two distinct positive sorted Markov triples have maximum m.
* Two distinct root classes pass the first-hit test at m.
* The following two norm equations have **aligned** solutions.

Take positive integers A,B,x,y,z,w with AB=m². Write
N(x,y)=x²+y²+3mxy. Require N(x,y)=B² and N(z,w)=A².
Set U=Ax, V=Ay, X=Bz, W=Bw, F=V+X and G=W+U.
Compute

    Δ = 9m²−4
    p = (3mF+2G)/Δ
    q = (3mG+2F)/Δ.

Require exact integral division, 0 < p ≤ q, q+X ≤ mp and p invertible
modulo m². Lean checks exactness by substituting the integer quotients
in 3mp−2q=F and 3mq−2p=G. The tests do not quantify over Markov triples.

### Why these checks suffice

Put r=q+X and s=p+U. The difference of the unscaled norms is
Δ(ps−qr), so equality forces ps=qr. Factor the positive integral matrix
as p=ac, q=ad, r=bc, s=bd by taking out the gcd of its first row.
Ordering gives a ≤ b, c ≤ d and a*d < b*c. Initially b ≤ ma and d ≤ mc.

Let E=3mab−a²−b² and T=3mcd−c²−d². The first norm gives ET=m⁴.
The key is to keep the divisibility m² | XV supplied by the original
factorization. For R=pU+rV and S=pU+qV we have

    R = c²E,   S = a²T,   RS = p²m⁴,   R−S = XV.

Thus m² divides R and S. Indeed R/m² and S/m² differ by an integer
and their product is an integer. Reducing the first fraction forces its
denominator to divide its coprime numerator squared. Since p=ac is a
unit modulo m², E and T are multiples of m². Both are positive by the
initial bounds. Their product forces E=T=m², which tightens the bounds
to b,d ≤ m.

### Why the tests are necessary

Order distinct triples by a<c. Then d<b. Compute U=bd−ac, V=3mac−bc−ad,
X=bc−ad and W=3mad−ac−bd. They are positive, and UX=m²(ab−cd).
Split m²=AB with A dividing U and B dividing X. The identities
aV=(b−3ma)U+m²d and aW=(b−3ma)X+m²c give A dividing V and B dividing W.
The inverse formulas recover ac and ad exactly. Conversely the formulas
above explain why independent solutions without alignment do not suffice
for this proof.

The repeated triple (1,2,5) has both unscaled norms equal to 625 but
X=0. The audit checks this diagonal case and rejects a weakened ordering.
The open step is to exclude aligned solutions for every m ≥ 2.

## Recover the smaller witness from one residue

For m ≥ 2, `Decode.lean` proves `single_iff_collision` and
`single_iff_two_pass`. Only one ordered norm witness is searched.
The second witness is computed, and its norm and alignment are still
checked. This leaves unrestricted uniqueness open.

Order the radii A ≤ m ≤ B with AB=m². Write C(u,v)=3mu+2v.
In the earlier notation take (u,v)=(y,x) and retain (z,w) when A is
the smaller radius. Interchange these ordered blocks otherwise.
The first inverse equation reads

    A C(u,v) + B C(z,w) = Δ p,    Δ = 9m²−4.

Multiply by 9A and use 9AB=Δ+4. Thus the least nonnegative residue
R of −9A² C(u,v) modulo Δ represents 4 C(z,w). There is no division
by 2 modulo Δ, including at even m.

For positive z,w with N(m,z,w)=A² we have C(z,w) ≤ A² since
z²+w² ≥ 2w and 3mzw ≥ 3mz. The norm excludes m=2. Hence
8 C(z,w) ≤ 8m² < Δ. Also w < m. So R lies strictly between zero
and Δ/2, and the exact identity R=12mz+8w gives

    z = R div (12m),    w = (R mod (12m)) div 8.

This proves `unpack` even with only the first inverse equation.
For A=B=m, Δ divides 4(C(u,v)+C(z,w)), yet both summands after
scaling by 4 lie strictly in the lower half of the residue interval.
This contradiction proves `balanced_impossible`.

For A<m the two orientations in `Single` restore the original order
before checking `Aligned`. A collision would require the unique decoded
pair to pass every check. No descent for such a survivor is proved.

## Reverse reconstruction and unequal radii

`Reverse.lean` proves `scan_iff_collision` and `scan_iff_two_pass`
for every m ≥ 2. For each positive divisor A of m² below m put B=m²/A.
There is just one integer t to try per candidate, with

    0 < t,    3t² < m,    (3m+2)t² ≤ A².

Here t is the smaller entry of the radius-A witness. The identity
C(t,s)² = Δt² + 4N(m,t,s) recovers s by integer square root
(`mate_exact`). Try (z,w)=(t,s) and (s,t).

To recover the radius-B pair, simultaneously reverse the two ordered
pairs if necessary so that u ≤ v. Both inverse equations are available.
From A² > 3m and B² ≥ 3muv we get 9uv < m², hence 3u ≤ m−1 and
9v < m². In particular 4(C(u,v)+m²) < Δ. Multiplying the inverse
equation by 9B now gives the exact least residue

    R = (−9B² C(z,w)) mod Δ = 4 C(u,v).

The low digit 8v can exceed the radix 12m under these bounds. Instead
use the same square identity in the other direction (`reverse_exact`)

    u² = (R²−64B²)/(16Δ),    v = (R−12mu)/8.

`Test` rechecks both norms and restores both simultaneous orders before
checking the original alignment. Thus rounding never certifies a false
positive. The proof from a collision uses exact divisions throughout.

### A contradiction before full alignment

If B=kA, write S=C(u,v)+kC(z,w). Even the single equation AS=Δp
is impossible in the order u ≤ v. Multiplication by 9B shows Δ divides
4S. But C(z,w) ≤ A², so 0 < 4S ≤ 4(C(u,v)+m²) < Δ.
`chain_impossible` requires neither the unit condition nor the matrix
bounds. `no_chain_link` handles either order.

* At m=74, the pairs (1,6) and (4,24) give radii 37 and 148.
  Both norms hold, yet alignment fails (`norms_without_link`).
* At m=41693, the coprime radii 29929 and 58081 admit the smaller
  witness (31,231). The bound forces t ≤ 84. Kernel evaluation leaves
  only t=31 for the smaller norm. The reverse candidates (15938,51308)
  and (4403,47208) both fail the larger norm. `reject41693` excludes
  this split only.

An unrestricted proof still has to rule out surviving tests for
A < m < B with A not dividing B, or descend to a smaller collision.

## Coupling the decoded witnesses

`Mixed.lean` works for arbitrary splits AB=m², including A < m < B
with A not dividing B. For the ordered witnesses (u,v),(z,w) used by
`Link`, a successful alignment gives triples with

    uz = c²−a²,    vw = d²−a²,    vz+uw = 3ma²−2cd.

`assembleExact` keeps the four input entries attached to the recovered
product matrix. This matters when several norm witnesses are available.
`mixed_quotients` then gives three exact identities

    m²+(u+v)(z+w) = (3m−2)(a²+cd)
    m²+(u−v)(z−w) = (3m+2)(cd−a²)
    C(u,v)C(z,w)+4m² = (9m²−4)(a²+c²).

For m ≥ 3 at most one relative order passes the second divisibility
test. If both did, 3m+2 would divide 2m² and thus 8. This rules out
a single swap, leaving simultaneous reversal to be checked separately.

There is also a size obstruction. Put k=min(vz,uw) and l=max(vz,uw).
The two positive norms imply 9kl < m². The mixed sum and 2cd ≤ m
give k+l ≥ 2m. Thus l ≥ m, then 9k < m, then 9l > 17m, and finally
17k < m. Both inequalities in `link_separation` are strict.

### An equivalent criterion without the individual norm tests

For fixed m ≥ 2, `packet_iff_scan` and `packet_iff_collision` concern
existence. They do not identify the original split from arbitrary
packet data. Choose the order in which vz=ab−cd. A packet asks for
positive u,v,z,w and integers a,c,r with

    1 ≤ a < c,   c² ≤ r,   2(r+vz) ≤ m,
    a²+uz = c²,   r² = (a²+uz)(a²+vw),

and the first two displayed companion equations with r replacing cd.
There are no radii or modular inverses to supply.

For the converse, add and subtract the equations. They give
vz+uw=3ma²−2r and uz+vw=3mr−2a²−m². Substituting into the square
identities and using (vz)(uw)=(uz)(vw) gives, for p=r+vz,

    r² = c²(3mr−c²−m²),    p² = a²(3mp−a²−m²).

The integral divisibility lemma in Glue gives c dividing r and a
dividing p. The quotients d=r/c and b=p/a give sorted triples with
the same maximum and a<c. Excluding all such packets remains open.

## Fourth-step separation

`Fourth.lean` proves a uniform uniqueness interval without hypotheses
on the factorization of m. For every integer m ≥ 2, at most one sorted
positive Markov triple (a,b,m) satisfies

    3a⁴ ≤ m ≤ 3(9a²−3)².

Both endpoints are included. `unique_band` requires both competitors
to lie in this interval. For instance, `band_example` gives (89,16609837)
at m=4434764269 within the interval. The audit deliberately removes
the interval hypothesis and requires the resulting application to fail.

### Comparing the two recurrence paths

Let a<c, x=a², y=c², p=ab, r=cd. The two product equations are

    p² = (3mp−x−m²)x,    r² = (3mr−y−m²)y.

They force p>r since (p−r)(3mx−p−r)=(y−x)(3mr−y−m²−x)
and the other factors are positive. Write k=p−r, h=3p−m and f=3r−m.
On the recurrence with fixed a the entries are m, b, h, 3ah−b, n,
where n=(9x−2)h−m. Write t=(9y−2)f−m for the other path. Then

    mn=h²+9x²,    mt=f²+9y².

Put A=9x−2, C=9y−2 and S=x+y. Exact elimination gives

    (n−t)(mC²−Ah−Cf) = 9(y−x)((9S−4)h²−SC²).

The second factor on the left is positive. The bracket on the right
is negative up to h=3y−1, since 3h<C. At h=3y it is
36xy−4S>0 and it increases thereafter. Thus n and t cannot coincide.
Since h−f=3k, also 3 divides n−t. Consequently `fourth_gap` gives

* If h ≥ 3y then k(h+f) ≥ m+3(y²−x²).
* If h < 3y then k(h+f)+m ≤ 3(y²−x²).

In the first case h²>3m. Also mn=h²+9x² ≤ 2h² ≤ mh, so
(9x−3)h ≤ m and m>3(9x−3)². The second case forces m<3(y²−x²).
This proves the stronger pairwise exclusion in `collision_fourth`.

### Applying the gap to packets

`packet_bounds` allows arbitrary integer x,y in place of the two squares
and requires only v,z positive among the four factors. For the original
packet k=vz. The additional bound from `scaled_gap` is

    (27x−7)k < m.

Indeed mh ≤ p²+1 and 2p ≤ m give 3h ≤ m here. Also mf ≥ 2y > 2x.
Substituting these bounds into (9x−2)mh=m²+h²+9x² and subtracting
(27x−7)mf from (27x−7)mh gives the result using h−f=3k.

The fourth entries need not be smaller maxima of sorted triples.
The comparison proves an exclusion interval. Collisions outside that
interval still require a contradiction or a separate descent.

## Recovering the fourth entry from the two outer coordinates

For a sorted triple (a,b,m), write x=a², A=9x−2, h=3ab−m and
n=Ah−m. The fourth-order comparison above proves that n determines
the triple when m is fixed. Also n ≡ m (mod 3). To locate n without
using b, evaluate

    F(t) = (m+t)² + (9x²−mt) A².

The relation mn=h²+9x² gives the exact factorization

    F(t) = (n−t)(mA²−2m−t−n).

For t ≤ 4m the second factor is positive since A ≥ 7 and n ≤ Am−m.
Also 0 < n ≤ 5m/2 since 0 < h ≤ m/2 and x ≤ ab ≤ m/2. Thus n+3 ≤ 4m
for m ≥ 2. For any integer q, the following test is equivalent to n=q
on sorted triples (`shell_complete`).

* q ≡ m (mod 3) and q+3 ≤ 4m.
* F(q−3) > 0 and F(q+3) < 0.

Every sorted triple passes exactly one such test. For fixed m and q,
at most one sorted triple passes (`unique_shell`). The tests apply
on both sides of the earlier band. For example, (13,1325,51641)
passes at q=5 and (34,13782649,1405695061) passes at q=13.
The remaining uniqueness question is whether two different levels
can both contain a triple at the same maximum.

## Separating different fourth entries

`Levels.lean` follows both directions of the recurrence. Write n for
the fourth entry and j for the third. Mutations give a positive Markov
triple (a,j,n). Keep n fixed and mutate the larger of the other two
entries until both are at most n. This proves `entry_realized`.
For n < 29 the resulting sorted triple (i,j,n) has i ≤ 3 and j ≤ 14
by 2ij ≤ n when n ≥ 2. Checking the reduced equation leaves 1, 2, 5, 13.

From an endpoint z with adjacent coordinates x,y, the opposite endpoint
w satisfies

    w − z ≡ −3(2xy + 3x²z)  (mod 27).

Thus only x,y,z modulo 9 are needed. The Markov equation modulo 9
leaves at most two possible shifts for each z modulo 9. The theorem
`shifts` applies this table in both directions for every sorted triple.
Starting at the fourth entry gives the following disjoint sets.

| Fourth entry | Possible m modulo 27 |
| --- | --- |
| 1 | 7, 13 |
| 2 | 5, 8 |
| 5 | 2, 17 |
| 13 | 1, 16 |

Consequently triples at a common maximum whose fourth entries are both
below 29 coincide (`unique_below29`). For m ≥ 8, `unique_score29`
uses only the sign of F(29) for each first coordinate. There is no
upper limit on m. The modulus alone cannot extend this classification
through 29 since 29 and 2 agree modulo 27. Unrestricted uniqueness
remains open.
