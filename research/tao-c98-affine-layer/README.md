# A square-root obstruction for affine modular layers

For any modulus positive n and integers a,b, a subset of the n×n integer grid
lying on a single congruence y ≡ ax+b (mod n), with no three collinear, has
at most 4⌈√n⌉ points. In particular a fixed collection of such congruence
layers cannot produce positive asymptotic no-three-in-line density. This is a
restricted construction obstruction, **not** an improvement to
[Tao's C98a](https://teorth.github.io/optimizationproblems/constants/98a.html).

Proof: Put k=⌈√n⌉. Among the k+1 residues ai mod n, two land in the same
one of the k intervals of length k. Subtract their inputs and residues to
obtain (u,v) with u≠0, |u|,|v|≤k and v≡au (mod n). Every point on the
layer has uy−vx≡ub (mod n). Over the square the range of uy−vx has width
at most (n−1)(|u|+|v|), hence there are at most |u|+|v| parallel occupied
lines. Count at most two points per line. A union of L layers has at most
4L⌈√n⌉ points by the union bound, whether or not the layers overlap. For
negative slopes one can first reduce a modulo n; the Lean declaration
uses a natural slope representative and an arbitrary signed intercept.

## Exact unrolling and sharp order

For any positive integers s,t the entire layer y ≡ tx (mod st) in
[0,st)² is the affine image of [0,s) × [0,t) under
(i,j) ↦ (i+s j, t i). Its determinant is −st. The inverse is ordinary
division with remainder on the first grid coordinate. Thus the two
geometries have exactly the same attainable cardinalities, including
both directions and every degenerate rectangle of positive side length.
Lean declaration: `AffineLayer.rectangle_spectrum_eq_layer`.

For prime p, lift the p points (i,i² mod p) of the classical modular
parabola, whose nonzero Vandermonde determinant mod p excludes any
integer collinear triple. The exact unrolling puts p such points in
one affine layer in the p²-square. For every m≥2, Bertrand's postulate
gives a prime p with ⌊m/2⌋ < p ≤ m; embed the p-square in the m-square
before unrolling. This gives at least m/2 points in a **single** affine
layer of the m²-square. Therefore the earlier square-root order cannot
be improved uniformly. Lean declarations: `prime_square_layer_lower`
and `square_layer_lower`. The modular parabola and Bertrand's
postulate are classical inputs; priority is not claimed for the transport.

Independent arithmetic controls for the transport reproduced 6,084
points and 5,959,954 triple determinant identities with s,t≤12.

The obstruction arose in a construction audit; literature priority is
unconfirmed. See also [Cooper–Solymosi, Collinear Points in Permutations](https://personal.math.ubc.ca/~solymosi/sajatcikkek/permutations.pdf)
for the distinct problem of collinearity modulo n. Exact-head Lean CI
is the acceptance gate for the named upper-bound declaration.

## Sharper constant

Instead of the one-dimensional pigeonhole, map the diamond
D_t = {(x,y) ∈ ℤ² : |x|+|y| ≤ t} to y−ax modulo n. It has
1+2t(t+1) points. If 1+2t(t+1)>n, two have the same residue,
giving a nonzero direction of L¹ norm at most 2t. The stripe argument
then gives at most 4t points. For least such t, 2t<n when n≥3; hence a vertical collision cannot
have zero horizontal coordinate (a nonzero vertical difference would
be a multiple of n). Handle n≤2 by the original bound. Thus the
leading upper constant drops from 4 to 2√2. The declaration
`AffineLayer.affine_layer_diamond` takes explicit integer inequalities
`2*t < n` and `n < (t+1)^2+t^2` and concludes a bound of `4*t`.

Arithmetic checks: 116,795 residue layers for moduli through 70 passed the
square-based stripe cap. The lower construction passed 30,496 exact
triple checks for 12 odd primes through 41.
