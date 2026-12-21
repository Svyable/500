# Exact least-period spectrum for every selection

Written extension of `UnboundedSix.rail_spectrum` at `ef126c9`. The
new period-forcing step below is not yet formalized in Lean.

Use the definitions of `Six.lean`: put Q = Q_k, P = 6Q, and
s_j = 6Q/q_j. For every **nonempty** selection S, the positive least
periods of its common complements are exactly the p with

- 6 dividing p;
- p dividing P;
- p dividing s_j whenever both tiles at j are selected.

For a selection containing a complete pair, p | P is redundant. The empty
selection has every positive least period, witnessed by pℤ. In particular,
no rail tile needs to be added for any nonempty selection.

## A single 2-shift tile forces P (elementary proof)

Fix j and write s=s_j and D=Q−s. The tile is the direct sum of
B={s,Q} and E={0,2Q,4Q}. If it tiles uniquely with C, then
F=B⊕C tiles uniquely with E. The identity
f(t)+f(t−2Q)+f(t−4Q)=1 for f=1_F, subtracted from its translate by
2Q, gives P-periodicity of F.

Write c=1_C, so f(x+Q)=c(x)+c(x+D). Let V(x) mean that
n↦c(x+nP) is not constant. If V(x) holds then f(x+Q)=1, and
c(x+D+nP)=1−c(x+nP) for every n. In fact V(x) iff V(x+D), since the
sum of the two sequences is constant. Also V(x) iff V(x+P).
Thus V is invariant under gcd(P,D), which divides Q because it divides
both 6Q and D=(Q/q_j)(q_j−6), and q_j is coprime to 6:
gcd(6q_j,q_j−6)=gcd(36,q_j−6)=1.

If V(x), then V(x+2Q) and V(x+4Q). This makes f equal to 1 at each
of x+Q, x+3Q and x+5Q, although their window sum must be 1.
So V is empty, and C is P-periodic.

## A single 3-shift tile forces P

The mask polynomial of the tile is
(1+z^(3Q))(z^s+z^Q+z^(2Q)). Every zero z on the unit circle
has z^P=1. In the first factor this is immediate. In the second,
three unit vectors sum to zero, so they form an equilateral triple:
the quotient z^(2Q)/z^Q=z^Q is a primitive cube root and
z^(3Q)=1.

For completeness, any complement of a finite integer tile is periodic:
normalize the tile to minimum 0 and maximum M. The covering equation
recovers the new bit from the preceding M bits (using the tile point 0)
and recovers the oldest bit from the following M (using M). An entire
bi-infinite orbit in this finite state space is therefore periodic.
For a period L of C, apply the discrete Fourier transform on ℤ/Lℤ
to the unique-covering equation. Every nontrivial frequency with
nonzero Fourier coefficient of 1_C must vanish on the tile mask
(up to inverting z, immaterial for the root property). It is therefore
fixed by translation by P; so is the constant mode. Thus C is
P-periodic.

## Assemble the spectrum

Either type of selected tile forces C to be P-periodic. If p>0 is its
least period, then p | P; summing the covering equation mod p gives
6·|C mod p|=p. Every complete pair forces period s_j by the
existing collision and reverse-inclusion argument in `Six.lean`.

Conversely, the witnesses of `UnboundedSix.rail_spectrum` already give
every p satisfying these constraints while tiling with every selected
tile (and also with the rail). Forget the rail in that conclusion.
