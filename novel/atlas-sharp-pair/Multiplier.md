# When multipliers form a Sidon set

Let D be a planar difference set of order n in an abelian group G. Thus D has
n+1 points and every nonzero element has exactly one ordered representation
as a difference of points of D.

**Theorem.** If n ≥ 5, the injective additive maps sending D into itself
form a Sidon set in the additive group of endomorphisms. In fact, if A ≠ B,
the relation A(x)−B(x) = C(x)−E(x) just on D forces A = C and B = E.
The cutoff is sharp.

[Multiplier.lean](Multiplier.lean) proves this as `Planar.multiplierSidon`.
It assumes only the four displayed subtraction laws of an abelian group,
existence and uniqueness of differences, at least six points (no cover by
five singletons), and the stated action properties. It needs no counting
or finiteness assumption. The Lean argument uses neither a scalar
representation nor a choice of group decomposition.

## Proof

Put f = A−B, g = A−C. At every point of D either f or g vanishes, by
uniqueness of a nonzero difference. Each of f and g separates points of D
at nonzero values, again by uniqueness and injectivity. It suffices to
show that if neither vanishes identically on D, then D has at most five
points. Equality on D extends to G by taking differences.

Write X and Y for the points with nonzero f and nonzero g respectively.
Choose x in X and y in Y.

1. The joint map (f,g) is injective. Every element in the fiber of x−y
   has a representation as a mixed difference. There are at most two
   such differences, one per orientation, since each nonzero coordinate
   specifies its point. A nonzero common kernel element z would put
   x−y and its translates by ±z in the fiber. These are distinct since
   z = −z would reverse a unique nonzero difference.
2. Represent x+y as a difference. Reading the two coordinates shows that
   either −x belongs to D or −y belongs to D. This holds for every pair,
   so one side, say X, is closed under negation. It has at most two points
   since z−x = (−x)−(−z) for z in X distinct from x.
3. For any distinct a,b on one side and y on the other, represent
   (a−b)−y. The first coordinate is nonzero by separation. The mixed
   difference therefore gives either a−b or b−a in D, by joint injectivity.
   In particular 0 cannot be in D, since the pair x,−x would then repeat
   a nonzero difference using 0.
4. Direct an edge from a to b when b−a belongs to D. Every pair on a
   side is joined. No a has two outgoing neighbors, since b−(b−a) = a
   is a unique nonzero difference. Four points would need six edges but
   can supply at most four. Hence the other side has at most three points.

The order-four example in [TwoCosets.lean](TwoCosets.lean) has D =
{3,6,12,7,14} in Z/21. Here 8−1 = 2−16 modulo 21. The two sides really
have sizes two and three. The test in [audit481.py](audit481.py) checks
all cyclic examples containing zero for orders 2 through 5 after centering.

## Numerical application

Every numerical multiplier sends D to a translate. Subtract the mean
of D, defined since n+1 is coprime to v = n²+n+1. Summing shows the
centered set is preserved by every such multiplier. The First Multiplier
Theorem makes every positive divisor of n a multiplier. Equality of scalar
actions is congruence modulo the exponent of G.

Consequently, if n is even and q = 2^i + 2^j − 1 divides n, the identity
q + 1 = 2^i + 2^j forces the exponent to divide **one** of 2^i−1 and
2^j−1. This is the two-branch test in `Planar.obstruction`.
Cauchy's theorem then puts every prime divisor of v in that branch.
Neither 9 nor 11 can divide v, by reduction modulo 9 and 11.

| Divisor of n | Identity | Annihilator alternatives | Remaining forms of v |
|---|---|---|---|
| 2062 | 1031+1 = 8+1024 | 7 or 1023 = 3·11·31 | 7^k, 31^k, 3·31^k |
| 382 | 191+1 = 128+64 | 127 or 63 = 9·7 | 127^k, 7^k, 3·7^k |

In both rows v is 1 modulo q. In the first, raising 7 or 31 to power
103 gives −1 modulo 1031. In the second, 127^95 and 7^5 give −1 modulo
191. A pure power would have even exponent, but n² < v < (n+1)².
For the mixed forms, raising to power 206 modulo 1031 gives 264,
and raising to power 10 modulo 191 gives 30. Neither is 1.

Thus **no abelian planar difference set has order divisible by 2062 or
382**. [Exclusions.lean](Exclusions.lean) verifies the action, support,
and modular deductions through `Planar.no2062` and `Planar.no382`.
The `Scalars` structure records the scalar laws and two classical inputs.
Cauchy's theorem supplies `cauchy` by taking a prime divisor of each
nontrivial divisor of v. Centering and the First Multiplier Theorem
supply `first`. Those inputs and the instantiation from the standard
finite-group definition are external to this Lean development.

## Prior work and scope

Daniel M. Gordon, [Some restrictions on orders of abelian planar difference
sets](https://www.researchgate.net/publication/2761031), Theorem 1.1,
attributes the lcm condition to Lander and the cyclic case to Hall.
Gordon already treats 382 in the discussion following Table 2. The argument
above replaces the mixed-prime case there by two modular tests. The
disjunction is stronger as a test on candidate exponents than divisibility
by the lcm (for instance 7·127 divides lcm(63,127) but divides neither).
This comparison alone does not establish priority. No novelty claim is
made for 2062 or the endomorphism formulation.

The test requires an additive relation among multipliers. The argument
does not produce one for every non-prime-power n.
