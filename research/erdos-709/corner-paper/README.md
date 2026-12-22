# Erdős #709 from rational Katz–Tao corners

**Written source-based upper bound, not Lean-replayed, not a priority claim.**
Let α≈1.67513 be the largest real root of t³−4t+2. For every real
θ>1−1/α, the arbitrary-set multiplier in [Erdős #709](https://www.erdosproblems.com/709)
is O_θ(n^θ). In particular, f(n) = O(n^(25/62)). The constant depends
only on θ, not on the actual set of moduli, maximum, or interval start.
This strengthens the exponent on the Svyable vertical-iteration branch,
not the full open problem. No explicit block length is claimed.

## 1. The fixed rational projection donor

Use Definition 3.1 and the rigorous Theorem 4.2 of
[Katz–Tao](https://arxiv.org/pdf/math/0102135). If an exponent β works
for a fixed finite family of proper slopes (r≠−1), the theorem supplies
another fixed finite family for exponent

    F(β) + ε, where F(β)=(3β²+2β−2)/(β²+3β−2),

for arbitrarily small positive ε. The donor hypothesis is precisely
that x−y is injective on the finite point set. Cardinality constants
are independent of that set. The extra parameter in Theorem 4.2 is
chosen before the data; no heuristic uniformity assertion is used.

The families here can be taken rational, with ∞ allowed. Start with
{0,∞}, where exponent 2 is the product of the two image bounds. In the
proof of Theorem 4.2 the successive slope triples start at (0,1,2).
The freely selected slopes can be rational because only finitely
many choices are excluded. In the coordinate t=1/(1+r), with t=0 at
∞, fractional linear transformations fixing −1 are affine. To send
an earlier finite rational family off a finite exceptional list it
suffices to use a rational translation in t. The dual slope operation
described next is rational as well. Each of the finitely many stages
therefore produces rational slopes.

For the dual operation, first use generic finite rational slopes; the
coordinate translation just described can avoid ∞ in any chosen
finite family. Write a corner as g2=(x,y), g1=g2+u(−r1,1),
g3=g2+v(−r2,1). With λ=(r3−r1)/(r4−r1), subtract
λπ_r4(g1) from μ=π_r3(g1)+π_−1(g3) to eliminate u. The result is
ν=A x+B y−(r2+1)v, with A=2−λ and B=r3−1−λr4.
For a given r distinct from r2 set
d=(B−A r+r2+1)/(r2−r) and r'=r2−(r2+1)/d.
When d≠0, this gives ν=(A−d)π_r(g2)+dπ_r'(g3).
The exceptional choices (including d=0 or coincident or improper
slopes) are precisely the generic exclusions in Katz–Tao, §4.
Thus no approximation of a real slope by a nearby rational slope is
used, which could otherwise destroy projection equalities.

Iteration without the slack decreases from 2 to α:
F(β)−β=−(β³−4β+2)/(β²+3β−2), and F is strictly increasing on
[α,2], with F(α)=α. A finite sequence with small positive slack
therefore gives an exponent below any specified γ>α. In particular
five iterations give an unrestricted projection exponent less than
62/37 (the exact comparison follows by the integer recurrence
(p,q)↦(3p²+2pq−2q²,p²+3pq−2q²) from (2,1)). This arithmetic
comparison is separate from the published counting theorem.

## 2. From a fixed projection family to fixed integer times

Let R be the resulting finite family. Choose positive integer D clearing
the denominators of 1/(1+r) for finite r in R, and use 0 for r=∞.
Choose integer B so that every t_r=B+D/(1+r) is nonnegative, and
let L=1+max_r t_r. These choices depend only on R.

For integer lines a_i+t b_i with pairwise distinct b_i, form the integer
points (X_i,Y_i) with Y_i=a_i+B b_i and X_i=Y_i+D b_i.
The difference X_i−Y_i=D b_i is injective. For r≠∞,

    (X_i+rY_i)/(1+r) = a_i+t_r b_i,

and π_∞ is Y_i, the same expression at t=B. Division by 1+r is
injective, so this preserves image cardinality exactly. If the chosen
times have at most U distinct values each, the published projection
bound gives s ≤ C U^γ for s lines, with fixed C≥1. All times are
integers in [0,L), even if original slopes are negative. No
data-dependent common denominator is used.

## 3. Hall with the correct uniform quantifiers

Given n distinct moduli at least 2 with maximum M, split any interval
of KLM consecutive integers into K blocks of length LM. For a modulus
d≤M in a block with left endpoint excluded, take its first L multiples.
They are a_d+t d for t=0,…,L−1 and all belong to the block: the first
is at most d after its left endpoint, and the last at most Ld≤LM after.
This works at all integer starting points, including negative ones.

For any nonempty subfamily of s moduli, let U be the union size of
its selected multiples in one block. The same fixed integer times
apply in this block and all slopes d are distinct. The projection
bound gives U≥C^(−1/γ)s^(1/γ). Disjointness of blocks makes the union
size at least K C^(−1/γ)s^(1/γ). Set
K=ceil(C^(1/γ)n^(1−1/γ)); then the last quantity is at least s for
every s≤n. Hall supplies distinct multiples. The empty subfamily
requires no argument. This gives the claimed multiplier bound for
θ>1−1/α by choosing α<γ with 1−1/γ<θ. Taking γ<62/37 gives
the concrete exponent 25/62.

## Scope and next verification

- [Chen–Korsky v2](https://arxiv.org/abs/2607.26450) gives the
  normalized n^(1/3+o(1)) upper bound for the initial-segment problem,
  not arbitrary n-element sets with arbitrary maximum.
- [Conditional cube-root bound](https://aixiv.online/abs/2612.00861)
  on arbitrary sets separately assumes slope concentration.
- [Lasu Shin's matching/Kakeya discussion as located in Davis's source
  audit](https://github.com/1337isnot1337/solved-conjectures/issues/1367)
  is recorded as nearby work, not a priority audit.
- This is an unconditional paper consequence of a published donor.
  The donor's rigorous finite-family theorem is not ported to Lean in
  this branch. The integer time adapter and Hall interface are the
  short formalization boundary; the new Lean work is §4, not the
  decimal comparison. There is no exact-head kernel or Palomar claim.
