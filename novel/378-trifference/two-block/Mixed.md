# Exact mixed perfect hashing on adjacent layer sizes
See [Frontier.md](Frontier.md) for the two-parameter extension and exact long-side recurrence.


For three finite alphabets of sizes m,n,q write F(m,n,q) for the largest
number of distinct triples such that every three different triples have
three distinct symbols in some coordinate. Repeated projected cells are allowed.

Put u=q−k, v=k+1, m=L choose(q,k), n=L choose(q,k+1) with 0≤k≤q.
Here L multiplies each binomial coefficient. If both squares u²,v² are
at least q+1, or (q,k)=(4,1), and mu≥m+n+2q, then

**F(m,n,q) = mu = nv.**

[Mixed.lean](Mixed.lean) proves this as `layers_maximum`. Both copy indices
range independently in the optimization. Only the attaining construction
pairs equal indices. Examples follow directly by substitution.

| m | n | q | F | copies |
|---:|---:|---:|---:|---:|
| 16 | 24 | 4 | 48 | 4 |
| 10 | 10 | 5 | 30 | 1 |
| 15 | 20 | 6 | 60 | 1 |
| 35 | 35 | 7 | 140 | 1 |
| 28 | 56 | 8 | 168 | 1 |

## Why private symbols pay for themselves

Suppose S beats the proposed value. Delete in one pass all words with
a private symbol. Write t for the remaining size and a,b,p for the counts
of private symbols in the three coordinates. Then |S|≤t+a+b+p and t≥q+1.

At a surviving word, the union of its surviving row and column has
distinct colors by the [decoder](Density.lean). The intersection is
a singleton since a parallel pair would force a private color.
The p private colors are absent from the entire union. Thus the sum
of the two degrees is at most q+1−p. Sum over survivors to bound the
sum of squared row and column degrees by (q+1−p)t.

Set K=q+1=u+v. Sum 2ud≤d²+u² over rows and 2vd≤d²+v²
over columns. Private rows and columns have degree zero, so each
saves at least K. This gives

    2Kt + K(a+b) ≤ (K−p)t + mu² + nv².

Since pt≥Kp, we get K|S|≤mu²+nv². The binomial identity mu=nv
finishes. For q=2r≥4 the integer inequality
(2r+1)d≤d²+r(r+1) on both sides gives K|S|≤(m+n)r(r+1).
This handles q=4 as well. These bounds for large codes are
`mixed_bound` and `even_bound`.

## Construction and scope

Use the inclusions X ⊂ X∪{i} between consecutive layers of a q-set,
colored by i. Two edges of the same color have distinct endpoints.
A third edge crossing their endpoints would need to add that same i,
duplicating an edge. This also works for disjoint copies.

The subset graph construction has prior art, see
[Mahdian, Theorem 2.17 and reference 39](https://www.cs.toronto.edu/dcs/theses/MSc/1999-00/Mahdian.msc.pdf).
The upper bound optimizes over all codes, including those with collisions.
No priority claim or resolution of unrestricted trifference is intended.
