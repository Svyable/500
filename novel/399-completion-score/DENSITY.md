# Degree-sensitive deletion for trifference

For each positive m, the theorem `Trifference.density_product` in [Exact.lean](Exact.lean) proves

$$
T(4m)\ge \frac{100144897}{80000000}(9/5)^m.
$$

The coefficient 1.2518112125 improves the previous [product estimate](PRODUCT.md) by 23.42% before rounding to integers. Both results have the same exponential base. The statement is unconditional and concerns the existence of a code. It does not decide T(10) or use the completion-score certificates.

## The degree estimate

In a 3-uniform hypergraph, let d(x) count the distinct edges containing x. Use integer scale K = 1,000,000,000. Starting from w(0) = 0, set

$$
b(n)=\max\left(79925,1+\left\lfloor\frac{\max(0,K-1-w(n))}{2n+3}\right\rfloor\right),
\qquad w(n+1)=w(n)+b(n).
$$

The increments decrease weakly. Remove a vertex of maximum positive degree n+1. Its own cost disappears, and other vertices lose exactly 2(n+1) incidences in total. Each lost incidence releases at least b(n) units, even if several occur at one vertex. The total cost therefore drops by at least w(n+1)+2(n+1)b(n) ≥ K. The remaining vertices form an independent set once no edges remain. [Density.lean](Density.lean) formalizes this induction as `density_delete`.

The kernel computes w(313) = 949967514 and b(313) = 79925. Before this point the increments are at least 79925 and afterwards they equal 79925. Thus w(d) ≤ 924950989 + 79925d for **every** degree. Summing and using the degree sum gives an independent set of size r with

$$
75049011 v \le K r + 239775 e,
$$

where v counts vertices and e counts edges. This is a rounded, truncated version of the degree method associated with Caro and Tuza, *Improved lower bounds on k-independence*, J. Graph Theory (1991). No priority claim is made for that method or the resulting coefficient.

## Exact count and thinning

Take all 9^m words as vertices and unordered bad triples as edges. Each edge contributes six ordered triples. A column with at most two distinct symbols has 225 possibilities. All three diagonals in the ordered count have size 81^m and each intersection has size 9^m. The theorem `exact_product` gives the exact ordered count

$$
B=225^m-3\cdot81^m+2\cdot9^m.
$$

Keep each word independently with probability p. The expected vertex and ordered triple counts are p·9^m and p³B. Encoding the surviving independent set into ternary words gives

$$
2K\,T(4m)\ge150098022\,p\,9^m -79925\,p^3 B.
$$

For m ≥ 2 choose p = 25/5^m. This is why the degree calculation focuses on 313, near the upper estimate p²·25^m/2 for the mean degree conditional on survival. With this choice `density_corrected` proves

$$
2K\,125^m T(4m)\ge
2503622425\cdot225^m+1248828125(3\cdot81^m-2\cdot9^m).
$$

Dropping the nonnegative correction and cancelling common factors gives the headline result. At m = 1 the exact ordered count is zero and the full nine-word inner code works. All operations in the Lean proof use natural numbers with denominators cleared.
