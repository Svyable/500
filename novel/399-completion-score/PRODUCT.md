# An unconditional product bound for trifference

For each positive integer m there is a trifferent ternary code of length 4m satisfying

$$
2592\cdot 5^m |C| \ge 2629\cdot 9^m.
$$

[Overlap.lean](Overlap.lean) states this as `Trifference.product_lower`. Its coordinates are pairs in Fin m × Fin 4. The only hypothesis is m > 0. The proof uses the finite encoding and thinning lemmas from this directory. There is no numerical table or asymptotic hypothesis in the statement.

## Why deleting shared vertices helps

Work with a 3-uniform hypergraph on v vertices with e distinct edges. The lemma `sparse_delete` produces one independent set of size r satisfying both

$$
r\ge v-e,\qquad 6r\ge 5v-3e.
$$

Whenever 3e exceeds v, some vertex lies in at least two edges. Remove it and its incident edges. This decreases 5v by five and 3e by at least six. When 3e is at most v the first inequality already implies the second. For the first inequality it suffices always to remove a vertex incident to at least one edge. The second inequality is tight for disjoint triples covering the vertex set.

Make the vertices nine-symbol words. The edges are unordered triples of distinct words with no coordinate separating all three. Each support has six orderings. Thus if B counts ordered bad triples, the four-coordinate encoding yields a trifferent set of size r with

$$
12r\ge 10v-B.
$$

## Counting and thinning

For the full product v = 9^m. In one coordinate there are nine constant columns and 3 · 9 · 8 columns with exactly two symbols. Encoding each ordered bad triple by its column sequence therefore bounds B by 225^m. Allowing repetitions only increases the count.

If all codes had size at most K, thinning with rational keep probability p and applying the previous inequality to each subset gives

$$
12K \ge 10p\,9^m - p^3\,225^m.
$$

The Lean proof clears denominators and sums over the powerset with integer weights. Choose p = 11/(6 · 5^m), which is admissible for m ≥ 1. The numerator after clearing the constant denominator is 10 · 11 · 36 − 11³ = 2629. Taking a maximum code gives the result.

## Scope

The exponential base per ternary coordinate is the classical Körner–Marton base (9/5)^(1/4). The choice 11/6 approximates the optimizer √(10/3) for this particular estimate. The coefficient 2629/2592 is explicit. No claim is made that it is the best known coefficient or that the underlying hypergraph estimate is new. See [Bhandari and Khetan](https://arxiv.org/abs/2611.33212) for a stronger asymptotic rate.

This theorem is independent of the larger computer-assisted candidate in [PROOF.md](PROOF.md). It does not settle the value of T(10). The open formalization step for the larger base is to bound the two loss counts in the random wiring model.
