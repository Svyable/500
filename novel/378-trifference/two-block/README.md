# Exact cap on a two-block trifference construction

Select a support of pairs from codebooks of sizes `m,n ≥ 2`. If a triple of
chosen pairs has at most two distinct entries in both blocks, no coordinate of the
concatenation distinguishes it. Conversely, for trifferent component codebooks,
three distinct entries in either block do supply a distinguishing coordinate.

The bad supports are the ones containing an L of three occupied cells, or
equivalently a three-edge path in the bipartite support graph. An L-free
support has at most `m+n−2` edges. An edge with a heavy left endpoint must
have a thin right endpoint: otherwise its two neighboring edges give the
missing L. Charge each edge to the left endpoint if that endpoint is thin,
and to the right endpoint otherwise. Distinct edges cannot make the same
charge. If there is a heavy vertex on each side, both go uncharged. If
one side is entirely thin, just count that side instead.

The two disjoint stars about one center on each side, omitting the edge
between the centers, achieve `m+n−2`. This is a sharp obstruction to
amplifying the size by plain concatenation, not a bound on unrestricted
ternary trifference, and not a novelty or priority claim. An extra ternary
repair coordinate is a separate problem, not certified here.

## Lean gates

`Trifference.TwoBlock.card_le_of_distinguishes` gives the upper bound;
`exists_sharp_support` attains it. The file also includes the
coordinate-separation adapter and a rejected 2×2 L. CI pins Lean v4.36.0
and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, uses fatal warnings,
and audits six named declarations transitively.
