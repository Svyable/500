# Exact acyclic chain profiles (continuation of the splicing budget)

The native fixed-retained-set theorem only requires the sum of positive return lengths to fit in the ambient universe. For an acyclic partial bijection, all removed elements must be allocated to chains, so the criterion is equality. Conversely any nonnegative length vector on the prescribed complement whose total equals the removed cardinality can be realized. Use the native return-profile realization, certify complete saturation, then delete exactly those permutation edges that arrive at retained vertices. A least backwards hitting-time rank gives acyclicity.

The sharp long-chain count at any positive threshold is attained whenever the complement is nonempty: charge the needed length to a subset of maximum allowable size and assign leftover budget to an already long chain (or one short chain if none are long). A zero tail also has a separate necessary capacity condition, since removed cycles cannot absorb unused budget. The empty-universe and full-removal boundary is not conflated with arbitrary cycle walking.

This is a new consumer, not a replacement of the parent PaperLib excerpt or consolidated Mathlib API. The parent pinned Apache-2.0 sources and exact dependencies are unchanged.
