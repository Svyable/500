# Linear resilience on the second move

For an odd prime p over any field of characteristic p in dimension p+1, leave the first basis in its given order. After observing the second basis the opponent can prohibit any p−2 permutations. The player still has a winning move with no knowledge of the remaining bases. In particular there are at least p−1 distinct winning replies. The winning strategies for different replies may differ.

The endpoint uses the same recursive Wins predicate as the original online proof. The row indices are arbitrary and distinct. Later choices of indices and bases can depend on all earlier moves. No computational efficiency or discovery priority is claimed.

## Stronger coverage property for p ≥ 5

Call an incidence missing if every permutation assigning the specified label to that slot has zero signed completion sum. A nonzero sum suffices for adaptive completion. In normalized coordinates, either some slot admits at least p labels or some label is possible at at least p−1 slots. The Lean endpoint winning_projections expresses this directly for winning continuations.

1. A marked projector retains one row after multiplication by the basis matrix. Freezing therefore preserves the required incidence. Missing incidences kill the corresponding marked sums.
2. Write D(x,i) = B(x,i) B⁻¹(i,x). Missing incidences have D(x,i)=1. Before assuming this everywhere, expand the two-mark identity with its actual row and column sums. If x misses i,j, adding the two orders gives A + M(D(y,i)+D(y,j))=0 for any y distinct from x. A is the transposition count, and M is the nonzero single-image count.
3. Suppose every slot misses two labels and every label misses three slots. Comparing pairs of missed slots gives equality of D for each other label across those slots. The second missing label at a slot then forces all entries there to be one.
4. Consequently A=−2M. One missing slot per label now forces all normalized ratios to be signs by comparison to that slot. At a slot missing l and m, use the three marked orders (l,m,n), (l,n,m), (m,n,l). Each vanishes because its first label is missing. The three existing packet evaluations force an outside count to vanish, contradicting twice that count being −4M.
5. Fewer than p−1 permutations cannot cover the asserted incidences. In characteristic three the earlier single-veto theorem suffices. Transport back from normalized coordinates and apply the freezing strategy.

## Opposite direction

If the first two input bases coincide, any fixed point of the second permutation repeats a vector in a column. Thus the number of safe replies in that example is at most the derangement number. This does not establish sharpness of the lower bound. A uniform extension to arbitrary later partial boards is impossible. For n identical standard bases, fill n−1 rows by consecutive distinct cyclic shifts. With the last basis again standard, every column has just one possible remaining vector, forcing a unique final permutation.

## A sharp finite test in dimension four

Run python3 four.py with only the standard library. Over F₃, normalize the first basis to the identity by right multiplication. Scaling the second basis vectors by nonzero scalars multiplies every signed sum by their product. Reordering them permutes the replies and may change signs. Consequently it suffices to check unordered independent 4-subsets of the 40 projective points. There are 40·39·36·27/24 = 63,180 cases.

For each pair of permutations u,v in the remaining two standard rows, a column contributes zero unless i,u(i),v(i) are distinct. If distinct, the missing coordinate t(i) determines the coefficient of the selected second vector by determinant expansion, with sign given by (i,t(i),u(i),v(i)). Group these terms by t, multiplying by the two row signs. The second placement sign is irrelevant to nonvanishing. The script evaluates the resulting signed sums modulo three.

The minimum number of nonzero replies is nine. Because coincident first and second bases allow at most the nine derangements, the worst-case count of winning replies over F₃ is exactly nine assuming this finite computation. This is a computational corollary using the freezing theorem. The enumeration is outside the Lean proof. No claim about the value nine over extension fields or about general derangement lower bounds.

## Verification

LinearVeto.lean imports SecondVeto. Its public results are PrimeRota.Two.no_lookahead_linear_veto, PrimeRota.Two.safe_second_card and PrimeRota.Two.winning_projections. Run bash novel/476-prime-successor/check.sh from the repository root to rebuild the closure, inspect the axiom reports and run the independent replay. The script also audits the intermediate sparse_impossible theorem. The earlier marked-sum framework and its literature credits are in ONLINE.md and README.md.
