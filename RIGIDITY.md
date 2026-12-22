# A unique grid for square remainders

This research branch extends the integer game in the [parent package](https://github.com/Svyable/500/tree/fe6709ae625d354c5acdf097884b1a386abbb2d8). Use Lean 4.36.0 for this branch. The older Comparator targets concern the parent results only.

Put C = k(k−1)/2. For 0 < s < k and B ≥ (2k(k+1)+3)(C+k), take k² nonnegative integer piles totaling k²B+s². The parent theorem gives optimal weakly monotone payout kB+C+s. **Every** arrangement achieving this cap has the following values in increasing and decreasing rank coordinates, starting from zero.

$$x_{ij}=B+i-j+\mathbf{1}_{i\ge k-s,\ j<s}.$$

The order of the piles need not be unique. The equivalence in Piles.square_rigidity transports the actual piles and strictly advances the corresponding coordinate for each weakly monotone pair.

## Proof

The parent packing bound excludes monotone chains longer than k. The two ranks fill a square. Entries strictly increase along the first coordinate and strictly decrease along the second. Thus y = x − B − i + j is weakly monotone in these directions. Its row maxima a and column maxima b occur along two monotone edges. Each edge sums to at most s after normalization.

Row i contributes at most min(k aᵢ, s) ≤ s aᵢ. For integer aᵢ ≤ 0 use the first term, and for aᵢ ≥ 1 use the second. Equality requires aᵢ in {0,1}. Since the total is s², all rows attain equality and the edge sums to s. The same holds for columns. Monotonicity puts the ones in the last s rows and first s columns. Every cell satisfies yᵢⱼ ≤ aᵢ bⱼ and the two sides sum to s², forcing equality everywhere.

Run lake exe cache get followed by lake env bash check-rigidity.sh. Negative.lean deliberately tests a false inclusive boundary. This finite integer variant makes no claim of resolving the real-valued Formal Conjectures problem or of historical priority.

## All optimal orders

Piles.tableau_bijection identifies the entire set of optimal sequences with standard Young tableaux of square shape. Choose a bijective numbering increasing down each column and along each row, then read the grid in that order. Any increasing subsequence uses each first coordinate at most once, and similarly for decreasing subsequences and the second coordinate. The two edge budgets suffice. Conversely the rank numbering increases in product order. If two numberings give the same word, moving from one to the other along each column gives a strictly increasing self-map of the first coordinate, hence the identity. The rows recover the second coordinate. Ties therefore cause no overcount.

Applying the classical [hook-length formula](https://mathworld.wolfram.com/HookLengthFormula.html) gives the following written corollary, independent of B and s within the stated range.

$$\#\text{optimal sequences}=\frac{(k^2)!}{\prod_{i,j=0}^{k-1}(2k-1-i-j)}.$$

For k = 2, 3, 4, 5 the counts are 2, 42, 24024 and 701149020. The Lean endpoint proves injectivity and exact range. The hook-length evaluation is external.
