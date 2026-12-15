# Atlas 339 — all-range sharp common-top repair

Stacked directly on PR #93, certified at 35c38fbcc8faee764565606a359a44f5e51b378a (both push and PR kernel CI passed). New Lean source is a candidate until its own exact-head run succeeds.

## Exact theorem

In the normalized split model there are two star centers, an exceptional block H of r+1 vertices, and a tail block U of m=n-r-3 vertices. Put k=r-1≥1. Fix any nonempty W⊆H of q tags and require the outside edges H\{z} for every z∈W. For n≥3r (m≥2k−1), the minimum number of omitted original two-star edges is exactly

    min(2*C(m,k), C(m,k)+q*C(m,k−1)).

The endpoint AllRangeTopRepair.sharp_all_range provides a lower bound on distinct actual omitted edges for every NoThree family containing the required outside edges, and an attaining family with the exact omission set. No shift assumption, no restriction on n above 3r. The endpoint is in the split model, not a proof of the full matching conjecture or of transport to arbitrary unsplit ground sets.

## Mechanism

Let common vertices be k-subsets of U and tagged vertices (z,T) for z∈W and |T|=k−1. Conflicts between opposite centers occur when tails are disjoint and at least one vertex is common. The earlier theorem resolves the case m−k+1≤qk by finite Hall. Its lower and upper constructions are imported unchanged.

For the other regime, m≥2k. Let x,y be the kept common and tagged counts on center false, c,t omitted common and tagged counts on center true. Every conflict neighbor of a kept vertex is omitted. Double counting in the common/common regular graph gives x≤c. Put D=q*C(m−k,k−1), d=C(m−k+1,k). Counting the two cross blocks gives xD≤td and yd≤cD. Now D≤d and d>0. The inequality x*d+c*D≤c*d+x*D gives x+y≤c+t. Thus the number omitted on the two centers is at least the size of one vulnerable side. This is an actual distinct-edge counting argument, not an LP relaxation.

Delete all vulnerable edges on center false; keep all other stars and the prescribed outside edges. Two outside edges intersect, three stars cannot be disjoint, and two disjoint stars avoiding a prescribed outside edge must have different singleton centers and exceptional parts contained in that missing tag. Hence the false-center edge would have been deleted. This proves sharpness, not merely a lower bound.

At r=8,q=2,n=32 the new optimum is 224808, strictly less than 232560 from the previous construction.

## Next open wall

For an arbitrary pairwise-intersecting family of outside edges, define each center's vulnerable tail vertices as all (r−1)-sets avoiding at least one outside edge. Join opposite centers when two tails are disjoint and jointly avoid an outside edge. Then the exact repair problem is a bipartite vertex cover: pairwise intersection excludes two outside edges in a matching; the two-star excludes three stars; the conflict edges describe the remaining case exactly. This is a written reduction, not a Lean endpoint here. The common-top theorem exploits two explicit biregular layers; for general outside families the union of disjointness domains has more layers and no simple degree balance. The global matching problem also needs control over disjoint outside edges and a stability/structure theorem limiting their number and shape.

Related stability literature: Frankl–Kupavskii, JCTB 138 (2019), 286–313, arXiv:1607.06126. No priority claim for this exact top-restricted formula. AI-assisted. No copied third-party source or registry action.

Run bash check.sh at the pinned Lean/Mathlib revisions. The checker audits the donor's eight and twelve new named declarations, warnings fatal, then finite replays in normal and optimized Python. The new results require successful exact-head CI.
