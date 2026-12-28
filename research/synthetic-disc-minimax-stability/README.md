# Exact robustness of a finite minimax marker integral

Source: OpenAI, Synthetic Arithmetic Cohomology II, Part VII, Proposition “Disc geometry from pairwise lengths”, [exact pinned source](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L40744-L40847). The formula is a minimum over a probability simplex of the maximum positive-part threshold deficit, integrated across the marker width. We independently formalize an elementary perturbation estimate for this numeric formula, using the native compact Convexity.StdSimplex, finite sup', and native interval integral. No manuscript code copied.

For any separately finite nonempty constraint set and choice set, if each threshold changes by at most δ and every matrix entry by at most ε, the attained minimax value changes by at most δ+xε at x≥0. Its normalized average over a width L>0 changes by at most δ+Lε/2. The model does not need the matrix to be an ultrametric; when the manuscript's representation has been established it specializes to disc data. The analytic Gauss-length, determinant, and comparison claims themselves are not formalized here.

Both coefficients are attained jointly by a single-disc affine example: take C=0 and C'=ε, with thresholds Lε+δ and Lε. The two residuals remain nonnegative throughout the window. For the distinct-reduction diagonal example (unit depths, threshold and width), the normalized values for one, two and three discs are 1/2, 3/4 and 5/6. Thus pairwise data determine the matrix, but the triple value is neither its maximum pair value nor the additive sum of two pair increments over the singleton.

No claim of mathematical priority or closure of synthetic arithmetic cohomology.

Independent exact-rational verification: 3,000 two-column finite minimax perturbation comparisons via all affine intersections; 181 attained equality. A further 360 single-disc sharp normalized instances passed.
