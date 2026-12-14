# Actual-code projection bridge — Atlas 399

Stacked on PR #62, whose integer arithmetic is independently certified on Lean 4.33.1. This branch ports the same internal modules to the existing pinned 4.36.0 trifference package and connects them to the actual ordered-pair count for any ternary code.

Candidate endpoint: Trifference.four_sqrt_two_25: for every n≥25 and trifferent C⊆{0,1,2}^n, sqrt(n)|C|(2/3)^n <4 sqrt(2). No projection-count premises remain. The proof groups literal natural collision counts by subset cardinality, counts the diagonal exactly, applies the existing projection lower bound and signed moment, and discards only nonnegative tail terms. The fourteen exact quadratic guards cover 25≤n≤38; the existing size-weighted theorem handles n≥39.

All new declarations require the pinned exact-head build and axiom/kernel replay. The parent arithmetic theorem does not certify this adapter. This is a finite-cutoff improvement, not an improved exponential base or resolution of the asymptotic rate problem. The original Palomar snapshot and Comparator are unchanged.

Exact arithmetic scan of n=8,...,38 confirmed the same quadratic guards pass at every n≥25 and fail the positivity test at the lower endpoint for 9≤n≤24. This identifies the boundary of this particular relaxed quadratic, not a counterexample code. A separate shortening route from published small-length results (Kurz 2024, T(8)=20, https://doi.org/10.1016/j.exco.2024.100139) can cover the small lengths if its base is independently formalized; no external theorem is imported here.
