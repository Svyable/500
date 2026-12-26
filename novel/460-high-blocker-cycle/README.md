# High-label four-cycle exclusion

Actual offsets in [X,2X), high primes p with X<3p, X≥1300 and 2X²≤n≤4X². A prime pair labels a common actual translate n−a; each pair has at most one offset, and each offset has at most two high labels. The integral opposite-product lemma excludes a simple four-cycle. The control n=10512453340, X=1300 gives four actual prime-pair labels outside the endpoint band, so the scale restriction is real. At X=1440, n=4739650 (inside the band), primes 599,659,719 form an actual triangle, with offsets 2758,1440,2159 respectively. Thus distinct triangles are edge-disjoint but general forest assertions are false. This independent proof consumes the same actual prime-divisibility incidence relation as #542 without importing its unrelated quasi-Sidon donor package. No claim of general acyclicity, greedy selection, priority, or pointwise divergence. The written arithmetic came from the same-endpoint blocker proof hunt.

The proof module at 4ed691da2fb6c024083f15e5d5d923b9c63e9fd2 passed warning-fatal source, eight named standard-only axiom audits, independent kernel replay, and both native verify checks. This documentation-only revision does not change the proof source.

## Mesoscopic extension

`Mesoscopic.lean` replaces the fixed coefficient ceiling by the exact dynamic condition 2·A·W<N on each opposite cofactor product A. From actual prime-pair divisibility, kX²<9n; hence A X⁴<81n², so 324n≤X³ and 2X²≤n suffice, with X≥1300. It reuses the original opposite-product rigidity after coefficients cancel and covers the entire old band plus new scales. An actual triangle at X=3168, n=47841428, primes 1439,1511,1583 and offsets 6190,3168,4751 is outside the original band but inside this one. No optimality, general forest, or pointwise divergence claim.
