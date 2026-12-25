# Quarter-density residue 4: exact construction for every positive k

At density 1/4, #405 proved ceil(n/6) ≤ f(n) ≤ ceil(n/6)+1,
leaving residues 4,5,11 modulo 12 undecided. This settles residue 4
for n=12k+4, k≥1:

    f_{1/4}(12k+4) = 2k+1.

The usual triangle-covered book problem is used, not the ordinary
book problem that permits uncovered edges. #405's lower bound is used
unchanged; the new graph realizes its lower endpoint.

Take the classical three-by-four grid (vertices 0..11, adjacency when
both row and column differ), blow each cell up to k independent
vertices, and add four singleton vertices. Their core neighbors are

    S0={0,1,2,4,5,6}
    S1={0,1,2,8,9,10}
    S2={0,3,4,7,8,11}
    S3={5,6,7,9,10,11}

Add extra edges 02,03,13,23. Every edge has exactly two core pages and
zero or one extra page: 21 template edges have profile (2,0), 43 have
(2,1). Thus every realized edge has 2k or 2k+1 pages. The unordered edge
count is 36k²+24k+4=(12k+4)²/4. This proves both feasibility and exact
optimality by the existing Edwards/Khadzhiivanov–Nikiforov lower bound.

The general weighted-template adapter extracts the counting interface
of Grid.lean: future constructions need only supply a finite template
and the linear/quadratic coefficients. The old grid result is not
reproved. Kernel checks every finite template coefficient and the
arbitrary k arithmetic; the lower bound is consumed directly.

Boundary: k=1 yields 16 vertices, 64 edges and maximum book size 3.
At k=0 the extra graph contains an uncovered pendant edge. Independent
all-graph enumeration on n=4 gives cap-one maximum 3 (<4), so n=4 is
exceptional; this finite negative case is a Python control, not claimed
as part of the new Lean theorem.

Prior art: classical Edwards/Khadzhiivanov–Nikiforov book bound;
ER(12,6,2) grid as used in #405. The four-singleton extension is the
new construction here; priority not claimed or fully audited.
Residues 5 and 11 remain unresolved, and the logarithmic growth question
below 1/4 is separate.

Certification target: warning-fatal Lean 4.19, exact-head CI, standard
axioms, fresh kernel replay of the checkout and deterministic archive.
