# Atlas 320 order-12 — STS candidate spectrum test

**NOT SOLVED.** Plane existence undecided. Any maximal-arc trace is
an STS(27): 117 triples, 4680 disjoint pairs, and 130 outside points
give 130 parallel classes with triple degree exactly 10 and disjoint
pair co-occurrence exactly 1 — counting identities are tight
(`130·9 = 117·10`, `130·36 = 4680`; Lean). Nonjoined spectrum
`48^1, 8^39, (−4)^90` trace identities exact. Census (computational,
script in PR body): AG(3,3) STS has 17,641 parallel classes,
co-occurrence 79 (parallel disjoint pairs) / 142 (skew), so it passes
positivity; the ternary-family example (all rules `z = x+y`) has 206
disjoint pairs in no parallel class and fails the candidate test
independently of the landed family exclusion. Flip: a candidate STS
passing the class-cover LP exactly, then PR #28 `δ < 1/8` rounding;
or spectrum exclusion of all candidates. Class-cover LP for AG(3,3)
(17,641 vars, 4,680 equations) did not return within 600s in this
cycle — stated as open computation, not a result.
