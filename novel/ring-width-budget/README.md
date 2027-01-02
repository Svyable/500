# Width-budget arithmetic for finite ring tests

Independent source-only companion to Keith Adler's [Two Rings Suffice](https://keithadler.github.io/lean-gct/Two-Rings-Suffice.pdf).
Exact donor: [`keithadler/lean-gct@93a2cb556b97214a7051d962828c09f39a3c52af`](https://github.com/keithadler/lean-gct/tree/93a2cb556b97214a7051d962828c09f39a3c52af) (Apache-2.0);
[`LeanGCT/Cycles.lean` lines 121–136](https://github.com/keithadler/lean-gct/blob/93a2cb556b97214a7051d962828c09f39a3c52af/LeanGCT/Cycles.lean#L121-L136).
The donor's `LeanGCT.Patterns.every_divisor` states that if all tested widths
are positive and the set is complete for k-cell rules, every positive N
below 2^floor((k−2)/2) divides some tested width. Completeness is arbitrary
state-graph conjugacy at every positive ring width, as defined in
[`LeanGCT/Wide.lean`](https://github.com/keithadler/lean-gct/blob/93a2cb556b97214a7051d962828c09f39a3c52af/LeanGCT/Wide.lean#L18-L20).
The source was inspected, not independently replayed by this companion.
No donor code or definitions are copied or imported.

Write D=2^floor((k−2)/2)−1, and let A be a finite set of positive widths at most W.
The donor implies the arithmetic cover condition: every positive divisor d≤D
divides some n∈A.

* Every d in (floor(W/2), D] belongs to A. A larger positive multiple of
  such d would exceed W. Therefore |A|≥D−floor(W/2), with natural truncation.
* The required divisor set can be reduced to its maximal divisibility
  elements in (floor(D/2),D]. Every d≤D has a multiple there: if it is
  already above D/2, take d; otherwise take d floor(D/d).
* At W=D, the upper half is forced and itself covers all required divisors.
  Thus its size D−floor(D/2) is the exact arithmetic optimum, and it
  minimizes any monotone set-cost objective. With D=2^(r+1)−1 the count is
  2^r. For instance, D=15 requires at least 8 distinct tests at cap 15.
  This is conditional on a complete strategy having that cap. It is not
  a claim that any such complete CA strategy exists, or that the upper-half
  widths classify rules. The donor also has additional necessary conditions.
* For any required divisor subset P with pairwise lcm(a,b)>W, the chosen
  representatives for P must be distinct, hence |A|≥|P|. Conversely,
  pairwise compatibility does not ensure a group fits in one test:
  {2,3,5} has pairwise LCM≤15 but joint LCM 30>15.

The exact finite arithmetic layer is independent of cellular automata.
It applies to any measurement design in which experiment width n resolves
mandatory periodic observables whose periods divide n. Actual statistical
identification or physical measurement capabilities require a separate
native application model; no economy or Rule 30 classification is asserted.

Independent small exhaustive check in JavaScript: D=0..12, W=0..14,
425,971 subsets of {1,...,W}; 211,117 covers. Every top-cover equivalence
and forced-width/card bound matched. For W=D all 13 exact optima matched.
This is a finite control, not a Lean certificate.

Native project pinned Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Source-only, not built yet. Suggested verification: targeted `lake build RingWidthBudget`,
warning-fatal exact direct leaf, named axiom checks (all definitions/theorems below),
and independent `lake env leanchecker --fresh -v RingWidthBudget` with current native command syntax.
Do not claim original donor theorem replay or CA completeness from this proof.
