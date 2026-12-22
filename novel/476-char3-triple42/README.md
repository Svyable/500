# Atlas 476 char 3: triple-rigidity hill-climb floors at 42; `H` flag witness in Lean

**Verdict: EXACT WALL (not solved), with a sharp computational
floor and a falsifier control that caught a real bug.** No
triple-rigid triple over `F₃` was found: simulated annealing on
the number of nonconstant triple repartitions with all three
determinants nonzero floors at **42** in every restart, the same
minimum as the monomial class sample. The divided-count test
`G + detprod ≢ 0 (mod 3)` (`novel/476-triple-divided`) is therefore
not killed by this search; whether a triple-rigid triple exists —
equivalently whether `G + detprod ≡ 0 (mod 3)` can hold with no
nonconstant repartition at all — remains open, as do the general
four-basis `H ≠ 0` witness (`novel/476-char3-H`), rank-6 char 3,
and arbitrary rank-six matroids. No priority claim; no
Palomar/upstream submission.

Prior state (unchanged): char-5 rank-six vector certified;
unrestricted vector away from char 2, 3; flag bases any field;
char-3 tests `E(a)`, `S(a)`, `G` each sufficient, none known
necessary; monomial triples at rank 6 are never triple-rigid
(exhaustive, `novel/476-char3-rigid`); Kempe-rigid odd covers exist
at rank 3 (same lane) and falsify naive `Φ`-descent promotion.

## Triple-rigidity hill-climb (computational, exact)

Bases normalised to `I, A, C` over `F₃`. Objective: nonconstant
`π ∈ (S₃)⁶` with all three new-basis determinants nonzero
(constant `π` contribute the 6 relabellings; the label-permutation
action is free, so the count is divisible by 6 — asserted in the
checker). Annealing mutations: single-entry, row, and column
operations on `A, C`, invertibility asserted before scoring.

- **Certificate attaining 42** (non-monomial, support 20/14),
  replayed exactly by both checkers:

  ```
  A = 100121;202012;211211;000021;000002;001011;
  C = 002200;200001;101011;220000;020000;220100;
  ```

  Valid repartitions 48, nonconstant 42, divided numerator
  `D = 0` (so `G = 0`), `G + detprod = 1 mod 3`: the divided test
  fires on the extremal example, through `detprod` alone.
- **Hill-climb:** 4 seeded sparse near-monomial restarts in
  `check.cpp` all floor at exactly 42 (prototyping: 9/9 restarts,
  including dense starts at count ~2000, reached 42; none below).
  Random dense triples score in the thousands (200-sample minimum
  2424); monomial sample minimum over 2000 seeded pairs is also
  42. The floor 42 is a **conjecture from search**, not a theorem:
  no lower-bound proof is claimed. Next flip: prove
  nonconstant count `≥ 42` (then triple moves always exist with
  multiplicity), or exhibit a triple below 42 by smarter search
  (SAT/ILP encoding of the vanishing clauses).
- **Falsifier control (bug caught):** an early prototype inverted
  the unnormalised Gaussian pivot representative (e.g. `-2`, which
  is `1 mod 3`) and reported objective 0 — with a **singular**
  basis. The singular trap
  `C = 112000;001000;111110;021002;222000;202000;` is asserted
  singular by both corrected checkers, and every scored state is
  asserted invertible. Objective `count - 6` is only meaningful
  under that assertion.
- **Boundary control:** identical bases give 46650 nonconstant
  valid repartitions, `D = 0`.

## `H` flag witness (Lean)

`Triple42.lean` certifies the common-flag case of the four-basis
`H` problem: for upper-triangular `B0..B3` in characteristic
three, `H` depends only on the diagonals
(`H_upper_triangular`; the six `4`-cycle traces coincide and
`6 = 0`), and the diagonal patterns `(1,-1,0,0,0,0)` twice and
`(0,0,1,-1,0,0)` twice give trace-zero matrices with `H = 2` for
arbitrary strictly upper entries (`H_flag_witness`). Falsifier
control: all four diagonals equal to the first pattern gives
`H = 0` (`H_flag_equal_diagonals_vanish`) — the pattern split is
load-bearing. This isolates the remaining difficulty exactly:
without a common flag, pair and cycle traces no longer read off
one diagonal. Structured-basis sampling in prototyping (identical,
flag, block, tensor, Singer frames over `F₃⁶`) never killed `H`;
the flag/identical score 360/625 nonzero basis quadruples was the
observed floor. No general witness is claimed.

Labels: **PURE** Lean flag core (`Triple42.lean`, pinned Mathlib,
zero sorry, standard axioms); **computational** hill-climb +
certificate + controls (`check.cpp`, `check.py`, exact, both
python modes); **written** scope/falsifier analysis above.
Candidate-novel mechanism; priority audit not performed, no
novelty claim. Vector and matroid statuses separate; neither
solved here.

```bash
bash check.sh   # Lean exit 0 + axiom audit + C++ hill-climb + python both modes
```
