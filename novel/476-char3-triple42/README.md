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

## Floor-42 attack: exact classes, annealing, SAT wall

Write `total` for the valid count including the 6 constant
repartitions; floor 42 nonconstant is `total ≥ 48`, i.e. at least
7 nonconstant label-orbits. `Floor42.lean` certifies the orbit
arithmetic (total = 6 × representatives with `π₀ = id`; below-floor
iff at most 7 representatives). No example below 48 was found, and
the floor is now exact in the following classes
(`check_floor42.cpp`, orbit enumeration under simultaneous
conjugation by colour/coordinate permutations — which preserves the
count, spot-checked against direct counting — with extra-entry
values normalised by column scaling; coverage of every orbit
system asserted):

- **Both monomial, exhaustive** (518,400 pairs via 11 cycle-type
  representatives × all `γ`, matching formula
  `Σ_M 2^{components(complement)}`): min total **48**, histogram
  `48:27720, 72:43200, 96:171360, 144:760, 192:171360, 216:2592,
  288:29040, 576:59922, 864:1800, 1728:9675, 2592:40, 5184:885,
  15552:45, 46656:1`. Every monomial total is a multiple of 24.
- **`A` monomial, `supp(C) = 7`:** 22,332 orbit configs, min 48.
- **`A` monomial, `supp(C) = 8`:** 350,752 orbit configs, min 48
  (two extra entries; same-column ratio cases included).
- **`supp(A) = supp(C) = 7`:** 655,656 orbit configs, min 48.
  Lower supports are covered by the monomial / one-side classes;
  by `A ↔ C` symmetry the one-side results also hold with roles
  swapped. A support-`k` invertible matrix is a permutation
  transversal plus `k − 6` extra entries, which is what is
  enumerated.
- **Certificate neighbourhood:** all 6,260 invertible matrices
  within Hamming distance ≤ 2 entries of the extremal certificate
  have total ≥ 48.
- **Search:** deterministic simulated annealing (24 restarts ×
  6,000 single-entry steps, incremental determinant updates,
  invertibility asserted) floors at 48 in 15 restarts; elite
  crossover (1,333 invertible trials) best 48. Nothing below.

**SAT/ILP wall (exact encoding, solver unknown).** `gen_cnf.py`
encodes "at most 6 nonconstant orbits" as CNF: 81,518 variables,
383,620 clauses (entry variables, shared Laplace minor circuits
over `F₃`, 729 selection-determinant booleans, 7,775 valid-orbit
booleans, sequential-counter cardinality, column-scaling symmetry
breaking). `check_floor42.py` validates the encoding by clause
evaluation: the certificate-induced assignment (7 nonconstant
orbits) satisfies every non-cardinality clause and fails exactly
the bound; a singular assignment violates the encoding
(falsifier). CaDiCaL 1.7.4 returned **unknown** after 110 s
unrestricted and 70 s with `A` fixed monomial (prototyping);
Z3 unknown after 110 s. No SAT/UNSAT claim. Next flip: prove
total ≥ 48 in general (e.g. a weighted signed-count argument
forcing 7 nonconstant orbits, or a support/structure dichotomy
extending the exact classes), exhibit a triple below 48, or close
the CNF with a stronger encoding / case split (support pattern,
diagonal-pair type) plus a DRAT certificate.

Labels: **PURE** Lean flag core + orbit arithmetic
(`Triple42.lean`, `Floor42.lean`, pinned Mathlib, zero sorry,
standard axioms); **computational** hill-climb, exact restricted
classes, neighbourhood, annealing/crossover, CNF encoding +
clause-evaluation validation (`check.cpp`, `check_floor42.cpp`,
`check.py`, `check_floor42.py`, `gen_cnf.py`, exact, both python
modes); **written** scope/falsifier analysis above.
Candidate-novel mechanism; priority audit not performed, no
novelty claim. Vector and matroid statuses separate; neither
solved here. The general floor-42 statement remains a conjecture
from search plus exact restricted classes, not a theorem.

```bash
bash check.sh   # Lean exit 0 + axiom audit + C++ checkers + python both modes
```
