# Atlas #399 — sharp affine four-coordinate certificates

**Scope:** unconditional core-Lean characterization of ternary codes indexed by equal-heavy-support pairs. No restriction on length, coordinate type, label type, cyclicity, moments or complementarity. This does not assert that an arbitrary code can be partitioned into such pairs, and does not solve T(10) or the exponential-rate problem. Mathematical priority is unestablished.

## Exact endpoints

- `Atlas399.AffinePair.raw_four_coordinate_iff`: for three actual word pairs A,B,C with the same heavy-symbol positions inside each pair, all eight cross-pair selections have a rainbow iff four coordinates (possibly repeated) certify every selection.
- `Atlas399.AffinePair.paired_iff`: the entire indexed pair-family is trifferent iff (1) for every ordered pair of distinct labels A,B there is a coordinate where the A words are distinct light symbols and B is heavy and (2) for every three distinct labels their eight cross-pair selections admit a four-coordinate certificate.
- `sharp_all`, `sharp_no_three`, `sharp_four`, `sharp_distinct`, `sharp_code`: an actual six-word, length-four trifferent code realizes the sharp bound. No three coordinates cover its eight cross-pair selections, even allowing repeated indices.

The whole indexed-family theorem includes triples taking both copies from one pair. Equal-heavy is a hypothesis on the structured family, not an external conjecture or a claim about unrestricted codes.

## Mechanism

Each pair's value at a coordinate is its representative symbol (heavy=2 or light=0/1); on a light coordinate the second copy may either preserve or flip the first copy's light label. For a triple of different pairs, any coordinate without exactly one heavy symbol cannot be rainbow and imposes no constraint. At a singleton-heavy coordinate, failure to be rainbow is equality of the two light labels, hence a single affine equation in the three Boolean copy choices. Its coefficients may be zero, unary or binary. This semantics is formally verified by `local_exact` and `represent`.

If all copy choices have a rainbow, choose a coordinate excluding choice 000. If its avoidance equation has no solution, that single coordinate suffices. Otherwise choose a surviving copy choice and a second coordinate excluding it. The two nonredundant affine equations leave at most two surviving assignments, as proved by `two_rows_count` over the sixteen possible affine equations on three bits. Choose a rainbow coordinate for each of the at most two survivors. Four coordinates suffice. This proof is uniform in the coordinate type and formalizes the semantic bridge instead of relying on an unverified SAT answer.

## Sharpness

The following six words form a length-four trifferent code:

| Pair | Copy 0 | Copy 1 |
|---|---|---|
| A | 0021 | 1121 |
| B | 2002 | 2112 |
| C | 0200 | 0211 |

The four coordinate failure equations for copy bits x,y,z are x=0, x+y=0, y+z=0, z=1 over F2. They are inconsistent, but deleting any row leaves a solution. Lean checks the six words are distinct and all triples triffer, and checks every selection of three coordinates fails to cover the eight cross-pair selections. The four-coordinate statement therefore cannot be replaced by the three-coordinate result from PR #73 without further assumptions.

## Certification and provenance

Extends the complementary-pair mechanism from [PR #73](https://github.com/Svyable/500/pull/73), whose dedicated exact-head CI completed successfully. The finite affine linear-algebra mechanism is classical; candidate contribution is the exact ternary semantics, full equal-support pair-family equivalence and sharp boundary. A brief related-literature search did not settle priority; no claim of mathematical novelty or new unrestricted bound is made. No donor code copied.

Core Lean 4.36.0 with warnings fatal: local exit 0, ten printed endpoint axiom reports restricted to propext, Classical.choice, Quot.sound; no proof escapes. Tested Git blob 6f860062d8c0bd1a4caf94873918bb400d099299; SHA-256 393b9b3b63e992994344e8e4d5616991be84b55a81b74500721f721d823fb75b. GitHub source blob matched.

Run `bash novel/399-affine-pair/check.sh`. Exact-head workflow checks the pinned source independently; its status must be read before claiming CI success. No merge or registry action.

## Next flip

For a hypothetical size-40 length-ten code, each heavy support has multiplicity at most two. This theorem treats the doubled groups without requiring opposite light labels at every coordinate. Extend the encoding to mixed singletons and doubles; solve the support incidence and affine obstruction simultaneously without cyclic symmetry, rather than assuming that all supports are doubled.
