# Attributed independent Erdős #112 bridge — source only

The original problem asks for the exact directed Ramsey function; it remains
open. The [McKenna preprint](https://aixiv.online/abs/2612.12745) gives a
near-diagonal exponential upper improvement whose Lean proof takes a precise
published geometric-lemma hypothesis. This package attempts to discharge that
specific hypothesis using Gabriel Dahia's existing formalization of Lemma 3.1
of Balister, Bollobás, Campos, Griffiths, Hurley, Morris, Sahasrabudhe and Tiba,
[arXiv:2410.17197v2](https://arxiv.org/abs/2410.17197v2).

**No new proof of the mathematical donor results, independent kernel result,
Comparator acceptance, Palomar submission or FC status change is claimed.**
The source is held and uncompiled.

## Frozen proof sources

- McKenna: [31dce0cb](https://github.com/mysticflounder/erdos-112/tree/31dce0cbba797ee93a64d229b9573e3f4f7233cd),
  MIT Lean source. The actual Main.lean is under Erdos112/.
  Lean v4.37.0, Mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a.
- Dahia: [4b27456a](https://github.com/gdahia/MulticolourRamsey/tree/4b27456a58120aa45fb6597857b763de37601462),
  Apache-2.0 Lean source. Lean v4.37.0-rc1, Mathlib 9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52.
  The exact local import closure of the named geometric lemma comprises only
  five files: GeometricLemma, Constants, TailEstimate, SpecialFunction and
  GramKernel. There is no TauCeti import in those five files. Their 15 direct
  Mathlib imports exist at McKenna's locked release, but source compatibility
  and proof elaboration have not yet been tested. Do not reuse compiled
  rc1 artifacts in the release toolchain or rewrite the donor proof.
- Native FC: [384a0d0e](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/112.lean).
  Lean v4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
  The exact-value placeholder and all existing variants remain unchanged.

All source and lock blob hashes are listed in provenance.json.
Complete original donor sources and proofs remain in their repositories.
Only the three adapters and local build recipe are committed here.

## Statements, conventions and gates

In BridgeMcKenna112.lean the geometric hypothesis uses the same normalized
finite mass sum with Finset.univ, Fin r nonempty, exact Euclidean inner
products identified with the real coordinate dot product, and exactly the
same constants. The identities use r ≥ 1, so r^(3/2) = r√r. Neither the zero
coordinate dimension nor zero outcome masses are artificially excluded.

McKenna allows both orientations of an edge and requires no loops. FC permits
both orientations and loops. Only loop deletion is needed: independence is
pairwise on distinct vertices, and every strict tournament position pair
is distinct by injectivity. Distinct pairwise-ordered lists are equivalent
to Fin m embeddings, preserving order and length including m=0.
This supplies the exact FC-style Ramsey predicate and number.

The original native FC and McKenna modules have a colliding declaration name
Erdos112.erdos_112; they also use different Lean/Mathlib locks. Therefore the
two statement comparisons are intentionally isolated. BridgeCommon112.lean
contains the literal native FC definitions with their two helper predicates
unfolded. The McKenna wrapper proves the equivalence of the common
Ramsey number and the donor number, followed by both upper improvements.
BridgeNativeFC112.lean imports the actual pinned FC module on its own exact
4.36.0 lock and compares it definitionally to the identical common source.
They are two separate native kernel gates, not one common imported
environment or an official cross-toolchain Comparator.

A core mechanical verification must:
1. Materialize the exact frozen McKenna Main.lean and the five exact Dahia
   files into an isolated v4.37.0 project with the unchanged McKenna lock,
   preserving source hashes and licenses. Use lakefile-bridge.toml for only
   these roots, not the donor's full Ramsey package or TauCeti.
2. Build the geometric donor root and the McKenna source and bridge; verify
   strict bridge compilation; audit the original geometric theorem and
   McKenna upper bounds, and every bridge theorem. Only the standard three
   axioms may occur. Replay BridgeMcKenna112 with leanchecker --fresh.
3. Separately build the actual native FC 112 leaf on the original lock
   with the same common definition file, compile and independently replay
   BridgeNativeFC112, and audit both named native comparisons. FC's original
   positive exact-value placeholder is never used.
4. Only after both gates, report attributed proof consumption with the
   distinction between a near-diagonal upper improvement and exact closure.
   Do not register or claim authorship of either donor's substantive work.

The source search found FC #10677 for Hunter's and Larson–Mitchell's bounds,
and the prior merged #10871 for the classical Erdős–Rado bound. These are
not the new asymptotic improvement. Dahia's Ramsey registration
PALOMAR-2026-12-11-000041 is not evidence that the geometric lemma is itself
a separately compared endpoint. No corresponding McKenna registry result
was identified in public indexed searches; absence is not established.

The Linux replay recipe is unrun and requires explicit --mckenna or --fc.
Use the matching official installed Lean toolchain. Never assume a successful
donor build or accept missing axioms merely because the source is available.
