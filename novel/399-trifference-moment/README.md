# ProofAtlas #399 — Trifference moment obstruction

**Verdict: candidate novel finite improvement, conditional; T(10) NOT solved.**
The moment mechanism excludes a 60-word length-11 code, giving
`T(11) ≤ 59` and `T(12) ≤ 88`, improving the shortening bounds `60 / 90`
from `T(10) ≤ 40`. No prior source found (12 Dec 2026 audit) states
`59 / 88`, the `20 + 20` heavy split, or the partner-mark obstruction.
`T(10)` itself remains in `31–40`; determining it is the Atlas target and
is **not** done here.

## Exact labels

| Piece | Label |
|---|---|
| 31-word length-10 code | **PURE** (Lean `decide`, this lane, independent reproduction); word list from Agentic Information Theory, 7 Dec 2026, unrefereed, already Lean-checked there — priority not claimed, Kurz does **not** supply the 31 |
| Moment core (`moment10`, `moment11_contra`, profiles, shortening arithmetic) | **PURE** (Lean, core-only v4.36, standard axioms) |
| `T(11) ≤ 59`, `T(12) ≤ 88` | **conditional / written**: Lean core + written shortening, profile, partner-mark arguments + Kurz's enumeration input below |
| Any 40-code's automorphism group is a 2-group acting faithfully | **computational + written** (C++ searches in the replay zip, audited separately; not Lean) |
| `T(9) ≤ 27` | **external**: Kurz, *Trifferent codes with small lengths*, arXiv:2310.13563, Thm 6 — enumeration not repeated |

## The mechanism

Shortening (delete words carrying a chosen symbol in one column, erase the
column) gives `2T(n) ≤ 3T(n-1)`. With Kurz's `T(9) ≤ 27`: `T(10) ≤ 40`.

Equality case at 40: every column profile is `(13,13,14)`; call the frequent
symbol *heavy*. Light deletions leave balanced 27-word length-9 codes
(Kurz input: no 26-word length-9 code has a shortening `≥ 19` — extending
all length-8 seeds of size `≥ 19` reaches at most 25; note length-8 codes
of sizes 19/20 themselves exist in bulk, they are the seeds, not excluded).
Hence every pair table is `((4,4,5),(4,4,5),(5,5,4))`. For
`h(w) = #heavy positions`, double counting gives `Σh = 140`,
`Σh(h-1) = 360`, so `Σ(h-3)(h-4) = 0`: twenty words have `h = 3`, twenty
have `h = 4`. **This equality-case rigidity is the candidate-novel step**;
the double counting underneath it is classical (Kurz §2.2).

Lift to 60 words at length 11: profiles `(20,20,20)`, pair rows permutations
of `(6,7,7)`; the size-6 cell defines *partners*. Marks (an anchor symbol
and its partner in every other column) are pairwise partners — two
shortenings in either order leave counts `(8,8,10)` with the unique `10` at
the mark. A word missing a mark survives that shortening with marked-count
`X` unchanged, so `X ∈ {3,4,11}`. But `Σ(X-3)(X-4) = 60` while each term is
`0` or `56` — impossible. Hence `T(11) ≤ 59`, and shortening gives
`T(12) ≤ ⌊3·59/2⌋ = 88`.

Prior record checked: exact values only for `n ≤ 9` (OEIS A361837 ends
`…,16,20,27`); Bhandari–Khetan arXiv:2611.33212 is asymptotic
(`Ω(1.162579^n)`, `O(n^{-1/2}(3/2)^n)`, unspecified constants) and gives no
finite `59/88`. Closest overlap: a 12 Dec 2026 Agentic Information Theory
attempt proves rigidity of hypothetical 60/90-word codes (pair matrices
`7J−P_σ`, composing partner permutations, forced 3-projections, min
distance ≥ 4) but explicitly does not exclude 60 — bounds there remain
`T(11) ≤ 60`. The moment/integrality-gap step on top of that rigidity is
the candidate-novel fingerprint. Grey-literature risk: Dec 2026 deposits
move fast; a same-month unindexed `59/88` cannot be excluded.

## What is certified here

`TrifferenceMoment.lean` (core-only Lean 4.36, no Mathlib):
`code31_trifferent` by `decide` (4495 triples, mutant falsifier included),
`moment10` (general list lemma: double counts ⇒ `h ∈ {3,4}`, exactly twenty
`3`s), `moment11_contra` (`X ∈ {3,4,11}` + double counts ⇒ `False`, since
`56k ≠ 60`), `profile10/profile11`, `pair_matrix`, `shortening_arith`
(boundary-sharp). Build `-DwarningAsError=true` exit 0, zero sorry,
`#print axioms` ⊆ {`propext`, `Quot.sound`}.

`check_trifference.py`: independent checker, positive/falsifier/boundary
controls, PASS under `python3` and `python3 -O`.

## December 14 frontier attack: shortening bridge and a moment-only falsifier

**Status: Lean-core proved locally (independent exact-head CI pending).** These
are unconditional *structural lemmas*, not a solution of T(10) or T(11).

- `Shortening.lean`: defines trifference directly for arbitrary ternary
  word families, with one distinguished coordinate. Its
  `shortened_trifferent` proves that remove-a-symbol then
  delete-the-coordinate preserves three-way trifference for **every**
  family, without importing the bound T(9) or the moment assumptions.
  `kept_projection_injective` proves the missing cardinality preservation
  **when a third retained distinct word exists**; a two-word
  counterexample `two_kept_words_can_collapse` confirms the exceptional
  case is genuine. This still does not formalize the finite-cardinality
  inequality `2T(n) ≤ 3T(n-1)`, its n=0 base, or Kurz's enumeration.
- `HeavyDesign.lean`: gives **40 explicitly distinct subsets of ten
  positions** (20 triples, 20 quadruples) with replication 14 at every
  position and pair incidence 4 at every distinct pair. All these
  necessary heavy-count and pair-heavy moment equations are
  simultaneously satisfiable. Therefore this moment-only system
  cannot rule out a hypothetical 40-word length-ten code; any proof of
  `T(10) ≤ 39` needs **light-symbol and/or three-way information**.
  This incidence design is **not** a trifferent code and says nothing
  about whether a 40-code actually exists.
- `check_gap.py`: independent exact arithmetic reconstruction from the
  literal Lean witness and negative controls under ordinary Python
  and `python3 -O`; it is not substituted for kernel replay.

The target frontiers are now (i) formalize finite set-cardinality accounting
for shortening, including the two-survivor case, and (ii) use the pair
light-symbol cells and/or triple correlations to rule out every completion
of the feasible heavy design family. The incidence witness falsifies the
simpler proposed route, *not* the open conjecture.

## What is not certified

The complete finite-cardinality shortening inequality (as distinct from the
now proved predicate preservation/injectivity gate), balancedness of 27-word
shortenings, the partner-mark argument, and automorphism searches remain
written/computational rather than fully Lean-certified. Next flip: formalize shortening +
partner marks over an abstract code type (then `T(11) ≤ 59` is Lean modulo
exactly one external input, Kurz `T(9) ≤ 27`), or attack the asymmetric
40-word case via the forced `20 + 20` split toward `T(10) ≤ 39`.

Replay zip audited: `Trifference-replay.zip`
sha256 `317363a308da948132cca622e8028d45119f4eba26f47d91200c6bf480aaf1c6`.
Independent replay 12 Dec 2026 reproduced `replay.txt` exactly (31 words /
4495 triples; flip 116401 systems, max 1 compatible four-set; five 5136
orbits, depths `45, 72579, 3149089, 958700, 1916, 2, 0, 0`; three
`[35, 6718, 1127519, 7992154, 18331, 0, …]`), verdict **sound modulo the
Kurz inputs, no fatal bug found**. Caveats: the zip's `check.py` uses bare
`assert` (mutant false-passes under `python3 -O`; this lane's checker uses
explicit guards), `replay.py` does not assert flip/five outputs against
`replay.txt` (manual diff was identical), and the symmetry-reduction
justifications for the C++ searches (five canonical group, three normalized
root, flip labeling — all verified in audit, five actually excludes 7
compatible orbits, not just 8) are written arguments, not machine-checked.
