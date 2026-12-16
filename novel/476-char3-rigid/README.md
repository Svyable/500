# Atlas 476 char 3: Kempe-rigid odd covers exist at rank 3; monomial triples never rigid at rank 6

**Verdict: FALSIFIER for the naive Φ-descent promotion (not for Rota),
plus two exact classifications.** The odd-cover/Kempe promotion lane
(`novel/476-lin-promotion`) isolates the obstruction as a Kempe-rigid
odd cover of positive excess and asks whether such covers exist in
char 3. At rank 6 that is open. This lane shows the obstruction is
real already at rank 3 over `F₃`: an explicit duplicate-free odd
cover of size 5 whose reachable component under **all** pair and
triple repartitions is closed (2 families, all `Φ = 11`, no
duplicate, no exact cover), and even 4-/5-repartitions cannot
escape. So Φ-maximal descent — even with Φ-neutral exploration and
triple moves — does not promote in general; rank-6 promotion needs
an extra ingredient beyond descent (a different potential, a
restricted starting cover, or the divided-count tests `E`/`S`/`G`
used as move generators, not just existence tests). Nothing here
touches Rota at any rank: rank 3 is classical (and rank ≤ 3 was
registered independently, Palomar `2026-12-16-000060`, not ours),
rank 6 char 3 remains open, matroid case untouched. No priority
claim; no Palomar/upstream submission.

Prior state (unchanged): char-5 rank-six vector certified;
unrestricted vector away from char 2, 3; flag bases any field;
char-2 divided form is directed `C5`; char-3 tests `E(a)`, `S(a)`,
and triple quotient `G` (`F = 48G`) each sufficient, none known
necessary; Lin rainbow-lattice input remains **CLAIM, not ours**.

## The rank-3 rigid odd cover (computational certificate)

Colour classes (columns) over `F₃`, bases `B₀,B₁,B₂` with
`det = 1` each; a rainbow basis is a choice tuple `(a₀,a₁,a₂)`
picking column `aᵢ` of colour `i` with nonzero determinant
(17 of 27 choices). Certificate family (`check.py`):

```
BASES = [[[0,2,0],[1,1,1],[1,1,2]],
         [[0,0,2],[1,0,0],[0,2,2]],
         [[2,2,1],[0,2,0],[0,2,1]]]
FAM   = [(1,1,0), (2,0,2), (0,1,2), (2,1,1), (2,2,2)]
```

Verified exactly: coverage `[[1,1,3],[1,3,1],[1,1,3]]` (odd cover,
excess `(5-3)/2 = 1`), duplicate-free, `Φ = Σ|B∩C|² = 11`, no
exact-cover subfamily. Nontrivial repartitions (new multiset ≠ old):
4 pair and 84 triple, **all** Φ-neutral (`Φ = 11`) and
duplicate-free. Breadth-first reachable component under pair+triple
moves: exactly **2 families**, both size 5, duplicate-free — so no
sequence of pair/triple repartitions, Φ-increasing or neutral,
reaches a duplicate deletion or an exact cover. All 1728 valid
4-repartitions and 25920 valid 5-repartitions are likewise
Φ-neutral and duplicate-free: higher repartitions of this family
do not escape either. The Lean core formalises the abstract reason
this is an obstruction (`reachable_preserves`,
`not_reachable_of_invariant`): an invariant preserved by every move
blocks every reachable target violating it.

Discovery label: found by seeded Φ-descent exploration (rank 3:
5 of 200 random odd covers terminated at size 5; rank 4 pair-only
descent: 14 of 58 terminated at size 6 — exploration counts, not
replayed by the checker; the certificate above is replayed).
Controls in `check.py`: exact cover terminal at size 3 with
`Φ = 0`; perturbing one choice breaks oddness; a non-basis choice
is rejected. Falsifier scope, exact: this kills "descent from an
arbitrary odd cover promotes" and "pair+triple moves suffice at
small rank". It does **not** kill promotion from a *specific*
starting cover (e.g. Lin's `K`-decomposition with structure), nor
any rank-6 statement.

## Monomial triples at rank 6 are never triple-rigid (exhaustive)

For monomial bases `I, P_σ, P_τ` (`σ,τ ∈ S₆`), `check.cpp`
enumerates all `518400` pairs and decides, by exact DP over colours
with used-row masks, whether a nonconstant triple repartition with
all three determinants nonzero exists. **Result: 0 triple-rigid.**
So the triple move always exists in the monomial class — a
triple-rigid triple over `F₃`, if one exists (killing the `G` test
as a universal move, `novel/476-triple-divided` flip #1), must be
genuinely non-monomial in every normalisation. This complements the
pair picture, where monomial rigidity is exactly the 6-cycle:
triple moves strictly break monomial rigidity.

## Pair-rigid pairs at rank 3 over F₃ (exhaustive classification counts)

`check.cpp` enumerates `GL₃(F₃)` (11232 matrices): **1808 pair-rigid**
(principal-minor criterion `aᵢᵢ · det A_{[3]\i} = 0` for all `i`).
Diagonal-pattern counts (bits = nonzero diagonal): `000:336`,
singletons `288` each, pairs `192` each, `111:32` — rigid pairs
exist with every diagonal pattern, so no diagonal-vanishing
classification. Support sizes: `3:16` (exactly the scaled 3-cycles,
monomial rigid), `4:192`, `5:768`, `6:800`, `9:32`. Pair rigidity
at rank 3 is common (16%), unlike rank 6 over `F₃` where random
pairs were rigid `0/2284` in the promotion lane — rigidity is a
small-rank phenomenon for pairs, which is exactly why the rank-3
odd-cover obstruction above does not transfer to rank 6 by itself.

## Exact lemma: complementary principal-minor dichotomy (Lean core)

For invertible `A`, Jacobi's complementary-minor identity
`det A_{Sᶜ,Sᶜ} = det A · det (A⁻¹)_{S,S}` plus pair rigidity
`det A_{S,S} · det A_{Sᶜ,Sᶜ} = 0` gives, for every `S`:

> **`det A_{S,S} = 0` or `det (A⁻¹)_{S,S} = 0`** — in particular
> every diagonal entry of `A` or of `A⁻¹` in the same position
> vanishes; if all `aᵢᵢ ≠ 0` then `diag(A⁻¹) = 0`.

`Rigid.lean` proves the abstract algebraic core over `Int`
(`rigid_complementary_dichotomy`, `inverse_diagonal_zero_of_rigid`)
with Jacobi as the written input, plus a boundary control (both
disjuncts occur) and a falsifier control (without rigidity the
conclusion fails — rigidity is load-bearing). Rank-6 use: a rigid
pair in a terminal odd cover has, at every colour, `aᵢᵢ = 0` or
`(A⁻¹)ᵢᵢ = 0`; combined with the `E`/`G` support restrictions
(fixed-point-free cycle types) this is one more necessary condition
a char-3 rigid cover must meet. No classification is claimed from
it yet.

## Exact wall / next flip, ranked

1. **Rank-6 rigid odd cover:** exhibit one (kills descent promotion
   at rank 6) or prove none exists under pair+triple moves. The
   rank-3 certificate says search must use rank-6-specific input
   (`E`/`S`/`G` vanishing), not descent alone. Computational next
   step: seeded Φ-descent at rank 6 over `F₃` from random odd
   covers, terminal-size distribution vs the rank-3/4 rates.
2. **Triple-rigid triple over `F₃`:** now known non-monomial if it
   exists; hill-climb on the number of valid nonconstant
   repartitions, or prove `G + detprod ≢ 0 (mod 3)` always.
3. **Move generation from divided counts:** turn `G ≠ 0` (or
   `E(a) ≠ 0`) into a Φ-increasing or duplicate-creating move, or
   exhibit a terminal cover where every divided-count move is
   Φ-neutral — the rank-3 component is the small model of that
   stall.

Labels: **PURE** Lean abstract core (`Rigid.lean`, core-only Lean
4.36.0, `-DwarningAsError`, zero sorry/admit/native_decide, axioms
⊆ `{propext}`); **computational** (`check.cpp` exhaustive GL₃ +
monomial triples; `check.py` exact certificate, both `python3` and
`python3 -O`); **written** (Jacobi assembly, falsifier scope);
**CLAIM** (Lin, not ours; rank ≤ 3 Palomar registration, not ours).
Candidate-novel mechanism; priority audit not performed, no novelty
claim. Vector and matroid statuses separate; neither solved here.

```bash
bash check.sh   # Lean exit 0 + axiom audit + C++ exhaustive + python both modes
```
