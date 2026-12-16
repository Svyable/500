# Atlas 476 rank six, char 3: triple-repartition divided count `G`

**Verdict: EXACT WALL (not solved), with the divided triple count
computed.** No proof and no falsifier for dimension six in
characteristic three, and nothing here touches arbitrary rank-six
matroids. This lane executes flip #1 named in `novel/476-lin-promotion`
(PR #182): triple-repartition signed counts are divisible by `3`; here
the divided count is computed exactly. It is in fact divisible by
`48`, and the quotient `G` gives a new sufficient test for a
nonconstant triple Kempe repartition in characteristic three,
independent in flavour from the six-mark form `E(a)`. No priority
claim (priority audit not performed); no Palomar/upstream submission.

Prior state (unchanged): char-5 vector case certified; unrestricted
vector case away from char 2,3; flag-adapted bases over any field;
char-3 six-mark form `E(a) = 2D(a) + C(a) = q(T_a)` with flip "some
label `E(a) ≠ 0` for arbitrary char-3 bases, or bases killing `E`
everywhere"; squared placement sum `S(a)` as a second test
(`novel/476-char23-divided`); odd-cover / Kempe descent promotion test
with Kempe-rigid odd covers as the exact obstruction
(`novel/476-lin-promotion`, conditional on some odd-`K` decomposition
existing; the Lin rainbow-lattice input remains **CLAIM, not ours,
unrefereed, no replay**).

## The triple signed count and its division by 48

Fix three rainbow bases `B1, B2, B3` (columns indexed by colour
`i = 0, …, 5`; column `i` of `Bt` is `v^{(t)}_i`). A triple
repartition is `π = (π_0, …, π_5) ∈ (S₃)⁶`: new basis `k` receives
column `v^{(π_i(k))}_i` in colour `i`. Signed count

    F(B1,B2,B3) = Σ_π (∏_i sgn π_i) · ∏_k det(new basis k).

Cyclically permuting the labels `k` preserves each weight (a 3-cycle
is even; the three determinants permute) and acts freely, so
`F = 3D` with `D` the sum over the `2·6⁵ = 15552` orbit
representatives `π_0 ∈ {id, (0 1)}`. The two constant representatives
`π ≡ id` and `π ≡ (0 1)` each contribute
`detprod = det B1 · det B2 · det B3` (sign `(sgn τ)⁶ = 1`).

**Coefficient theorem (computational, exact).** `F` is multilinear in
the 18 columns (each column appears exactly once in each term).
Normalising `B1 = I`, `A = B1⁻¹B2`, `C = B1⁻¹B3`,

    F(I,A,C) = Σ_{σ,τ ∈ S₆} c_{σ,τ} ∏_i A_{σ(i),i} C_{τ(i),i},
    c_{σ,τ} = F(I, P_σ, P_τ).

`check.cpp` recomputes every `c_{σ,τ}` from the definition for all
conjugacy representatives `σ` (11 cycle types) and all `τ ∈ S₆`
(7920 pairs; simultaneous-conjugation invariance spot-checked), and
verifies:

- `c_{σ,τ} ∈ {0, +48, -48}` always. Hence **`F = 48·G`** for an
  integer polynomial `G`, and the divided count is `D = 16·G`
  (row relabelling extends this from `B1 = I` to general `B1`:
  the coefficient of `∏_{t,i} (B_t)_{σ_t(i),i}` is
  `±c_{σ₁⁻¹σ₂, σ₁⁻¹σ₃}`).
- `c_{σ,τ} ≠ 0` only if `ct(σ), ct(τ), ct(σ⁻¹τ)` all lie in
  `{(2,2,2), (3,3), (4,2), (6)}` — fixed-point-free cycle types.
  Necessary, not sufficient: the value table by type triple (printed
  by the checker) has 13 rows with nonzero values, four of them mixed
  `{0, ±48}`; e.g. `(3,3)|(3,3)|(3,3)` is `-48` except `τ = σ²`,
  where it is `0` (asserted control). The type triple does not
  determine `c`; no closed form for `G` is claimed.
- Controls: `σ = id`, `τ = id`, `σ = τ` all give `c = 0`
  (equivalently `F = 0` if two bases are equal: the per-colour
  antisymmetriser `Σ_π sgn π ⊗_k v^{(π(k))}` vanishes on a repeat);
  `σ` a 6-cycle, `τ = σ⁻¹` gives `c = -48`.

**Sufficient test (Lean abstract core + written assembly).** If every
nonconstant representative had a vanishing determinant mod 3, every
nonconstant weight would be `0 mod 3`, so `D ≡ 2·detprod (mod 3)`.
Contrapositive, using `D = 16G`:

> **`G + detprod ≢ 0 (mod 3)` ⟹ some nonconstant triple repartition
> has all three determinants nonzero mod 3** — a genuine triple Kempe
> move in characteristic three, not a relabelling of the original
> three bases.

`TripleDivided.lean` certifies the abstract core (orbit arithmetic,
constant-sign, the mod-3 sum lemma and sufficient test, the reduction
`16G - 2·detprod ≡ G + detprod (mod 3)`), core-only Lean 4.36.0,
`-DwarningAsError`, zero sorry/admit/native_decide, axioms
`⊆ {propext, Quot.sound}`.

**Checker evidence (`check.py`, exact, both `python3` and
`python3 -O`).** Seeded random `F₃` basis triples: `D` divisible by
16 in every trial; the test fired in 9 of the first 12 prototype
trials and the implication held against an independent echelon-DP
existence search in all trials; 3 of 12 trials had a nonconstant
repartition with the test silent — **the test is sufficient, not
necessary** (falsifier control for necessity, asserted in the
checker). No triple-rigid triple (no nonconstant repartition at all)
appeared in the seeded trials; that is computational evidence only.
Boundary controls: identical bases (`D = 0`, `G + detprod = 1 mod 3`,
test fires — correctly, since nonconstant repartitions exist); two
equal bases (`D = 0`); monomial 6-cycle/inverse triple (test silent, nonconstant
repartition exists — a second not-necessary witness).

## Relation to `E(a)`: independent flavour, no identity claimed

`E(a)` mod 3 lives on six-mark cycle types `2²·1²` (coeff 2) and
`4·1²` (coeff 1) — types **with** fixed points. The triple quotient
`G` is supported (in the `(σ,τ)` monomial basis) only where `σ, τ,
σ⁻¹τ` are fixed-point-free of types `(2,2,2), (3,3), (4,2), (6)`.
No identity `G = E(·)` is claimed or found; the divided count is a
third necessary condition a char-3 falsifier must now meet, alongside
killing `E` everywhere, killing `S(a)` everywhere, and supporting a
Kempe-rigid odd cover: for **every** triple of bases in a terminal
odd cover, either a nonconstant triple repartition exists (and the
descent must still be shown to stall) or `G + detprod ≡ 0 (mod 3)`.

Honest scope: a nonconstant triple repartition alone does not close
the descent — it need not increase the collision potential `Φ` or
create a duplicate. What is proved is the exact divided invariant and
its sufficient test; promotion from "triple move exists" to
"`Φ`-increase or duplicate" is not proved.

## Exact wall / kill criterion / next flip, ranked

1. **Triple rigidity in char 3:** prove `G + detprod ≢ 0 (mod 3)` for
   every triple of rainbow bases over `F₃` (then a nonconstant triple
   move always exists), or exhibit a triple-rigid triple — which
   necessarily has `G + detprod ≡ 0 (mod 3)` and would kill this test
   as a universal move, not Rota. Kill criterion for the lane: such
   an explicit rigid triple, verified by the echelon DP.
2. **Promotion:** from a nonconstant triple repartition to a
   `Φ`-increasing pair move or a duplicate in the odd cover (e.g.
   marked triple counts targeting a fourth family member), or a
   terminal cover where every triple move is `Φ`-neutral.
3. **Char 2 analogue:** pair-repartition divided count (divisible by
   2) and its relation to the directed 5-cycle form `C5`, whose
   realisation by a placement sum remains open.

Labels: **PURE** Lean abstract core (`TripleDivided.lean`);
**computational** coefficient classification (`check.cpp`, exact,
7920 pairs) and `F₃` trials (`check.py`, deterministic seed,
positive / falsifier / boundary controls); **written** multilinear
expansion, orbit division, sufficient-test assembly; **CLAIM** Lin
(not ours, only as claimed supplier of the starting odd cover in the
prior lane). Candidate-novel mechanism; priority audit not performed,
no novelty claim. Vector and matroid statuses separate; neither
solved here.

```bash
bash check.sh   # Lean exit 0 + axiom audit + C++ coefficients + python both modes
```
