# Atlas #399 — rate CLAIM audit + Sidon-decomposition bridges: exact promotion tests

**Verdict: EXACT WALLS, not a solution.** `T(10)` remains in `[31, 40]`;
no `B ≤ 1` 32-set found in this lane's search (below); the
Girardi–Della Fiore–Lami–Dalai rate bound stays an external **CLAIM**
(audited, not assumed, not imported). What is new here is a bridge ledger
with exact promotion tests: the naive Sidon-decomposition bridges into
trifference **fail** for counting reasons, the unweighted signed
certificate fails by a computed margin, and the surviving bridge shape
is pinned to proportional extraction + structured-piece bound with
subexponential `K` — which is exactly the shape the rate CLAIM's proof
(random restrictions + binary embedding + fourth moment) instantiates,
and exactly what a Lewko-style finite partition cannot supply.

## 1. The rate CLAIM, audited not assumed

Girardi, Della Fiore, Lami, Dalai, *Trifferent codes have exponential
growth strictly below 3/2*, arXiv:2612.20309 (12 Dec 2026). Abstract:
random restrictions control pairwise distances; a binary embedding and
fourth-moment estimate give cancellation in triple sums signed by the
parity of the number of trifferent coordinates; a sum of squares and a
sublinear-degree polynomial give the strict inequality, with an explicit
exponential improvement. MathWorld records the explicit form
`T(n) ≤ (3/2)^n exp(-10^-10 n)` for large `n`, i.e.
`limsup T(n)^(1/n) ≤ (3/2) e^{-10^-10} = 1.49999999985…`, and attributes
most of the proof to GPT-6.3 Astra (authors' disclosure). The arXiv
record carries an ancillary Lean supplement (`TrifferentCodes_Lean/`,
files `Basic/Binary/Comparison/Elementary/Fourier/Functional/Main/
TestPoly/WeightedPairs/WeightedParity/Axioms`); the sibling lane
`../399-walsh-tilt` records its endpoint as `Trifferent.T_le_explicit`
from `n ≥ 10^12`, Lean 4.37.0-rc2, and retunes the tilt to `10^-9`
on paper (written composition, kernel + margins Lean-certified there).

Audit status here: **statement and provenance checked; proof not
replayed.** Building the ancillary Lean is processing flagged external
code and needs Sven's plain-words go-ahead scoped to that supplement;
until then the bound is CLAIM, however plausible. Promotion test for
the CLAIM, exact: (i) build at its pinned toolchain, exit 0;
(ii) `#print axioms` on the headline theorems ⊆
`{propext, Classical.choice, Quot.sound}`; (iii) statement match —
distinct triples, length `n`, explicit constant and threshold as
stated, no hidden hypothesis in the definitions; (iv) grep
`sorry/admit/axiom/native_decide`. Any failure keeps it CLAIM.

**No `T(10)` plug, twice over** (Lean `rate_claim_no_t10_plug`):
`(3/2)^10 = 59049/1024 ≈ 57.67 > 40` already exceeds the known upper
bound before the `exp(-10^-9)` factor at `n = 10`, and the supplement
threshold `n ≥ 10^12` excludes `n = 10`. The rate CLAIM neither proves
nor disproves `T(10) ≥ 32`; the finite flip is independent.

## 2. Sidon-decomposition bridges: promotion tests

Lewko's Sidon decomposition (Palomar 2026-12-15-000051, YES modulo
statement-match audit; priority vs Yi Yu's Dec 12 written claim
unresolved): analytic Sidon iff finite union of quasi-independent
(dissociated) sets; partition into `K(δ)` dissociated parts via
proportional dissociated extraction. Clone the mechanism into
trifference — the clone inherits the plan, never the status. Four
candidate bridges, each with its exact promotion test:

### Bridge A: partition the codewords into dissociated pieces — KILLED (counting)

In `F₃ⁿ` a dissociated set `D` (no nontrivial signed relation
`Σ εᵢvᵢ = 0`, `ε ∈ {-1,0,1}`) has all `3^|D|` signed sums distinct in a
group of size `3ⁿ`, so `|D| ≤ n` — in exponent 3, dissociated is just
linearly independent. A partition of a code `C` into `K` dissociated
pieces gives `|C| ≤ K·n` (Lean `partition_bound`), so
`K ≥ |C|/n`: exponential for any exponential code, `K ≥ 4` already at
`n = 10` (Lean `dissociated_partition_lower`). Finite-`K` decomposition
of the codewords themselves cannot exist, let alone improve the rate.
The zero word is a second obstruction: `{0}` is not dissociated, so a
code containing `0` (seed31 does) cannot be partitioned at all without
translation, and translation does not fix the counting.

### Bridge B: dissociated pieces in the binary embedding — KILLED (counting)

Embed letters as nonzero vectors in `F₂²` (the CLAIM's embedding;
`../399-walsh-tilt`), codewords in `Z^{2n}` with bounded coordinates.
Signed sums of a dissociated `m`-set are `3^m` distinct points in a box
of side `2m+1` per coordinate: `3^m ≤ (2m+1)^{2n}`, so
`m = O(n log n)` (`m ≤ 95` at `n = 10`, checker-verified). Partition
into `K` such pieces still forces `K` exponential. Same kill, one
log factor later.

### Bridge C: the code itself is Sidon — FALSIFIED at T(10) scale

Distinct pair sums would give `|C|² ≲ 3ⁿ` (rate `√3`, worse than `3/2`
anyway). Worse, it is false for the known extremal shape: seed31's 496
pair sums `i ≤ j` in `F₃¹⁰` take only **351** distinct values
(Lean `seed31_not_sidon`, max multiplicity 16 in the checker). The
near-extremal codes are additive-structured, the opposite of Sidon:
seed31 and both `B = 2` 32-sets below lie in the same 8-dimensional
subspace `V = {x₂+x₃+x₄ = 0, x₁+x₇+x₉ = 0}` (0-based; Lean
`in_subspace_V`, rank 8 in the checker). Random triples in `V` are bad
with exact probability `(7/9)⁴·(37/81)² ≈ 0.07636 < (7/9)^10 ≈ 0.08101`
(checker, exact fractions) — the local-constraint subspace is a mild
attractor, which is why perturbed-seed search keeps landing in it.

### Bridge D: proportional extraction + structured piece — SURVIVES, pinned

The only shape that can work: extract a subcode of proportion `≥ 1/K`
with `K` subexponential, bound structured pieces by `βⁿ`, `β < 3/2`;
then `|C| ≤ K·βⁿ` (Lean `extraction_bound` / `partition_bound`) and the
rate is `≤ β`. Promotion test, exact: name the extraction (proportion
as a function of `n`), name the structure, prove the piece bound, and
check `K^{1/n}·β < 3/2`. The CLAIM's proof is this shape with
random restrictions as extraction and the signed fourth moment as the
piece bound. A Sidon-flavoured variant must extract pieces with low
additive energy **and** a piece bound beating `3/2`; Bridges A–C show
the pieces cannot be dissociated/Sidon in the ambient group, so the
structure has to live in the restriction/embedding, not the codewords.

### Signed certificate at T(10) scale — fails by a computed margin

For `S = Σ (-1)^(rainbow count)`, `B` bad triples, `T` all triples:
`2B ≤ T + S` for every code (Lean `two_badCount_le`, general proof).
Certifying `B ≤ 1` for 32 words from the unweighted sign alone needs
`S ≤ 2 - 4960 = -4958`. Observed: seed31 `S = -437` (`B = 0`),
other-basin 32-set `S = -508` (`B = 2`), far 32-set below `S = -580`
(`B = 2`) — the certificate route fails by `4378` even though `B = 2`
is one bad triple away (Lean `signed_certificate_gap`). Perfect
cancellation `S = -T` does occur at the structured extreme: the
length-4 Tetra code has `S = -84 = -T`, `B = 0`. So weighted/restricted
signs (the CLAIM's polynomial tilt) are load-bearing; the bare sign is
a falsified certificate, not a near miss.

## 3. B ≤ 1 search (finite flip, independent of the rate CLAIM)

`search.cpp` is a large-neighbourhood search: destroy `d = 8..16` words
of a known near-code (biased to bad-triple words), pool all words with
cross-bad `≤ 2–3` against the surviving core (exact enumeration of bad
words per core pair), anneal subset swaps minimizing total `B` exactly
(incremental contributions, verified from scratch). Archive seeded with
the `B = 2` other-basin set, the `B = 3` rung and its two one-word
`B = 2` improvements, `B = 5` rung, and seed31 + best extra word
(`B = 8`). New witness from this search (seed 22): a 32-set with
`B = 2`, **disjoint from seed31** (intersection 0, vs 5 for the
other-basin set), `S = -580`, also in `V` — Lean-certified
(`code32far_*`):

```
360 2536 5207 5412 6795 10762 12344 13608 16820 19337 22593 25803
26137 27528 27845 28677 31690 34127 35112 38098 38808 39802 40891
41933 42815 43746 47678 49016 50910 54608 55711 57345
```

Search outcome (this lane): LNS seeds 11/22, 900 s each, 5,063 + 4,877
iterations, 119M anneal steps, best `B = 2` (many distinct `B = 2`
sets, all in `V`), no `B ≤ 1`. CP-SAT (OR-Tools, exact encoding,
`B ≤ 1`, 900 s each): restricted to `V` (sound restriction, word 0
fixed by translation) UNKNOWN; unrestricted with the first-pair
distance pattern fixed to the other-basin value UNKNOWN. No exclusion
is claimed from either. Heuristic search certifies nothing by itself;
witnesses are certified by `SidonBridge.lean` / `verify.py`.

## Exact labels

| Piece | Label |
|---|---|
| `2B ≤ T + S`; signed sums `-437/-508/-580/-84`; `V` membership; pair sums `496 → 351`; partition/extraction arithmetic; no-`T(10)`-plug | **PURE** (Lean `decide` + general proofs, `SidonBridge.lean`) |
| `P(bad)` in `V` vs full, exact fractions; dissociated `m ≤ 95` at `n = 10`; rank 8 | **computational** (checker, exact rational arithmetic) |
| Bridges A/B killed, C falsified, D pinned; signed certificate gap | **written** (counting arguments above; finite shadows Lean-certified) |
| Girardi et al. rate `< 3/2`, explicit `exp(-10^-10 n)`, supplement `n ≥ 10^12` | **CLAIM** (external, audited statement/provenance only; replay needs scoped go-ahead) |
| Lewko Sidon decomposition / Erdős 774 | **CLAIM** (external, modulo statement-match audit; priority unresolved) |
| `B ≤ 1` / `T(10) ∈ [31,40]` / rate | **open** — no claim |

## Reproduce

```sh
bash novel/399-sidon-bridge/check.sh
```

runs `verify.py` under `python3` and `python3 -O`, smoke-runs the LNS
search, and builds `SidonBridge.lean` with Lean 4.36
`-DwarningAsError=true`, zero sorry/admit/native_decide, auditing
`#print axioms` against `{propext, Classical.choice, Quot.sound}`.
No Palomar/upstream submission; no priority claim.

## 4. Triple SDP at β = 1.49: two-scale saturation kill criterion

Slate lane 4 asks whether a Schrijver-style triple SDP can prove rate
`β = 1.49` — far stronger than the CLAIM's `1.5·e^{-10^-10}` — or
whether it saturates. Exact criterion, stated before computing:

* **Promotion:** if the SDP bound `U(n)` (max pseudo-code size at length
  `n`) satisfies `U(n₀) < 1.49^{n₀}` at some scale `n₀`, and the SDP is
  tensor-closed (`U(m+n) ≤ U(m)·U(n)`, dual certificates tensor), then
  rate `≤ U(n₀)^{1/n₀} < 1.49`.
* **Kill (two-scale saturation):** if primal pseudo-codes feasible for
  the SDP have size `≥ 1.49^n` at two scales `n` and `2n` with values
  consistent with tensoring (`U(2n) ≳ U(n)²`), the SDP cannot prove
  `β = 1.49`; more computation at larger `n` only re-measures the
  saturation. One scale alone is not a kill (finite-size effects);
  two scales with the tensor ratio are.

Relaxation tested (computational, `sdp.py`, needs cvxpy; not in `check.sh`): variables `B_t ≥ 0` over triple
types `t` (pattern-class counts), `B_t = #{triples of type t}/|C|`,
bad types `B_t = 0`, symmetry under permuting the three words and
symbol negation, marginal `Σ_{t: d(X,Y)=k} B_t = P_k` (`P_0 = |C|`
maximized), `B_{x=y=z} = 1`, and Gram PSD blocks: for each character
type `σ`, the matrix indexed by pair types of `(x,z)`, `(y,z)` with
entries `Σ_t B_t · K_σ(t)` is PSD, where `K_σ` is the character sum
`Σ_{a: type σ} ω^{a·(x−y)}` (real part imposed; complex PSD is
stronger). These blocks are necessary: they are Gram matrices of
`w_τ(a) = Σ_{x: pairtype(x,z)=τ} χ_a(x)` averaged over `z`.

Results so far: coarse blocks (index by distance only) give
`U(4) ≈ 22.93`, `U(6) ≈ 133.98` (rates `2.19`, `2.26`); refined
pair-type blocks give `U(4) ≈ 15.00` (rate `1.97`). All are far above
`1.49^n` (`4.93` at `n=4`, `10.94` at `n=6`) and above `1.5^n`.
The triple LP without PSD blocks is unbounded, and pair Krawtchouk
alone gives rate `3`: the PSD blocks are load-bearing but, at these
scales, nowhere near `β = 1.49`. This does **not** yet trigger the
two-scale kill (values are decreasing in rate with refinement, and
`n = 8, 10` refined runs are the second scale); it does kill any claim
that the current block set is close. Promotion would need new blocks
(e.g. full complex PSD, `x=y` marginal moment matrices, or
restriction-aware blocks spending the 14% separation) bringing
`U(n)^{1/n}` below `1.49` at some scale — a factor `> 3` at `n = 4`
in `U` itself. Lean `sdp_promotion_arithmetic` certifies the finite
arithmetic of the criterion: `15 > 1.49^4` in integers
(`15·100^4 > 149^4`), so the refined `n = 4` bound cannot promote.
