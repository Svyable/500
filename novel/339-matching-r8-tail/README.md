# Atlas 339 · Erdős matching r=8, n=25, k=3 — full dual certificate at 591261

**Verdict: base case certified computationally + written reduction;
not Lean end-to-end, not Palomar-ready.**
`cert_full.bin.gz` is an exact integer dual certificate for the full
pair-inequality LP at `(r,n,k)=(8,25,3)` with scaled bound

```
D = 2048,  B = R(w) + Σ_{e non-threshold} max(0, D − A_e(w))
         = 1210903022,   B/D = 591261.241211 < 591262,
```

1,915,570 weighted rows (1,197,723 shift / 670,303 canonical pair /
47,544 matching). By the certificate lemma (Bence-Muk,
arXiv:2612.17085 Lemma 4.3) plus shifting and validity of the
shift/threshold/matching/pair inequalities (Lemmas 2.2, 4.1, 4.2
there; proof sketches below), every family of 8-sets in `[25]` with no
three pairwise disjoint members has size `≤ 591261`. The 2-star
attains `591261`, so `f(25;8,3) = 591261` modulo those written lemmas
and the exact checker `check_full.cpp`. Shifting is now formalized in
Lean for general `r` (`Verifier.lean`, `gshifted_maximizer`; see
"General-r shifted maximizer" below), as are row validity and the
certificate-lemma implication; the numeric certificate evaluation in
the kernel is **not** formalized here. No Palomar/upstream submission
is made or claimed ready (publication gate: full unconditional Lean
treatment required).

Also included: the first-five-coordinate pattern certificate
(`cert_H5.json.gz`, optimum exactly `591261`, D=32), which preceded
the full certificate and shows no beating witness is
first-five-coordinate-measurable. Rank-7 novelty is out: Bence-Muk
Remark 6.1 claims r=7 with certificates not formalized in Lean; r=8 at
`n=3r+1=25` is the next base case, and Question 6.2 there asks whether
the pair-inequality LP is exactly tight for every r. This certificate
answers the integer-bound form at r=8: the LP dual bound is
`< 591262` (fractional optimum itself is not certified to equal
`591261`; the bound proved is `591261.241211`).

## Exact statement

`f(n;r,3)` = largest family in `C([n],r)` with no three pairwise
disjoint members. At `(r,n)=(8,25)`:

```
clique:  C(23,8)            = 490314
2-star:  C(25,8) - C(23,8)  = 591261   (all 8-sets meeting a fixed 2-set)
```

Both have matching number ≤ 2, so `f(25;8,3) ≥ 591261`. By the link
recursion in arXiv:2612.17085 (Lemma 3.1) plus the r=7 base case,
`f(25;8,3) ≤ 591261` would give the r=8, k=3 Erdős matching theorem
for all `n ≥ 25`; that implication and the r=7 certificate are
written/prior-art, not formalized or rechecked here.

## Reduction (written, following arXiv:2612.17085 §2–4)

By shifting (Lean, general `r`: `gshifted_maximizer` below), take `F`
left-shifted with no 3-matching and the same size; write
`x_e = 1[e∈F]`, `τ=(2,5,8,11,14,17,20,23)`. Valid inequalities:

- (S) `x_u − x_v ≤ 0` whenever `u ≥ v` componentwise (down-set);
- (T) `x_e = 0` whenever `e ≥ τ` (else the three residue-class sets
  `(i,i+3,…,i+21)`, i=0,1,2, would lie in F);
- (M) `x_a+x_b+x_c ≤ 2` for pairwise disjoint `a,b,c`;
- (P) `x_e + x_c ≤ 1` whenever `e` dominates two disjoint 8-sets
  `a,b` both avoiding `c` (else `a,b,c ∈ F`). For each `c`, with
  complement `s_0<s_1<…`, this holds iff `e ≥ β(c)=(s_1,s_3,…,s_15)`
  (Lemma 4.2), so canonical rows `x_{β(c)}+x_c ≤ 1` suffice given (S).

Certificate lemma: for nonnegative integer weights `w` on (S)/(P)/(M)
rows, `A_e` the weighted coefficient of `x_e`, `R` the weighted
right-hand side sum, and any `D>0`,

```
D|F| ≤ R + Σ_{e not ≥ τ} max(0, D − A_e).
```

(Expand `D Σx_e = Σ A_e x_e + Σ (D−A_e)x_e`; first sum `≤ R` by row
validity, second termwise `≤ max(0,D−A_e)`, threshold terms vanish.)
Hence `B < D·591262` forces `|F| ≤ 591261`.

## Full certificate and checker

Variables: 961,400 non-threshold 8-subsets of `[25]`, lexicographic.
Rows in `cert_full.bin.gz` (31,029,536 bytes raw, 8,182,278 gz):

- S: `(lo, k, weight)`, row `x_hi − x_lo ≤ 0`, `hi` = `lo` with
  coordinate `k` incremented; checker validates `hi` increasing and
  non-threshold.
- P: `(c, weight)`, row `x_c + x_{β(c)} ≤ 1`; checker recomputes
  `β(c)` and validates it non-threshold.
- M: `(a,b,c,weight)`, row `x_a+x_b+x_c ≤ 2`; checker validates
  pairwise disjointness.

`check_full.cpp` (exact int64, no solver) recomputes
`R=955159593`, `slack=255743429`, `B=1210903022`, verifies the header
and `B < 2048·591262` (margin 1,554 scaled units). Falsifiers in
`check.sh`: bound `591261` rejected, truncated certificate rejected,
corrupt magic rejected. Run `bash check.sh` (Lean audit + H=5 pattern
checker `python3 -O` and plain + full checker).

## How the certificate was found (generator, heuristic only)

Scripts in this directory, scratch dir `$R8_SCRATCH` (default
`/tmp/r8-scratch`, needs ~1 GB):

1. `build_full.cpp`: full S+P model — 961,400 vars, 5,191,560 shift
   cover rows, 841,098 canonical pair rows.
2. `full_pdlp.py pdlp` (HiGHS PDLP via highspy): (S)+(P) optimum
   `641233`. Matching rows are load-bearing.
3. `sep_full.cpp 60000 1`: 60,000 violated matching partition cuts
   (partitions of `[24]`, 0/1 separated, random sampling + swap
   hill-climbing; all sum `3` at the (S)+(P) optimum).
4. `full_pdlp.py pdlp` with cuts: optimum `591261`, primal = 2-star.
   PDLP dual is diffuse (5.63M nonzero rows); naive rounding is far
   from certifying.
5. `coord.cpp 2048 10`: coordinate descent on the exact integer dual
   bound `B(w)` starting from the rounded PDLP dual: bound
   `591271.66 → 591261.241211 < 591262` in one pass. (At D=256/1024
   coordinate descent stalls at excess `9.80`/`1.005` — exact wall
   for small denominators with this dual.)
6. `diamond.cpp`: diamond cycle cancellation on the shift flow
   (push flow between the two branches of each coordinate diamond;
   preserves divergence, hence `B`, exactly): shift rows
   `4,106,178 → 1,197,723` nonzero.
7. `encode_cert.py`: writes `cert_full.bin.gz`.

The checker is authoritative; no trust in PDLP/coordinate descent is
needed. H=6/H=7 pattern LPs were not needed once the full dual
closed; for scale, H=6 (S)+(P) optimum is `630578` and its pattern
dual bound by the same method is `591261.07` at D=1024
(computational, not certified here).

## First-five-coordinate pattern certificate (H=5)

Patterns `x_e = f(e_0,…,e_4)`, counts `cnt(p)=C(24−p_4,3)`, rows
(S)/(P)/(M) aggregated by heads plus threshold-head (T) `f(p)=0` for
`p ≥ (2,5,8,11,14)`, `0≤f≤1`: optimum exactly `591261`.
`cert_H5.json.gz`: 11,942 dual rows (11,481 S / 157 P / 304 M), D=32,
exact bound `18920352/32 = 591261`, witness-carrying rows, checked by
`check.py` with 8 falsifiers rejected. Generator reductions:
threshold-head elimination (26,334 → 14,630 vars), minimal canonical
pairs (30,865 → 168), matching separation over partitions of `[15]`.
(S)+(P) alone: `624337`. This extends PR #15 (H=3, D=2) and PR #26
(H=4, D=8; stacked, not on main).

## Lean core

`Tail.lean` (core Lean v4.36.0, exit 0, `-DwarningAsError`, axioms ⊆
{propext, Classical.choice, Quot.sound}, zero sorry): milestone
arithmetic, pattern counts, abstract scaled dual-bound step, scaled
full bound `2048·591261 < 1210903022 < 2048·591262`, and the
certificate-lemma conclusion. Numeric rows are checked
computationally, not by Lean.

`Verifier.lean` (same toolchain/gates, exact integers, no
`native_decide`) formalizes the checker soundness implication end to
end for a left-shifted family `F` of 8-sets in `[25]` with no
3-matching: (S) shift-row validity `x_hi ≤ x_lo`, (T) threshold
`x_e = 0` for `e ≥ τ=(2,5,8,…,23)` via the three residue-class sets,
(P) pair-row validity `x_c + x_β ≤ 1` from an explicit witness
`α ≤ β` with `α,β,c` pairwise disjoint (the data `α(c),β(c)` supply),
(M) matching-row validity `x_a+x_b+x_c ≤ 2`, the exact-integer
certificate lemma `D·Σ_{e∈E} x_e ≤ R(w) + Σ_{e∈E} max(0, D−A_e(w))`
for any weighted row list supported in a duplicate-free edge list
`E`, and `checker_bound`: a verified bound `< D·591262` (`D>0`)
forces `Σ_{e∈E} x_e ≤ 591261`. Controls: concrete canonical pair row
for `c=(0,2,…,14)` valid by `decide`, the same row with `β=c`
invalid (falsifier), `τ` threshold-forbidden boundary, 2-star
no-3-matching. `check.sh` audits both Lean files' axioms.

`Verifier.lean` additionally discharges the enumeration residual
input below, and certifies the diamond/star compression mechanism. (i) Canonical `β(c)` witness: `compList c` is the checker's
complement scan (filter of `range 25`), `compSeq c hc` its enumeration
— length 17, strictly increasing, disjoint from `c`, and covering
`[25]` are all proved (`compList_length`, `compSeq_strict`,
`compSeq_apart`, `compSeq_coverage`) — and
`canonical_pair_validRow_comp` / `canonical_pair_valid_comp` prove the
pair row `x_c + x_{β(c)} ≤ 1` with `β(c)=betaOf (compSeq c hc)`,
`α(c)=alphaOf (compSeq c hc)` for **every** valid `c`, unconditionally;
`pair_row_of_comp_support` packages it for `certificate_lemma`, leaving
only support `β(c) ∈ E`. (ii) Concrete enumeration completeness:
`combos k lo` generates increasing `k`-lists in `[lo,25)`
(`mem_combos`, `combos_nodup`); `allEdges`/`eEdges` are the concrete
valid / valid-non-threshold edge lists with
`mem_allEdges_iff : e ∈ allEdges ↔ Valid e`,
`mem_eEdges_iff : e ∈ eEdges ↔ Valid e ∧ NonThreshold e`, both
duplicate-free, so `family_bound_concrete` carries **no** completeness
hypothesis and pair-row support is exactly two non-thresholdness
facts (`pair_row_support_eEdges`). `check_enum.py` independently
mirrors the generator against `itertools.combinations`:
`|allEdges|=1,081,575=C(25,8)`, `|eEdges|=961,400` (the checker
variable count), threshold `120,175`, `τ ∈ All∖E` boundary,
non-increasing falsifiers. (iii) Mechanism bridge (Sidon-star /
signed-cancellation shape, exact promotion test): shift-path
telescoping `acoef_shiftPath` and diamond rerouting
`diamond_bound_invariant` — rerouting unit shift flow around a
coordinate diamond preserves `Acoef`/`Rhs`/`B` exactly, the Lean
soundness of `diamond.cpp` cycle cancellation
(`4,106,178 → 1,197,723` shift rows, `B` unchanged); pair-star
aggregation `pair_star` (many pair conflicts sharing one `β` sum to
`Σx_c + |cs|·x_β ≤ |cs|`). Promotion verdict: both already lie in the
(S)/(P) cone, so they are certified as exact certificate
compression/evaluation mechanism and **falsified** as LP-bound
strengthening — no new bound is claimed from them. `check_mech.py`
mirrors diamond/telescoping/star with broken-chain falsifiers.
(iv) Enumeration bridge (abstract form):
`sum_E_eq_sum_All` / `family_bound_of_complete` — for duplicate-free
`All` containing every valid edge and duplicate-free `E ⊆ All`
containing every valid non-threshold edge, `Σ_{e∈E} x_e =
Σ_{e∈All} x_e = |F|` (threshold terms vanish), so a verified bound
gives `|F| ≤ 591261` directly; the count 961,400 is needed only to
evaluate the certificate, not for the implication. Controls:
`ctrl_compSeq_beta` (complement enumeration of `c=(0,2,…,14)` produces
exactly the concrete `α,β`), `ctrl_canonical_invalid` (falsifier:
`s` meeting `c` breaks the row), `ctrl_alpha_lt_beta` (boundary:
`α(c) < β(c)` strictly, all `c`); `check_beta.py` mirrors
compSeq/α/β independently in both `python3 -O` and plain modes
(ctrl exact, `β(ctrlC) ≥ τ` boundary — valid row, unsupported in `E` —
falsifier rejected, 1,085 stride-sampled `c`).

## General-r shifted maximizer (slate lane 2)

**Spec.** For every `r n`, every family `F` of valid `r`-edges in
`[n]` with no three pairwise disjoint members, and every
duplicate-free list `E` containing exactly the valid edges, there is
a left-shifted (componentwise down-set) family `G`, still with no
three pairwise disjoint members, with `gsize E G = gsize E F`
(`gshifted_maximizer`). Mechanism form: a bound `B` for shifted
families bounds all families (`gbound_of_shifted_bound`), in
particular at `n = 3r+1` for every `r`
(`gmatching_bound_general_r`) — the pattern-LP/certificate work per
`r` only ever has to bound shifted families. At `(8,25)`:
`shifted_maximizer_r8` and `family_bound_concrete_unshifted`, which
drops the shifted hypothesis from the final assembly entirely.

**Proof shape (no `r`-specific splits anywhere).** Only adjacent
compression `S_{i,i+1}`: `τ_i` swaps `i ↔ i+1` on one-sided edges
(pointwise on enumerations, an involution, validity-preserving
because adjacency cannot collide with a neighbour); `S_i(F)` moves
upper-only members down. Lean: `gcompress_noThree` (classical
argument — a moved member forces an explicit triple in `F`, at most
one other member contains `i+1`), `gcompress_size` (pair identity
summed over the involution), `gcompress_potential_lt` (coordinate-sum
potential drops by the moved pairs), and
`gexists_nontrivial_of_not_shifted` (walk from `a ∈ F` to `b ≤ a`
decreasing the first deficient coordinate; minimality keeps the step
adjacent). Iteration is induction on the potential. This is the
classical shifting argument (Erdős–Ko–Rado shifting; matching use
cf. Bence–Muk §2) formalized uniformly in `r` — **no novelty claimed**
for the mathematics; `r=7` priority remains Bence–Muk's. The lane's
kill criterion (maximizer argument needs `r`-specific splits) did
not trigger: there are none.

**Controls.** Lean: `τ_i`-fixed boundary edges (both/neither of
`i,i+1` present), and the falsifier family `{(5,6),(2,5),(3,6)}` —
no 3-matching, but the arbitrary componentwise swap `(5,6)→(0,1)`
creates one (`ctrl_arbitrary_swap_creates_matching`), while adjacent
compression preserves the property (`ctrl_gcompress_preserves`).
`check_shift.py` mirrors the mechanism independently (`python3 -O`
and plain): exhaustive over all `2^15` families of 2-edges in `[6]`
(`n=3r`; 7,945 no-3-matching families, adjacent = direct shifted),
seeded random families at `(3,10)`, `(4,13)`, `(8,25)`, the falsifier
above, and the `r=8` 2-star (`|F|=591261`, shifted).

## Residual

- Remaining Lean wall (Palomar/publication gate): exactly the two
  hypotheses of `family_bound_stored_unshifted`, the composition
  theorem chaining the general-`r` shifted maximizer, concrete
  enumeration, and the stored-certificate-format verifier
  (`StoredRow`/`StoredOK`/`StoredRow.translate`: pair rows store only
  `c`, `α(c)/β(c)` recomputed and validity discharged in Lean).
  For an arbitrary unshifted no-3-matching `F`, stored rows each
  `StoredOK` plus translated bound `B < D·591262` give `|F| ≤ 591261`
  in Lean. Remaining: (i) `StoredOK` for the actual 1,915,570 stored
  rows (1,197,723 shift endpoints/`lo ≤ hi`, 670,303 pair
  non-thresholdness facts for `c` and `β(c)`, 47,544 matching
  apartness/support), and (ii) import + kernel evaluation of the
  translated bound `B=1210903022 < 2048·591262` over the concrete
  961,400-variable `eEdges` (naive `961400×1915570 =
  1,841,628,998,000` coefficient ops; sparse form touches 3,878,684
  stored terms + 961,400 slack terms). Sparse-fold soundness is now
  proved in Lean (`sparseFun_eq_denseA`, `acoef_eq_denseA`,
  `boundExpr_eq_sparseBoundExpr`, `sparse_touches_le`,
  `ctrl_sparse_census` in `Verifier.lean`; `check_sparse_fold.py`
  mirror with duplicate-support falsifier + sign-flip mutation
  control): the computable point-update fold of each row's ≤3 terms
  (`rowTerms`, multiplicity included) equals dense `Acoef`/`boundExpr`
  exactly. Implication/core only — evaluating the folded closure at
  961,400 points still traverses the update chain, so (i)/(ii) above
  remain the wall; next flip is an indexed/chunked evaluation format
  (sort terms by `eEdges` index, linear sweep, per-chunk certificates)
  or a `StoredOK` chunk importer. **Chunk importer probe landed**
  (this PR): boolean `storedOKB`/`packedRowOKB` digit-tuple checks
  with soundness `storedOK_of_packedRowOKB` / `storedOK_chunk` to
  the exact `StoredOK` hypothesis, plus `slackBound_append` for
  chunkwise `B`; a stratified 3,000-row chunk of the actual
  certificate (shift 1,876 / pair 1,050 / matching 74, stride sample
  regenerated + provenance-checked by `pack_storedok_probe.py`)
  passes kernel `decide +kernel`, hence `StoredOK` for those 3,000
  decoded rows, with partial RHS 1,559,302 and 6,074 sparse touches
  (`storedOKProbeChunk_census`). Measured locally (Lean v4.36.0):
  full `Verifier.lean` 37 s vs 9 s core without chunk, i.e. ~28 s
  per 3,000 rows (chunk literal parse/elab ~13 s, kernel decide
  ~12 s, census/controls rest); kind profile per 1,000 rows over
  core: shift ~8 s, pair ~16 s, matching ~39 s at the pre-optimization
  check form. Extrapolated full discharge: 639 chunks of 3,000,
  ~5 h single-thread kernel+parse, embarrassingly parallel across
  chunk files/CI jobs — feasible, not yet done. Single-Nat row
  packing (Kleitman #207 style) was then probed and **killed**:
  mixed-radix encode/decode + soundness landed
  (`decodeSingleNat_encodePackedRow`, `storedOK_singleNat_chunk`,
  same 3,000 rows pass `storedOKProbeChunkSingle_ok`, census
  identical, mutated/zero-weight/kind-wrap/edge-wrap controls
  reject), but literal text grows 94,163 → 114,018 chars (+21%;
  digits 76,163 → 111,018, max 40-digit rows) because base-25
  edges are sparse in the tuple form, and the single-Nat section
  adds ~43 s wall locally (full file 60 s → 103 s, same machine,
  sequential) for kernel div/mod decode of the same rows. Tuple
  chunks + parallel CI remain the discharge route;
  `pack_single_nat_probe.py` reproduces the size audit.
  **Batch 1 tuple chunks generated** (`storedok-chunks/`,
  `pack_storedok_chunks.py`, manifest with per-chunk SHA-256):
  canonical certificate order (shift, then pair, then matching rows)
  partitioned into 639 chunks of 3,000 (final 1,570); batch 1 is
  stratified by kind — shift chunks 0-7, mixed shift/pair boundary
  399, pair 400-407, mixed pair/matching boundary 622, matching
  623-630, final partial 638 — 27 chunks, 79,570 rows
  (shift 24,723 / pair 28,303 / matching 26,544; partial RHS
  247,256,731; 185,684 sparse touches). Each chunk file imports
  `Verifier`, kernel-`decide +kernel` discharges `packedRowOKB` for
  every row (hence `StoredOK` by `storedOK_chunk`), proves its exact
  length/RHS/touches census, and carries a mutated-head falsifier;
  `.github/workflows/matching-r8-storedok-chunks.yml` runs the 27
  chunks as a parallel CI matrix plus a provenance job regenerating
  literals/manifest from `cert_full.bin.gz` (mutated-row, wrong-start,
  threshold-`β` controls reject). Remaining after batch 1: 612
  chunks, 1,836,000 rows, plus kernel evaluation of `B` — batch 1
  discharges those 79,570 rows only, no closure claim. **Batch 2**
  (chunks 8-115, the next contiguous shift block): 108 chunks,
  324,000 rows, same per-chunk kernel `decide +kernel` + census +
  mutated-head falsifier; the CI matrix kernel-checks batch 2 while
  provenance regenerates all discharged literals/manifest.
  Cumulative after batch 2: 135 chunks, 403,570 rows discharged;
  remaining 504 chunks, 1,512,000 rows, plus kernel evaluation of
  `B` — still no closure claim. **Batch 3** (chunks 116-223, next
  shift block): 108 chunks, 324,000 rows, same kernel/census/
  falsifier discipline; cumulative 243 chunks, 727,570 rows;
  remaining 396 chunks, 1,188,000 rows. **B-evaluation probe**
  (`b_eval_probe.py`, computational exact): sparse-touch aggregation
  (3,878,684 touches over 961,400 edges, 308 untouched) recomputes
  `Rhs = 955,159,593`, positive part `255,743,429`,
  `B = 1,210,903,022`; design shards the Acoef array into 321
  contiguous 3,000-edge shards, Nat-biased (`A+30000`, contribution
  `32048-a` truncated subtraction; Int literals elaborated too
  slowly). Shard 0 (`b-eval/BEvalShard0000.lean`) kernel-checks its
  positive-part sum 4,041,831 with no axioms. Wall exact: the
  Acoef-assembly bridge (aggregated touches = `Acoef rows e`) plus
  Rhs census assembly are not proved, so `B` is not Lean-closed.
  Controls: `B = D·591262` boundary rejects
  (`ctrl_stored_boundary`), dropped row raises bound 0→2
  (`ctrl_dropped_row`), `β(ctrlC) ≥ τ` pair row rejected by
  `StoredOK` (`ctrl_stored_pair_threshold_rejected`);
  `check_compose.py` mirrors all three plus the census. The numeric
  certificate evaluation remains computational — `f(25;8,3) ≤ 591261`
  is not Lean end-to-end. Also independent replay of the r=7 certificate +
  link recursion for `n>25`.
- Fractional LP optimum exactly `591261` (Question 6.2 at r=8) is not
  certified; only dual bound `591261.241211 < 591262`.
- Certificate sparsification below 1.92M rows (basic dual support
  ≤961,400 exists in principle; shift-flow cycle cancellation beyond
  diamonds and pair-row domination transfer are the named routes).
