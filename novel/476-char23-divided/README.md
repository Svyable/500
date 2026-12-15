# Atlas 476 rank six, char 2/3: divided forms, squared sum, Lin audit

**Verdict: EXACT WALL (not solved).** No proof and no falsifier for
dimension six in characteristic two or three, and nothing here touches
arbitrary rank-six matroids. This lane (i) corrects the
characteristic-two formally divided form in the prior lane — it is a
directed `5`-cycle sum `C5`, not a hafnian; (ii) introduces the squared
placement sum `S(a)` as a second sufficient test in characteristic
three, independent of the six-mark form `E(a)`, and proves it is not
determined by the marked projections; (iii) audits the Lin
rainbow-lattice CLAIM and formalises why saturation plus repeated
decomposition at large multiplicity does not descend to multiplicity
one. No priority claim; no Palomar/upstream submission.

Prior state (unchanged): char-5 vector case certified (PR #21),
unrestricted vector case away from char 2,3, flag-adapted bases over
any field, char-3 six-mark value `E(a) = 2D(a) + C(a)` pinned with
`E(a) = q(T_a) = tr(T_a^4) + (tr T_a^2)^2` (mub-sextuple PR #2). The
flip remains: some label with `E(a) ≠ 0` for arbitrary char-3 bases,
or bases with `E(a) = 0` for all `46656` labels.

## Correction: the char-2 divided form is `C5`, not a hafnian

The complete six-mark coefficient table by cycle type (recomputed by
the board DP in `check.cpp`, mark operators `E_{i,σ(i)}`):

| cycle type | coeff | coeff/64 | mod 3 |
|---|---:|---:|---:|
| 1^6 | 1536 | 24 | 0 |
| 2·1^4 | 1536 | 24 | 0 |
| 3·1^3 | 0 | 0 | 0 |
| 2^2·1^2 | −1024 | −16 | 2 |
| 4·1^2 | 256 | 4 | 1 |
| 3·2·1 | −1152 | −18 | 0 |
| 5·1 | 576 | **9** | 0 |
| 2^3 | 6144 | 96 | 0 |
| 4·2 | 768 | 12 | 0 |
| 3^2 | 5376 | 84 | 0 |
| 6 | −384 | −6 | 0 |

The gcd of the complete table is **64**, not 128. The earlier
eight-representative list in `novel/476-char23-t10` omitted the types
`5+1`, `4+2`, `3+2+1`; its gcd 128 is the gcd of that sublist only
(checker negative control). After dividing by 64 the only odd
coefficient is the `5+1` coefficient `9`. Hence the formally divided
characteristic-two form is

    C5(a) = Σ_{σ of type 5+1} ∏_i M_{i,σ(i)}   (mod 2),
    M_{ij} = φ_j(v_i)  for the marked vectors,

a directed `5`-cycle sum (144 terms). It is **not** a hafnian of pair
products: the `2^3` (perfect-matching) coefficient divided by 64 is
`96`, even. It is also not a `6`-cycle sum: `−384/64 = −6`, even. The
prior lane's README, `Char23.lean` and checker are corrected in this
PR. The five-mark table is likewise completed (the `3+2` coefficient
is `6144`; gcd remains `1536`).

What is proved about `C5` here:

- **Lean (PURE core):** `C5` defined for an abstract transition
  matrix; an explicit matrix with `C5` odd; `C5` even for every
  symmetric transition matrix (pairing `σ ↔ σ⁻¹`, no `5+1`
  permutation is an involution). In particular identical bases, whose
  transition matrix `M_{ij} = δ_{a_i,a_j}` is symmetric, give
  `C5(a) = 0` for every label choice — `C5` cannot be witnessed at
  the identical/flag point, unlike `E(a)` in char 3.
- **Computational:** `C5(a) ≠ 0` for 17668–20160 of 46656 labels on
  random `F_2` bases (checker, deterministic RNG); `0` for identical
  bases. Marginals vanish formally: `G5(D_0,…,D_5)` with one argument
  `I` groups in fours (inserting the identity into a directed
  `5`-cycle) and `tr I = 6 = 0` in char 2, so no marginal argument
  forces `C5` to vanish identically, and none forces it to be nonzero.
- **Exact wall (char 2):** realise the division by 64 as a placement
  sum — i.e. a signed placement sum equal to `C5(a)` up to a unit —
  or prove `C5(a) ≠ 0` for some label for arbitrary char-2 bases and
  realise it, or exhibit bases with `C5(a) = 0` for all labels (which
  would kill this test, not Rota). Every diagonal-mark placement sum
  itself is `0` mod 2 (all coefficients even), for arbitrary mark
  operators, so the realisation must leave the diagonal-mark family.

## Char 3: the squared placement sum `S(a)` as a second test

For marks `a = (a_0,…,a_5)` let

    S(a) = Σ_{π : π_i(i) = a_i} sign(π) · D(π)^2,

where `π = (π_0,…,π_5)` ranges over placements (row permutations),
`D(π) = ∏_j det(column j)`, and `sign(π) = ∏_i sign(π_i)`. If
`S(a) ≠ 0` in characteristic three, some placement respecting the
marks has `D(π) ≠ 0`: a transversal decomposition exists (abstract
lemma in Lean: a nonzero signed sum of squares has a nonzero term).
This test is genuinely outside the diagonal-mark family: in char 3
the cubed sum is Frobenius-trivial (`Σ sign(π)D(π)^3 = (Σ sign(π)
D(π))^3 = 0`), but the squared sum is not. (In char 2 the squared
sum is the Frobenius-trivial one and is identically `0`; the cubed
sum is the nontrivial power there, and its identical-bases values at
the patterns tested are all even — no char-2 test is claimed.)

- **Identical bases (computational, Latin-square DP):**
  `S(0,0,1,1,2,3) = −4096 ≡ 2 (mod 3)`, nonzero. Negative controls:
  `S(0,0,0,0,0,0) = −276480` and `S(0,1,2,3,4,5) = −1536`, both
  divisible by 3. So `S` is not identically zero mod 3, and the
  pattern that witnesses `E(a) = 2` also witnesses `S(a) ≠ 0`.
- **`S` is not determined by the marked projections (computational,
  exact):** in dimension four, two explicit configurations with the
  same marked projections — same transition matrix `M ≡ 1` — have
  normalised squared sums `21/2` and `108/5` (checker). The remaining
  basis vectors enter `S` essentially: unlike `E(a)`, which factors
  through the rank-one projections `P_i = v_iφ_i` because
  `∧^5 V ≅ V^*`, the squared sum sees the wedge of the squares
  `v_{i,a} ⊗ v_{i,a}` in `∧^6(V⊗V)`, which the marked projection
  does not determine. Any proof through `S` must therefore use the
  full transition matrices, not only `M(a)`.
- **Structured search for an `E(a)` falsifier (computational):**
  nonzero-label counts for `E(a)` over `F_3`: identical and
  flag-adapted bases exactly `16200` (the known minimum), random
  bases `30429–30813`, tensor-product (`2×3`) bases `29598–30702`,
  orbit bases `30606–30705`. No structured family approaches an
  all-zero falsifier; the identical/flag count `16200` remains the
  floor in every family tested. This is evidence, not proof.
- **Exact wall (char 3):** prove some label has `E(a) ≠ 0` (prior
  flip), or some label has `S(a) ≠ 0`, for arbitrary char-3 bases —
  or exhibit bases killing both tests for all labels. A falsifier
  must now kill two independent sufficient tests, one factoring
  through marked projections and one through full bases.

## Audit: Lin rainbow-lattice CLAIM (not ours)

Yan-cheng Lin, *The lattice of rainbow bases in a matroid and a
polynomial bound for repeated decompositions*, Hexagon 2612.01759
(13 Dec 2026; aiXiv 2612.04535). **Label: CLAIM, not ours, unrefereed,
no replay.** It claims: for a rank-`n` matroid whose ground set is
partitioned into `n` bases (colours), the lattice generated by
rainbow-basis incidence vectors is exactly the colour-sum /
component-rank equations (hence saturated, containing `1_E`), and for
every `k ≥ 2n^5` the multiset of `k` copies of each element partitions
into `kn` rainbow bases. At rank six the threshold is
`k ≥ 2·6^5 = 15552`.

Audit of the argument as written (architecture level, not a replay):
the exchange-graph lemma (contraction preserving the surplus
`δ = r(P)+r(Q)−s ≥ 1`), the cell-table lemma (regular bipartite
matching plus greedy independent choice in spanning cells), the
lattice description (within-cell differences from exchange paths,
rectangular moves modulo the kernel), and the reserve-and-round
argument (reserve `n^2` copies of each tree-edge exchange pair, slack
`k(nr(A)−|A|) − nT ≥ k − 2n^5 ≥ 0` off the tight face, Carathéodory
rounding with error `d ≤ n^2` corrected through the reserve) all
check out at the level of the written steps; no gap was found in this
audit. That does not certify the CLAIM.

What it does **not** give, even if true: Rota at multiplicity one.
Saturation says `1_E` is an *integer* combination of rainbow
incidence vectors, with negative coefficients allowed; the repeated
decomposition is at `k ≥ 15552`, and the reserve argument needs the
reserve copies to exist, which fails at `k = 1` (the manuscript says
so itself). The abstract core is formalised in Lean: the semigroup
generated by `2` and `3` contains every `k ≥ 2`, its group is `ℤ`
(saturated, containing `1 = 3 − 2`), yet `1` is not in the semigroup.
So saturation plus eventual repeated decomposition cannot by itself
imply a decomposition at `k = 1`; the missing step is a descent /
rounding argument at multiplicity one, which for rank six is the
conjecture itself. No part of the CLAIM is copied or relied on here.

## Scope and replay

Labels: **PURE** Lean core (`Divided.lean`, core-only, Lean 4.36.0,
`-DwarningAsError`, zero sorry/admit/native_decide, axioms ⊆
`{propext, Quot.sound}`); **computational** (`check.cpp` board/Latin
DPs and structured counts; `check.py` exact arithmetic, both
`python3` and `python3 -O`); **written** (the `C5` marginal grouping,
the `S(a)` discussion, the Lin audit); **CLAIM** (Lin, not ours).
Vector case only; arbitrary rank-six matroids (3-connected,
non-paving, non-regular; binary/ternary representable) remain open
and untouched. No priority claim.

```bash
bash check.sh   # Lean exit 0 + axiom audit + C++ checker + python both modes
```
