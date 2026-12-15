# e(17,4) = 128888 — Erdős–Kleitman, m=4 case

**Statement (frozen).** `e(n,s)` is the maximum size of a family
`F ⊆ 2^[n]` with no `s` pairwise disjoint members. Claim:
`e(17,4) = 128888`. Here `n = 17 = 4·4 + 1` (`m = 4`, `s = 4`,
`c = 1`, `ℓ = 3`), beyond Kupavskii–Sokolov's `n ≤ 3s` range and
outside Chi–Kupavskii–Sokolov–Wang's large-`s` solution
(arXiv:2612.09792, Dec 6 2026). No prior source stating `e(17,4)`
was found in the Dec 15 2026 search; label is **candidate-novel**
pending a full priority audit. No Palomar/upstream submission.

**Construction (lower bound).** `P = {E ⊆ [17] : |E| + |E ∩ {0,1}| ≥ 5}`,
the `P(m,s,ℓ)` weighted family (`m=4, s=4, ℓ=3`). `|P| = 128888`
(layer counts `0,0,0,15,1015,6188,12376,19448,24310,24310,19448,
12376,6188,2380,680,136,17,1`). No 4-matching: weights
`w(0)=w(1)=2`, `w(i)=1` else give every member weight `≥5` and total
ground weight `19 < 20`. The `H^k` candidates have
`H^0=H^1=128768`, `H^2=128560`, `H^3=128352`, `H^4=128188`; `P` wins
by 120. The three-special-point analogue
`{|E| + |E ∩ {0,1,2}| ≥ 5}` has 129280 members but ground weight 20
and contains a 4-matching (explicit in `check_e17.py`) — exactly two
special points are forced. `P` is also the largest two-valued-weight
threshold family with weights in `{1,2,3,4}` (exact DP search,
Dec 15 2026).

**Upper bound (certificate).** Standard shifting: some extremal family
is shifted (compression, proved in Lean). Only masks of size `≤5` are
nontrivial: there are `9402` of them and `121670` masks of size `≥6`,
so it suffices to show at most `7218` small masks are present
(`7218 + 121670 = 128888`, and `P` attains `7218`).

Why size `≤5`, not `≤4`: at `n=13,14` the popcount-`≤4` LP closed
exactly, but at `n=17` it does not — its optimum is `1743` against a
target of `1030` (gap 713; pair rows alone give `1910`). The
large-mask tradeoff is essential: selecting extra small masks forces
missing size-5 masks. Including the popcount-5 layer closes the LP
exactly at `7218` (computational: cutting-plane separation over all
row kinds below, optimum attained at the `P` indicator; upward-closure
rows do not change the optimum and are not used).

`cert.json` is an exact integer LP-dual certificate (`D = 1000`,
9608 rows) proving that bound from valid inequalities for shifted
families:

| row kind | count | inequality | why valid |
|---|---|---|---|
| `mono_shift` | 2405 | `x_m ≤ x_{m'}` | `m'` is a one-step shift-down of `m` |
| `pair` | 299 | `x_A + x_B ≤ 1` | 3 disjoint sets componentwise `≤ A` avoid `B`; with `B` they would be a 4-matching |
| `pair22` | 269 | `x_A + x_B ≤ 1` | 2 disjoint shadows of `A` and 2 of `B`, pairwise disjoint |
| `triple` | 325 | `x_A + x_B + x_C ≤ 2` | 2 disjoint sets componentwise `≤ A` avoid disjoint `B, C` |
| `quad` | 117 | sum of 4 disjoint `≤ 3` | definition |
| `zero` | 711 | `x_A ≤ 0` | `a_j ≥ 4j+3` for all `j`: 4 disjoint shadows of `A` |
| `upper` | 5482 | `x_m ≤ 1` | trivial |

Weighted sum: every small mask gets coefficient `≥ D`, total RHS
`7218676 < 7219·D`, hence small count `≤ 7218`.

**Verification.** `python3 check_e17.py` and `python3 -O check_e17.py`
re-derive every row's validity (witness construction included),
coefficients, RHS, construction size/weight, `H^k` neighbour sizes,
and reject mutated certificates (falsifiers). `pack_cert.py` (also
under `-O`) re-derives witness shift paths and checks the packed
Lean literals match `cert.json`. Exact integer arithmetic throughout;
the float LP that found the dual is not part of the proof.

**Label.** Candidate-novel exact value, computational certificate +
standard shifting. Lean (split `E17Defs/E17Valid*/E17Coeff*/E17Count*/E17Rhs/E17Main.lean`, core only) **unconditional**:
`shifted_bound` (every shifted no-4-matching family `≤ 128888`),
construction `P_length`/`P_no4`, and `compression_exists`
((i,j)-compression + weight strong induction: every no-4-matching
family has a shifted one of the same size) compose to
`E17.e17 : e(17,4) = 128888`. Zero sorry/admit/native_decide,
standard axioms only. Proof structure cloned from
`novel/e14-4-kleitman/E14.lean`; certificate/constants re-derived
and kernel-checked here (clone inherits plan, not status).  The 49
kernel `decide` chunk checks (16 valid-row groups, 16 coefficient
chunks, 16 count chunks, 1 RHS) are split across files, each built in
its own Lean process (`E17Defs` first, then the check files with
`LEAN_PATH=.`, then `E17Main`), because one process accumulates
kernel-check memory across all chunks and exhausts it.
