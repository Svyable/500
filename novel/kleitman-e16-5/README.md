# Kleitman s=5, n=5m+1: e(16,5) = 65116

**Verdict: THEOREM `e(16,5) = 65116`** (Lean, core-only, standard
axioms `propext, Classical.choice, Quot.sound`, zero sorry;
`CertFinal.lean` `KleitmanE165Cert.e16_5`). Candidate-novel: the
construction is Frankl–Kupavskii's `P(5,3,4)` ([arXiv:1607.06122v2](https://arxiv.org/abs/1607.06122v2), Definition 3); exact maximality
at `s=5, m=3` was open in the literature scan of Dec 22, 2026
(priority not established, specialist confirmation owed).

## Certificate

Shifted + upset compression (`CertDefs.lean` `compression_exists`),
then an exact LP-dual certificate on masks of popcount `<= 5`
(6885 masks, target `<= 6465`; popcount `>= 6` masks number 58651;
`6465 + 58651 = 65116`). Rows: mono shift/upset, upper, and shadow
rows (5 pairwise disjoint shadows componentwise `<=` triggers, so
all triggers in a shifted family would give 5 disjoint members).
`cert.json`: 6755 rows (238 monoShift, 3 monoUpset, 554 shadow,
5960 upper), `D = 10000`, RHS `64658518 < 64660000`, min coefficient
exactly `D`. Found by seeded cutting plane (`gen_cert.py`: pair
rows + sampled partition-shadow separation, float optimum
6465.817 < 6466); exactness is by `check_cert.py` (integer-only,
falsifiers: dropped row / overlapping shadows / empty shadow /
`D+1`, passes plain and `python3 -O`) and by kernel `decide +kernel`
in Lean (`CertValid.lean`, `CertCoeff0-15.lean` 4096-mask ranges,
packed data verified against `cert.json` by `pack_cert.py --check`).

## Setup

`e(n,s)` is the largest family of subsets of an `n`-set with no `s`
pairwise disjoint members. With `n = 5m+1` (Chi–Kupavskii–Sokolov–Wang,
arXiv:2612.09792 notation: `c = 1`, `ell = 4`), the candidate is

```
P = {E : |E| + |E ∩ L| ≥ m+1},  |L| = ell − 1 = 3
```

three marked points of weight 2, threshold `m+1`, total ground weight
`5m+4 < 5(m+1)`. The two-valued competitors are
`H^k = {E : k|E| + |E ∩ A_k| ≥ m(k+1)}`, `|A_k| = 5m−k−1`, total
weight `5m(k+1)−1`. The `s=4` analogue is now closed in general
(registered Dec 20, 2026, not ours); `s=5, m=3` is the first rung of
the next ladder, and `m ≥ 3` is open in general in the literature.

## Certified (Lean, core-only, `E16Five.lean`)

- `Wfam_no5_of_total_lt`: any weighted family with total ground
  weight `< 5t` has no 5 pairwise disjoint members.
- `Pfam5_no5`, `Hfam5_no5`: `P` and every `H^k` admissible, all `m`,
  via exact ground weights.
- Exact counts by kernel `decide` on a DP proved equal to the
  filtered family (`countGE_eq_filter_length`):

  | m | n | \|P\| | best \|H^k\|, k≤m | margin |
  |---|---|---|---|---|
  | 1 | 6 | 60 | 60 | 0 |
  | 2 | 11 | 2008 | 2008 | 0 |
  | 3 | 16 | **65116** | 65112 | **4** |
  | 4 | 21 | 2092585 | 2092512 | 73 |

  At `m=3` margin 4 is sharp (`H^0`, `H^1` attain it) and every
  extended two-valued competitor `k ≤ 14` is also ≥4 smaller.
- Boundary falsifier: four marked points give 65185 > 65116 but
  contain five explicit pairwise disjoint members
  (`{0,1},{2,3},{4,5,6,7},{8,9,10,11},{12,13,14,15}`), total weight
  `20 = 5t`. So `H` beats `P` exactly when the strict budget is
  violated — the falsifier the probe had to survive, and it does.

Independent audit `check_e16_5.py` (binomial sums + brute force
`m=1,2` + exact-rational LP arithmetic) passes under `python3 -O`.

## Historical LP/compression feasibility (superseded gap)

This is the earlier approach, retained for reproducibility. The shifted-upset
certificate described above resolves the upper bound at `n=16, s=5`; these
profile relaxations are not the current proof status.

Size-profile LP: with `x_r` the fraction of `r`-sets in `F`, averaging
over random partitions into 5 blocks `(4,3,3,3,3)`, `(4,4,4,2,2)`,
`(4,4,4,3,1)`, `(4,4,4,4,0)` gives `x_3 ≤ 3/4`, `x_2 ≤ 1/2`,
`x_1 ≤ 1/4`, `x_0 = 0`, hence

```
|F| ≤ tail(16,4) + 560·(3/4) + 120·(1/2) + 16·(1/4) = 65323,
```

gap **207** over `P`. The marked-orbit profile LP has the same optimum
65323 (fractional optimum `x_r = r/4` for `r<4`); integer profile
relaxation solved computationally at 65314 (gap 198, solver result,
not certified). So profile LP alone cannot close it: a certificate
must use shifted/upset structure. In omission terms `P` omits exactly
420 sets; the task is forcing ≥420 omissions in a shifted upset
extremizer. Force-out closures are large early (omitting `{0,1,2}`
forces 697 omissions, closing that branch; omitting a late triple
forces only 15), so a partition-query tree in the style of the
`e(13,4)` certificate is plausible but not yet sized. Next flip:
either that query tree with an exact checker, or trigger constraints
on the triple layer (the LP optimum wants 420 triples; `P` has 274)
that cut the 207 gap.

## Scope

`e(16,5)=65116` proved for arbitrary families (compression to
shifted upset, certificate bound, `P` attains). General `s=5, m>=4`
remains open; margins at `m=4,5` are +73, +1036 for `P` over `H`.

## Historical partition-packet spine (Dec 22, 2026)

Spine scan ranked by reflection -> exact packets -> pure-kernel
split: (1) e(16,5) partition packets, (2) trifference T(10)
split-flip packets (enumeration not yet packet-sized), (3) Ramsey
a=1,b=9 cubes (solver wall, not kernel), (4) Rota floor 42 (no
finite packet decomposition known).

Attacked (1): `(4,3,3,3,3)` packets (28,028,000; through a fixed
4-set 15,400; through a fixed triple 200,200) average to the packet
inequality `o4 + 13*o3 >= 1820` for omitted triples/4-sets.
`Spine.lean` (core-only, standard axioms) proves from that interface
plus layer interfaces `s1<=4`, `p2<=54` (classical r=2 matching
bound, named hypothesis) that omissions in layers 1-4 are >=218,
hence `|F|<=65318`: gap **207 -> 202**. Falsifier `o3=139,o4=0`
violates the packet inequality; `o3=140` saturates it.
`check_spine.py` independently recomputes counts/profile (plain and
`-O`). Residual wall exact: formalizing packet enumeration in Lean
(the averaging interface), and layer coupling for the remaining
202 — packet spine alone does not close e(16,5).

## Original Palomar package (22 Dec 2026 snapshot)

The main-tree nested package is historical. For any new intake, use the
corrected root-only snapshot [PR #579](https://github.com/Svyable/500/pull/579)
at `a725228bf3529097dfbf8abaf6d8816848e92a3f`, with full `Disj`/`No5`
comparison and [three-kernel mechanical preflight](https://github.com/Svyable/500/actions/runs/51828320504).
That mechanical receipt is not a registration or human-review claim.

`package/` preserves the original standalone package for
`KleitmanE165Cert.e16_5`: `Challenge.lean` (verbatim definitions/statement,
comparator `sorry`), generated `Solution.lean` (concatenation of the
certified modules, checked by `package/gen_solution.py --check`),
`formalization.yaml`, `comparator.json`, `verify.sh`. Label unchanged:
candidate-novel maximality, construction Frankl–Kupavskii's `P(5,3,4)`, priority
not established (specialist/OEIS owed). Duplicate re-scan 22 Dec 2026 found
no Palomar entry for `e(16,5)=65116` (nearest: PALOMAR-2026-12-20-000087,
the distinct `s=4` general-`k` result); method in `package/README.md`.
The Dec 22 duplicate check is historical; current registry status must be checked separately.
