# Atlas #399/#378 — other-basin 32-set with B=2, radius-eight exclusion

**Verdict: EXACT WALL, not a solution.** `T(10)` remains in `[31, 40]`;
no rate claim. What is new here is a far-from-seed near-code and an exact
exclusion of its whole deletion-radius-eight neighborhood:

* a 32-word length-ten set `code32` with exactly **two bad triples**
  (no rainbow coordinate), pairwise disjoint, meeting the certified
  31-word seed in **exactly five words**;
* **no 32-word trifferent code intersects `code32` in 24 or more words**
  (exhaustive exchange search, computational);
* deleting one word from each bad triple gives a 30-word trifferent
  core, deletion-optimal inside `code32` (Lean-certified).

Combined with the earlier radius-seven exclusion around the seed
(`../399-trifference-moment/RADIUS7.md`), any hypothetical 32-code meets
the seed in at most 23 words **and** meets `code32` in at most 23 words.
The next flip is a `B ≤ 1` (ideally `B = 0`) other-basin set, a
radius-nine exchange replay, or a structural argument using the
disjoint-bad-triple shape.

## Update (Dec 22): no `B ≤ 1` set within deletion radius eight

**Verdict: EXACT WALL shrunk again, not a solution.** A second,
independent exhaustive method (`b1_cover.cpp`: near-cover branching
per candidate word, minimal covers, expansion to exact deletion sets,
pooling, DFS with exact bad-triple accounting) reproduces the
radius-≤6 table below exactly (`poolTot` and DFS node counts agree
for every `d = 1..6`) and extends it: at `d = 7`, 2,116,675 pools,
17,581,648 pool words, max pool 112, 229,677,146 DFS nodes, no
`B ≤ 1` set; at `d = 8`, 8,013,670 pools, 94,506,771 pool words,
max pool 156, 3,301,264,610 DFS nodes, no `B ≤ 1` set. So a
`B ≤ 1` other-basin set must differ from `code32` in at least
**nine** words — the same radius as a `B = 0` code (radius-eight
exchange exclusion above). Positive control: the same program
with `Bmax = 2, d = 1` finds the `9061 -> 2257` neighbour, so the
search can say yes. Label: **computational** (exhaustive C++,
replayed in `check.sh`, not kernel-checked); pool necessity remains
the Lean-proved step. `T(10) ∈ [31, 40]` unchanged, no rate or
priority claim. Next flip: radius nine for `B ≤ 1`/`B = 0`, a `B ≤ 1` set
found by search at distance ≥ 9, or structural argument.

## Update (Dec 16): no `B ≤ 1` set within deletion radius six

**Verdict: EXACT WALL shrunk, not a solution.** Exhaustively, no
32-set with at most one bad triple meets `code32` in 26 or more
words: replacing any `d ≤ 6` words of `code32` by outside words
leaves `B ≥ 2`. So a `B ≤ 1` other-basin set (the next flip above)
must differ from `code32` in at least seven words; a `B = 0` code
must still differ in at least nine (radius-eight exclusion above).
`T(10) ∈ [31, 40]` is unchanged and no rate claim is made.

Method (`b1_neighborhood.cpp`, computational): for each deletion
set `D`, `|D| = d`, with retained core `R = code32 \ D`, a
replacement word `w` in a `B ≤ 1` set must satisfy
`badPairs w R ≤ 1 - badCount R` — this candidate-pool necessity is
proved in Lean (`badCount_add_badPairs_le_one_of_mem_append`,
`badCount_le_one_of_append` in `OtherBasin.lean`, standard axioms),
and `badCount R ≤ 1` prunes every `D` leaving both bad triples
intact. The program enumerates each pool exactly by subcube
enumeration of blocking pairs (cross-checked against brute force
for three masks) and DFS-checks all choices of `d` pool words with
exact incremental bad-triple accounting. A planted positive
control (the 31-set `code32` minus index 9, `B = 1`) is correctly
reported as having a `B ≤ 1` radius-one replacement, so the search
can say yes. Results, replayed in `check.sh`:

| d | deletion sets with `badCount R ≤ 1` | pool words total | max pool | DFS nodes | `B ≤ 1` found |
|---:|---:|---:|---:|---:|---:|
| 1 | 6 | 0 | 0 | 0 | 0 |
| 2 | 171 | 56 | 8 | 214 | 0 |
| 3 | 2,360 | 1,844 | 14 | 5,558 | 0 |
| 4 | 21,010 | 30,265 | 28 | 86,761 | 0 |
| 5 | 135,596 | 330,516 | 45 | 1,164,500 | 0 |
| 6 | 675,962 | 2,701,556 | 72 | 15,967,567 | 0 |

Sharpness at radius one is Lean-certified: replacing `9061` by
`2257` gives a 32-set meeting `code32` in 31 words with exactly
`B = 2` (`code32Neighbor_badCount`), so `B ≤ 1` cannot be improved
to `B ≤ 2` there. Labels: pool-necessity lemmas and the neighbour
are **PURE** (Lean); the radius-six exclusion is **computational**
(exhaustive C++, replayed in `check.sh`, not kernel-checked); no
priority claim. Next flip: radius seven for `B ≤ 1` (done Dec 22, see above), a
`B ≤ 1` set found by search at distance ≥ 9 from `code32`, or a
structural argument from the disjoint-bad-triple shape.

## The witness

```
243 4237 4424 5522 6795 9061 10385 13725 17206 18328 21770 21990
25561 27044 27654 28920 32490 33639 34559 35472 38458 40405 41690
42472 44466 47920 49186 50667 54085 54120 56063 56868
```

Bad triples by index: `(9,14,17)`, `(16,28,29)` — disjoint.
Intersection with seed31 is `{4424, 13725, 28920, 40405, 44466}`.
Column profiles are between `(8,11,13)` and `(10,11,11)` sorted.
Search trajectory in the same program: seed 11 / 110 s gave `B=5`,
intersection 3; seed 23 / 300 s gave `B=3`, intersection 1; seed 37 /
300 s, 2,205,891 WalkSAT steps gave the headline `B=2`; a further
seed 41 / 300 s run found a second `B=2` set (intersection 4), no `B≤1`. For calibration,
the best one-word extension of seed31 itself has `B=8`, and random /
balanced / cross-block starts plateau at `B ≈ 45–58` in these runs
(consistent with the previously reported annealing best `B=44`); only
perturbed-seed ILS escaped to single-digit `B` far from the seed.

Coordinate-split note: for the length-ten target the cross-block starts
used a `4+3+3` split with correlated block-pattern pools and no
requirement that projections be trifferent. The `4+4+3` split in the
frontier-seed note is the length-eleven analogue, whose aligned route
is capped at 31 (written there); no length-eleven claim is made here.

## Method

`search.cpp` is a focused tabu/WalkSAT local search minimizing
`B = #bad triples` over 32 words, with shaped tie-break
`Σ 2^{-r}` (`r` = rainbow-coordinate count). Move evaluation is exact
and bit-parallel: for a word/coordinate, pairs of other words are
classified by rainbow count off that coordinate (`Rset`/`Sole`/`Rain`
bitsets), and flipping a digit makes a pair rainbow exactly when the
pair's digits there are the two symbols different from the new digit, so
the exact `B`-delta is a popcount. A 200-move self-test checks every
delta against from-scratch recomputation. Starts cycle through
perturbed seed, cross-block `4+3+3` pools, pool crossover, and balanced
columns; promising segments get iterated local search (word replacement
/ digit-flip / seed-word perturbations). The search is heuristic: it
certifies nothing by itself. The witness it found is certified below.

`exchange.cpp` is exhaustive. A 32-code meeting `code32` in `32-d` words
deletes `d` words hitting both bad triples and adds `d` external words;
an external word `x` can be added only if the deletion set covers every
conflict edge `{i,j}` with `(x, code_i, code_j)` bad. The program
enumerates all minimal conflict covers of size `≤ 8` for every external
word (5,590 candidates), expands them to exact-size bad-hitting
deletion sets, pools candidates by deletion set, and DFS-checks mutual
compatibility (pair-with-core and all-new triples). Result:

| d | pools | eligible (pool ≥ d) | max pool | DFS nodes | deepest additions |
|---:|---:|---:|---:|---:|---:|
| 2 | 0 | 0 | 0 | 0 | 0 |
| 3 | 25 | 11 | 8 | 69 | 1 |
| 4 | 767 | 335 | 18 | 1,920 | 2 |
| 5 | 11,075 | 4,146 | 26 | 27,024 | 3 |
| 6 | 99,792 | 38,136 | 52 | 281,740 | 4 |
| 7 | 626,381 | 249,834 | 60 | 2,648,418 | 5 |
| 8 | 2,902,816 | 1,307,299 | 72 | 24,906,607 | 6 |

`d ≤ 1` is impossible since deletions must hit two disjoint bad
triples; at `d = 2` every pool is empty. Deepest compatible additions
are `d-2` for `3 ≤ d ≤ 8`, never `d`. This is a finite
computer-assisted theorem, **computational** label: the search itself
is not kernel-formalized.

## Exact labels

| Piece | Label |
|---|---|
| `code32`: 32 distinct bounded words, `badCount = 2`, bad indices, intersection 5 with seed31 | **PURE** (Lean `decide`, `OtherBasin.lean`) |
| `core30` trifferent; no single deletion hits both bad triples | **PURE** (Lean; general `badCount = 0 → Trifferent` bridge proved) |
| Pool-empty ⇒ no one-word extension (abstract) | **PURE** (Lean) |
| Radius-eight exchange exclusion around `code32` | **computational** (exhaustive C++, replayed in `check.sh`) |
| Search trajectory / `B=5,3` rungs / plateau calibration | **computational** (heuristic search; witnesses rechecked independently) |
| `T(10) ∈ [31,40]`, rate | **open** — no claim |

## Reproduce

```sh
bash novel/399-other-basin/check.sh
```

compiles both C++ programs, runs `verify.py` under `python3` and
`python3 -O` (positive/falsifier/boundary controls), replays the
radius-eight exchange asserting the table above, smoke-runs the search,
and builds `OtherBasin.lean` with Lean 4.36 `-DwarningAsError=true`,
zero sorry/admit/native_decide, auditing `#print axioms` output against
the standard set `{propext, Classical.choice, Quot.sound}`.
No Palomar/upstream submission; no priority claim.
