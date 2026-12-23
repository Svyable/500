# Radius nine sizing — spine clone of the Golomb packet pattern

**Verdict: sized, not run. No claim.** `T(10) ∈ [31, 40]` unchanged;
a `B ≤ 1` set must differ from `code32` in ≥9 words (radius-eight
exclusion, computational). Radius nine is the next flip.

## Exact inputs (replayed in `check.sh`, `b1_cover` unsharded)

| d | pools | poolTot | poolMax | DFS nodes | found |
|---:|---:|---:|---:|---:|---:|
| 6 | 427,496 | 2,701,556 | 72 | 15,967,567 | 0 |
| 7 | 2,116,675 | 17,581,648 | 112 | 229,677,146 | 0 |
| 8 | 8,013,670 | 94,506,771 | 156 | 3,301,264,610 | 0 |

Growth: pools ×4.95, ×3.79; poolTot ×6.51, ×5.38; DFS nodes
×14.384, ×14.374 (stable ratio is the sizing backbone).

## Estimate for d=9 (last-ratio extrapolation, `check_radius9_sizing.py`)

- pools ≈ 30,339,522; poolTot ≈ 508,002,991; DFS nodes ≈ 47,450,729,056.
- Unsharded pairs memory ≈ 508M × 8B ≈ 4GB before sort — the wall is
  memory + single-job time, exactly the Golomb monolithic-pair failure.

## Spine clone: hash-sharded leaves

`b1_cover [dmin] [dmax] [Bmax] [shard] [shards]` partitions pools by
`splitmix32(D) % shards`, filtered at pair generation so pairs memory
shards too. Raw `D % shards` was 83% imbalanced at d=6 (low mask bits
correlate with the bad triples); hash shards measured at d=6:
DFS shares 3,881,247 / 4,056,660 / 4,040,724 / 3,988,936 (±2%),
summing exactly to pools 427,496, poolTot 2,701,556, nodes 15,967,567,
found 0 — asserted line-by-line in `check.sh`, with mutated-row
falsifier in the sizing checker (plain + `python3 -O`).

Leaf plan: **64 shards** at d=9 → ≈741M DFS nodes/leaf = 0.225× the
whole d=8 run, which fit inside the 13m14s exact-head check alongside
d≤7 replay + Lean. Per-leaf pairs ≈ 7.9M (≈64MB). Candidate
near-cover generation is unsharded but small (branching per word).
Final gate mirrors Golomb: count-asserted leaf sum vs extrapolated
totals is *not* the certificate — certificate is every leaf `found=0`
plus exact partition; a `found=1` leaf is a B≤1 witness at distance 9
(positive control Bmax=2, d=1 already proves the search can say yes).

Label: **computational sizing**; radius-nine exclusion itself remains
unrun and unclaimed until all 64 leaves replay green at exact head.
