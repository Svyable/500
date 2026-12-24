# Kleitman s=5 general — compression spine and shifted/upset packet bound

**Verdict.**
- **THEOREM** `packet_interface`: packet enumeration is internal.
  Every `No5` family on `5m+1` bits, `m ≥ 1`, obeys
  `(m+1)·o_{m+1} + 4·(4m+1)·o_m ≥ (m+1)·C(5m+1,m+1)`.
  This discharges the named interface wall from PR #385.
  Companion spine form: `packet_omission_bound`.
- **THEOREM** `upset_omitted_down_compl`, `shifted_omitted_up`,
  `shifted_singleton_prefix`: after compression, omitted sets form a
  down-set closed under upward bit shifts, and present singletons
  form a prefix of length at most 4.
- **FALSIFIER** `packet_only_gap_m4`: at `m=4`, `n=21`, the packet
  inequality allows only `1497` omissions in layers 4–5, hence size
  `2095655 > 2092585 = |P|` (gap `3070`). Packet-only closure is false.
- **THEOREM (layer-coupling cut, `CouplingCut.lean`).** The profile-LP
  gap `2225` at `m=4` is cut to `2061`: every `No5` family on 21 points
  has size at most `2094646`, given the five profile constraints and two
  coupling cuts (hypotheses in Lean; derivation below, constants audited
  by `check_coupling_cut.py`). Mechanism: count *disjoint omitted pairs*.
  In partitions of type `(5,5,5,3,3)`, with `a` omitted triple blocks and
  `b` omitted 5-blocks, `a+b ≥ 1`; averaging the excess `a-1` against
  `#(a=2)`, which counts disjoint omitted triple pairs `D3`, gives
  `D3/542640 ≤ o3/665 - 1 + t/6783` (`t` = omitted 5-sets). A triple
  meets at most `513` other triples, so `D3 ≥ o3(o3-514)/2`, hence
  `(p3-514)·p3 ≤ 160t` and the linear cut `3·p3 ≤ 1542 + t`
  (`p3 ≤ 514` when `t=0`, vs profile `665`). Partitions `(2,2,5,6,6)`
  likewise give `(p2-39)·p2 ≤ 30t/17 + 45·o6/34`, hence
  `22·p2 ≤ 858 + t + o6` (`p2 ≤ 39` at `t=o6=0`, vs profile `52`).
  The old ceiling profile `(p4,p3,p2)=(4488,665,52)` violates both cuts;
  the new boundary profile `(4488,514,39)` satisfies all constraints,
  so this method's ceiling is exactly `2094646`.
- **EXACT WALL.** Maximality of the Chi–Wang candidate at `m ≥ 4`
  remains **OPEN**; remaining gap at `m=4` is `2061`
  (packet-only `3070`, KK `2431`, profile LP `2225`, coupling `2061`).
  Next flip: a coupling that moves layer 4 (`p4=4488` is untouched:
  omitted 4-sets are too few for disjoint-pair excess), or shifted
  structure beyond profile counts.

`CompressionGeneral.lean` is unchanged: `compression_exists` still
reduces every `n ≥ 5` no-5-matching family to a shifted upset one.
Compression remains a reduction, not a bound.

Negative controls in `ShiftedBoundGeneral.lean`:
- `packet_needs_no5`: the full cube has zero layer omissions and is
  not `No5`, so the packet inequality needs `No5`.
- `unshifted_four_singletons`: the star of bit 5 on 6 bits is upset
  and `No5`, but not shifted, and its singleton is not a prefix.

Core Lean 4.36 only. No novelty claim and no Palomar claim.
`check_shifted_bound.py` recomputes the counts, `|P|`, KK shadows,
and profile ceilings (plain and `-O`).
`check_coupling_cut.py` audits the coupling constants, ceiling scan,
and positive/falsifier/boundary controls (plain and `-O`).
`check_compression_general.py` remains the compression audit.
