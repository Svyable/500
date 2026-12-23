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
- **EXACT WALL.** Maximality of the Chi–Wang candidate at `m ≥ 4`
  remains **OPEN**. Independent checker ceilings still sit above
  `|P|`: Kruskal–Katona down-set coupling of the packet floor leaves
  gap `2431`; the uniform profile LP leaves integer gap `2225`.
  Packet constraints do not improve that profile ceiling
  (`C(21,4)-1497 = 4488`). Next flip: a shifted layer-coupling /
  LP-dual inequality at `n=21` that cuts the remaining `2225`.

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
`check_compression_general.py` remains the compression audit.
