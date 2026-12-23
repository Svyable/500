# Kleitman s=5 general — compression spine (every n ≥ 5, every rung 5m+1)

**Verdict: THEOREM (Lean core-only, standard axioms, zero sorry).**
`CompressionGeneral.lean`:

- `compression_exists`: for every `n ≥ 5`, every no-5-matching
  family of `n`-bit masks has a shifted, upset, no-5-matching
  family at least as large. Mechanism: replace `0` if present
  (`n ≥ 5` load-bearing: five singleton masks), (i,j)-compression
  with termination by total set-bit-position weight, upward
  closure preserving shiftedness and `No5`.
- `compression_exists_5m1`: corollary for the whole `s=5` ladder
  `n = 5m+1`, every `m ≥ 1` — open rungs `m ≥ 4` (`e(21,5)`,
  `e(26,5)`, …) reduce to shifted upset families.
- `packet_omission_bound`: general-`m` partition-packet spine.
  Packets = partitions into blocks `(m+1,m,m,m,m)`; averaging
  interface `(m+1)·o_{m+1} + 4(4m+1)·o_m ≥ (m+1)·C(5m+1,m+1)`
  (coefficient ratio `4(4m+1)/(m+1)`) implies
  `(16m+4)(o_m+o_{m+1}) ≥ (m+1)C(5m+1,m+1)`. Recovers
  `o4 + 13·o3 ≥ 1820` at `m=3`; boundary falsifier `o3=139`
  violates, `o3=140` saturates (`packet_boundary_m3`).

Generalized from the `n=16` machinery in
`novel/kleitman-e16-5/CertDefs.lean` (clone inherits the proof
plan, never the proof status; re-proved here at general `n`,
exit 0, `-DwarningAsError`, axioms `propext, Classical.choice,
Quot.sound`).

**Exact wall.** Compression is a reduction, not a bound: general
`s=5, m ≥ 4` maximality of the Chi–Wang candidate `P` remains
**OPEN**. Packet enumeration in Lean is the named interface wall
(counts verified independently in `check_compression_general.py`,
`m=1..8`, plain and `-O`, with falsifier and `n=6` compression
brute controls). Next flip: shifted/upset bound at `m=4`
(LP-dual certificate scaling or layer coupling past the packet
spine). No novelty claim (compression classical); no Palomar.
