# Kleitman e(5m+1,5), every m: lower jaw and the exact neck

Lean 4.36.0, core only. Run `bash verify.sh` with `lean` and `leanchecker` on PATH.
It reuses `../kleitman-e21-5/Base.lean` and `../kleitman-e26-5/General.lean`
(`K21.General.reduce`) unchanged.

**Verdict: EXACT WALL.**

- **THEOREM** `K5AllM.Pq_no5`: for every `q ≥ 1`, the three-marked-point family
  `P_q` on `5q+1` points (bits 0,1,2 weight 2, all others weight 1, keep sets of
  weight `≥ q+1`) has no five pairwise disjoint members. Proof: score is additive
  on disjoint sets and the whole ground set has score `5q+4 < 5(q+1)`.
- **THEOREM** `K5AllM.Pq_pattern`: `P_q` is a `Pattern q` family (the Chi–Wang
  candidate shape used by the e16/e21/e26 lanes).
- **THEOREM** `K5AllM.value_and_unique_iff_neck` (with `value_and_unique_of_neck`):
  for every `q ≥ 3`, the full statement "every no-five-disjoint family on `5q+1`
  points has at most `|P_q|` members, and every extremal one is a three-marked-point
  family" is **equivalent** to `ShiftedNeck q`: the same bound and equality case
  for shifted, empty-free families only.

So the whole open content of e(5m+1,5) is `ShiftedNeck q` for `q ≥ 6`
(`q = 3,4,5` are certified in `kleitman-e16-5`, `kleitman-e21-5`, `kleitman-e26-5`).

`|P_q| = 2^(5q+1) − Σ_{j=0..3} C(3,j) Σ_{k ≤ q−2j} C(5q−2,k)`, audited by
`check_count.py` (brute force for q ≤ 3; matches 65116 and 2092585). At q = 6
(n = 31) the omitted count is 572874.

**What remains.** A proof of `ShiftedNeck q` for all large `q`. Two routes, both open:
1. Certificate route (e21/e26 style): a general explicit trigger-disjoint row
   packing for every `q`. Lifting rows from `q` to `q+1` gives at most about 10
   disjoint lifts per row, while the omitted count grows by about 12.2×, so plain
   lifting cannot work; new rows are needed at each step.
2. Spectral route (wispiANt's e(4m+1,4) proof, from Iarovikova et al., App. E):
   needs three marks, three active layers, and a new supersaturation input on the
   complement (no three disjoint, relative to the two-star density). Not available.

Published results do not cover this regime: Chi–Wang (arXiv 2605.06389) and
Chi–Kupavskii–Sokolov–Wang (arXiv 2612.09792) need `s` large in terms of `m`;
here `s = 5` is fixed and `m` grows.

No novelty claim beyond the Lean packaging; no Palomar claim.
