# Kleitman e(5m+2,5), every m: lower jaw and the exact neck

Lean 4.36.0, core only. Run `bash verify.sh` with `lean` and `leanchecker` on PATH.

**Verdict: EXACT WALL.**

- **THEOREM** `K22.General.reduce` (`General2.lean`): for every `q ≥ 3`, every family of
  subsets of a `5q+2`-set with no five pairwise disjoint members reduces to a shifted,
  empty-free family of the same size, and if the reduced family is a two-marked-point
  family then so was the original. This is `K21.General.reduce` from
  `novel/kleitman-e26-5/General.lean` carried to `5q+2` points and two marks: the only
  changes are the constants, and every proof goes through unchanged (the whole ground
  set still has score `5q+4`).
- **THEOREM** `K5AllM2.P2_no5`, `P2_pattern`: for every `q ≥ 1`, the two-marked-point
  family `P2_q = {A : |A| + |A ∩ {0,1}| ≥ q+1}` has no five pairwise disjoint members
  and has the Pattern shape.
- **THEOREM** `K5AllM2.value_and_unique_iff_neck`: for every `q ≥ 3`, "every
  no-five-disjoint family on `5q+2` points has at most `|P2_q|` members, with equality
  only for two-marked-point families" is **equivalent** to `ShiftedNeck q`, the same
  statement for shifted, empty-free families.

`P2_q` is the Frankl–Kupavskii candidate `P(m,s,ℓ;L)` at `s = 5`, `ℓ = 3`, `|L| = 2`
(ℓ ≤ ⌈s/2⌉, so inside their conjectured range). `check_count.py` audits `|P2_q|`
(brute force for q ≤ 2) and checks that it beats the doubled `5q+1` extremizer for
q ≤ 8. Omitted counts: 608 (q=3, n=17), 6619 (q=4), 73684 (q=5).

**What remains.** `ShiftedNeck q` for every `q ≥ 3`. No case is certified yet.
The same two routes as `kleitman-5m1-neck` apply, with the same missing inputs.
Chi–Wang (arXiv 2605.06389) prove this shape only for `s` large in terms of `m`.

No novelty claim beyond the Lean packaging; no Palomar claim.
