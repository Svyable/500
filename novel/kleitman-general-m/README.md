# Kleitman general-m construction — count + no-4-matching (Lean)

Lane 1 of the above-Atlas bridge slate: uniform `e(4m+1,4)` mechanism.
This is the first certifiable core, **not** the upper bound.

**THEOREM (Lean, core only, standard axioms).** For every `m ≥ 1`,
the construction `P = {E ⊆ [4m+1] : |E| + |E ∩ {0,1}| ≥ m+1}`
(characteristic-vector representation, first two positions special)
satisfies:

- `Pvec_length`: `|P| = S(4m-1, m+1) + 2·S(4m-1, m-1) + S(4m-1, m-3)`,
  where `S a t = ∑_{k=t}^{a} binom a k` (Pascal `binom` defined in-file).
- `Pvec_no4`: no 4 pairwise disjoint members (weight argument,
  ground weight `4m+3 < 4(m+1)`; distinctness not needed).
- Controls: formula reproduces `|P| = 7936` at `m=3` (e13 rung),
  `128888` at `m=4` (e17 rung), and gives the `m=5` candidate
  count `2078148` at `n=21`.

**Candidate comparison at m=5 (exact binomial sums, computational).**
`H^k` sizes (`k=0..5`): `2077008, 2077008, 2075308, 2073608,
2072258, 2071258`. `P` beats the best `H^k` by **1140**, margin
growing in `m` (1, 12, 120, 1140, 10626 at `m=2..6`). The
construction is not the falsifier; the LP pattern is the test.

**Exact wall / kill criterion (armed).** Upper bound
`e(4m+1,4) = |P|` for general `m` is **CANDIDATE**, certified only
at `m=3,4` (e13/e17 LP-dual certificates). Promotion test T5:
shifted LP at `n=21` (popcount ≤ 6, 82160 vars, mono/pair/pair22/
triple/quad/zero rows) must close at `P-small = 63156`. If the LP
gap is not closable by the e17 row shapes scaled, uniformity as
stated dies and the lane demotes to per-rung cooking. See
`novel/e18-4-kleitman/GENERAL-M.md` (PR #183) for the full bridge
statement, layer-LP falsifier, and named obligations.
