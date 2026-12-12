# Collatz paid-cut ProofAtlas

**Verdict (label: Lean-checked mechanism, candidate novelty — NOT a Collatz proof).**
Core-only Lean 4.36 (`PaidCut.lean`, no imports), exit 0 under
`-DwarningAsError=true`, zero sorry, standard axioms only
(`propext`, `Classical.choice`, `Quot.sound`). Sven, Dec 12 lane:
novel mechanism only, fresh folder; the flagged `~/workspace/500` was not touched.

## The mechanism

A **macro paid edge** is a finite ordinary step-path whose *endpoint rank*
strictly drops, even if intermediate ranks rise — the excursion may
**borrow**, provided the endpoint pays. Paid paths compose macro edges.
Every cut `P` then has two dual certificates:

- **First-exit extraction** (`exists_paid_crossing_of_paidPath`): any paid
  path from inside `P` to outside contains one real step crossing `P`
  outward that pays. The certificate is a single edge, not the path.
- **Obstruction** (`no_paid_escape_of_no_paid_crossing`): if no crossing
  step pays, no paid path escapes `P` at any length. A no-crossing cut
  is a complete obstruction certificate — the search target is exactly
  one genuinely new paid crossing edge.

Supporting structure: telescoping (`paidPath_rank_add_le`: endpoint rank
+ macro length ≤ start rank), no paid cycles, equal-rank crossings never
pay (`no_positive_paidPath_to_ge_rank`), payment is directed
(`paid_reverse_not_paid` + Bool falsifier `undirected_step_no_paid_path`:
undirected reachability buys nothing), threshold cuts are one-way
(`paid_crosses_threshold_iff`, `paid_never_crosses_threshold_upward`),
macro edges compose (`macroPaid_trans`), and an atlas cover above a
budget yields a paid path to budget (`atlas_reaches_budget`) plus a
Bellman induction principle where the chart chooses the paying child —
no all-children hypothesis (`bellman_of_atlas`).

## Collatz instantiation (rank = identity, budget 1)

- Even `n > 0`: pays in one step (`collatz_even_macroPaid`).
- `n ≡ 1 (mod 4)`, `n > 1`: pays in three steps as one macro edge;
  `4k+1 ↦ 12k+4` borrows, endpoint `3k+1` pays
  (`collatz_one_mod_four_macroPaid`).
- **Exact residual** (`collatz_chart_or_three_mod_four`): every `n > 1`
  either has a macro chart or lies in `n ≡ 3 (mod 4)`. Nothing else is
  missing from this atlas.
- Boundary controls: `3 (mod 4)` does not pay in two steps — its
  two-step endpoint is strictly above the start
  (`collatz_three_mod_four_two_step_unpaid`), so its chart needs a
  longer borrowing excursion or a different rank. And
  `1 ↦ 4 ↦ 2 ↦ 1` returns at exactly the parent rank, hence unpaid:
  budget states are base cases, not chart targets
  (`collatz_one_three_step_exact_return`).

## Residual / next flip

One chart covering `n ≡ 3 (mod 4)` — a uniform borrowing excursion
(or a rank under which it pays) — would complete the cover and, via
`atlas_reaches_budget`, the descent. That chart is the whole remaining
content; this lane certifies the atlas it would plug into and pins the
residual class exactly. No coefficient, no Collatz claim, no priority
claim: novelty of the macro-paid-cut packaging vs. the literature is
unestablished.

## Run

```sh
python3 check.py        # also passes under python3 -O
```

The checker pins Lean 4.36.0, compiles warning-as-error, scans for
sorry/admit/axiom/native_decide/import tokens, audits every
`#print axioms` report against the standard three, re-derives the chart
arithmetic independently in Python for `n = 2..5000`, and runs three
falsifier controls (sorry scan fires, Lean rejects `1 = 2`, custom axiom
is caught) so the gates are known to be able to fail.
