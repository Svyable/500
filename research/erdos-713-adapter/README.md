# Erdős 713(ii) snipe adapter

**Label: THEOREM (adapter core, ours) conditional-on-donor-interface.
Donor construction not reproved, replayed, or claimed.**

FC main checked 2026-12-22: `erdos_713.parts.i` and `.parts.ii` both
`research open`. Kang–Wang–Zhao (Hexagon 2612.04865v1; part (i)
arXiv:2612.24129) claim infinitely many bipartite `F` with
`ex(n,F) ~ c n^α`, `α` irrational in `(4/3,3/2)`, Lean 4.36 formalization
asserted by authors, no independent replay by us, donor repo
`Boyuan98/beyond-the-rational-scale` has no license file (checked
2026-12-22) — so no vendoring/dependency route until licensed.

Adapter proved here (`Erdos713Adapter.lean`, Mathlib `fc4f59e`, v4.36.0):
- `exponent_unique`: `c n^α ~ c' n^β`, `c,c'>0` ⇒ `α=β ∧ c=c'`.
- `alpha_irrational`, `alpha_mem`: donor
  `α(k)=2−k/(2k−117−√2/(10000k))` irrational, in `Ico 1 2` for `k≥235`
  (in fact `(4/3,3/2)`).
- `not_partsII_of_witness`: one bipartite witness with irrational-exponent
  asymptotic negates exact FC `parts.ii` shape.
- Controls: rational α falsifier, `alpha 235` boundary, `check_alpha.py`.

Residual / next flip: independent donor replay + statement-match of donor
`Specific.fixed_graph` against FC `extremalNumber` encoding; license
clarification from donor authors before any composition package.
No upstream FC PR, Palomar submit, or external message taken.
