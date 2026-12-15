# Atlas 339 matching r=8 first-four patterns — coordination note

**Verdict: NOT SOLVED** (`f(25;8,3) ≤ 591261` for arbitrary families
not proved). First-four-coordinate pattern relaxation is already
certified tight in PR #26 (`frontier-packet-fourhead-20261213`,
head `5560e2b` at writing): 5,985 heads, 7,139 canonical pair rows,
optimum exactly 591261, exact dual denominator 8 with 5,833 rows,
independent checker rejecting corrupted certificates, exact-head CI
green. This cycle does **not** duplicate that computation; the lane
action is to land PR #26 on exact-head green (Sven tap rule), after
which any beating fractional witness must use coordinates `e_4..e_7`.
Next flip: first-five patterns / tail-aware classes
`f(e_0..e_3, |e ∩ [12]|)`, or full-LP dual weights.
