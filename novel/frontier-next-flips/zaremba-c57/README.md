# Atlas 482 Zaremba seed c=57 — continuant spacing wall

**NOT SOLVED.** No c=57 seed exhibited; bound 5 for all `11^n` open.
PR #28 residual: odd `c ≥ 57`. This packet proves the search-tree
pruning law (Lean): prefix continuants divisible by 11 are isolated
with gaps ≥ 3, and gap exactly 3 forces last two digits `(2,5)` or
`(5,2)` (stable end forces `(5,2)`). Consequently a Hensel beam
lifting one power of 11 per 2 digits is empty (checker: 11 level-1
states, 0 level-2 candidates mod 121); blocks need ≥ 3 digits with
forced pairs at exact returns, and growth per block must average
`11^{1/3}` per digit (small digits). Flip: explicit seed word at
c=57 (closes tower `57·2^j`), or uniform odd-step invariant passing
the PR #28 offset-divisibility test.
