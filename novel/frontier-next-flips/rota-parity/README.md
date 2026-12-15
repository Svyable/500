# Atlas 476 Rota rank six, char 2/3 parity wall

**NOT SOLVED.** Unrestricted rank-six vector Rota in characteristics
2 and 3 remains open (char 5 and flag-adapted char 2/3: PR #21).
The five-mark trace form (coefficients from `novel/476-rota-char5`;
invariant-theory input written/classical, not reproved) has every
coefficient divisible by `1536 = 2^9·3`, so every marked contraction
vanishes mod 2 and mod 3 for any marks/weights. The divided form
`F/1536` is nonzero mod 2 (diagonal values 21, 15, 11) and mod 3
(16, 11), but divided nonvanishing cannot force a placement term
prime to 2 or 3: 768 terms of 2 sum to 1536 with every term even
(Lean `divided_does_not_force_odd_term`). Flip: a non-marked identity
(higher-degree ideal membership), or structural input (flag-adapted
is the known positive boundary). Lean core + checker falsifiers in
`../check_all.py`.
