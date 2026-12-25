# Exact terminal-orbit reduction for integer square-pile threshold

Held follow-up to the exact integer threshold bracket (prior immutable green head 5a3bf1cd4a9a65b9457bf4cb162cbea4934ada6d). No duplicate upper or lower construction.

Let x be a word of k² nonnegative integer piles, translated by d : Z. Weak comparisons and chain lengths are invariant; reverse positions swap up/down. The cap is NOT invariant under translation: for a chain s of length m, its payout grows by m d, whereas the target grows only by k d. The exact statement is

    Cap(x+d,S+kd) iff for every chain s, (|s|−k)d ≤ S−sum_s x.

Nonnegativity must be checked separately. The feasible shifts form an interval of integers; no independent shift of individual piles is used. Position reversal combined with d has inverse reversal with −d. Its stabilizer at k>0 is d=0 and a palindromic word, so no assumption of a free reflection action.

A genuine long-word failure in the prior uniform criterion can be translated upward along its orbit until the first forbidden positive shift. This endpoint exists because any one long chain bounds d from above. At the last feasible translate d, the d+1 boundary fails if and only if a long chain has insufficient slack (and no later translate can be feasible by the interval theorem), since short-chain constraints weakly improve upward and nonnegativity cannot regress. Its slack is <|s|−k. The residue is unchanged (total grows k²d), and the same cap one below the formula is transported. Consequently `Piles.uniform_terminal_iff` replaces all nonterminal bad-word tests by this exact near-tight long-chain condition for b≥k. It is a reduction, not a new constant or an unrestricted real-valued Erdős #1026 closure.

Regression: k=2, B=1, r=2, word [2,1,1,2] has max payout 4 at total 6, below the formula 5. Translating by 1 raises total to 10, but payout 7 exceeds proposed bad cap 6. Thus even actual bad words need not be bad after an arbitrary upward translation. Independent exhaustive small-word and deterministic larger controls check chains, exact cap iff, finite interval endpoint, reversal, inverse, stabilizer, and nonnegative boundary.

Credit: same prior Svyable/Codex integer pile model and Tidor–Wang–Yang weighted square foundations. No new historical priority claim. No main merge, FC PR, or registry submission authorized.
