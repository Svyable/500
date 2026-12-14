# Small-digit towers — independent new seeds

Exact targets in SmallDigitTowers.lean:
- `seven_minimax_three`: for every c,j : Nat, c % 2 = 1, c <= 25, the existing Formal Conjectures minimax function at 7^(c*2^j) is <=3.
- `eleven_minimax_three`: the analogous statement for 11 with c <=17.
- `seven_mixed_three`, `eleven_mixed_three`: each stable odd seed tower survives any finite sequence q -> z q², 1<=z<=4, at bound three (thus also yields mixed-denominator infinite families).

All seed words (including smaller cases) were independently constructed and are listed in small_digit_seeds.json. The two base primes themselves use [3,2] and [3,1,2]; the exponent-two stable seeds cover their even doubling towers. All other odd seeds have first and last digit exactly 2. For each seed Lean checks the finite word's digits and continuant using kernel reduction and the existing Stable definition. The checked folding theorem Stable.tower then proves the infinite quantifier. The existing quotient/minimax interface is reused exactly; no external conjecture or search oracle is a premise.

New seed numerators:

| p | odd c | a |
|---|---:|---:|
| 7 | 15 | 1712619320106 |
| 7 | 17 | 96502848429305 |
| 7 | 19 | 4118647764431206 |
| 7 | 21 | 200405623014761840 |
| 7 | 23 | 12053014672797559843 |
| 7 | 25 | 591937922447708459863 |
| 11 | 15 | 1823470126624076 |
| 11 | 17 | 207013178417813846 |

## Prior art and novelty boundary
Komatsu (2005), *On a Zaremba's Conjecture for Powers*, DOI 10.5644/SJM.01.1.02, proved bound three for odd parts up to 11 for p=7. The Math Discoveries unrefereed edition dated 2026-11-29, https://mathdiscoveries.org/results/zaremba-powers-of-7 , reports bound three for odd parts <=13 and bound four for odd parts <=15. Our exact seed table extends that reported bound-three coverage through odd part 25. The folding machinery itself is classical and already formalized in this repository (Zaremba.lean). No matching result through 25, or a corresponding p=11 bound-three table through 17, was located in the Dec 13 search; priority is not established. The general Zaremba conjecture remains open. Earlier attempts at bound five for 7^69 and 11^57 found no witness in the finite searched sets; no impossibility claim.

## Discovery
Given a legal prefix with continuant matrix [[Q,R],[A,S]], solve Qx+Ry=p^c. Since QS-RA=±1, the permissible y form one arithmetic progression modulo Q, with 0<y<x. Run Euclid on (x,y), keeping tails with digits at most three ending in two. This yields the explicit words. The search is not trusted by the proof. Independent integer replay checks all 22 seeds and three square folds per seed, plus one invalid mutant per seed.

## Verification
Lean toolchain and Mathlib pin are unchanged. New dedicated exact-head workflow builds with fatal warnings, audits 34 named declarations, and independently replays the module with leanchecker. The new closure is a candidate until this run exits zero; no certification transfer from the donor. AI-assisted. No merge or registry action.
