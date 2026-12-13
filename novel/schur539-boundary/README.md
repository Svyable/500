# Schur 539: fixed-word repair obstruction

Scope: two specific published 538 words, not all 538 colourings or all 539 colourings. The endpoint uses six labelled colours; edit distance counts only positions 1..538.

The 537 record is superseded. Adam McKenna's [538 construction](https://github.com/mysticflounder/schur-538/tree/47c01b341b74ef5620c5e3f858c527cd266e212b) and DOI 10.5281/zenodo.23937655 supply the two words. They are reproduced here under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/); no donor proof code is copied. The corresponding original files are schur6-538.word and schur6-538-b.word, at the above commit. The Lean arrays are identical numerical encodings.

## Mechanism

Fix the new colour c of 539. Every old same-colour pair x + y = 539 of colour c forces an edit. These pairs have disjoint supports. Choose a pair in this matching. At least one endpoint x must change to some d != c. For that choice, each old Schur triple containing x whose remaining positions are all colour d forces another edit. Pick triples whose remaining supports are pairwise disjoint and disjoint from the entire original matching. Thus the two budgets add. The certificate supplies witnesses for BOTH endpoints and ALL five alternative colours whenever the base matching alone is too small. This is a conditional conflict packing, not a solver timeout.

The untruncated greedy search found per-colour lower bounds A: 75,53,39,41,39,76; B: 75,57,41,43,41,68. The committed Lean certificate deliberately truncates the extra packs to exactly the number needed for uniform bounds 39 and 41. It proves that a 539 extension of A requires at least 39 changed old positions, and B at least 41, as proved by the concrete wall declarations. On 2026-12-13 an independent local Lean 4.36.0 kernel replay finished with exit 0 (120.62 seconds). The five printed axioms checks (charge, hit, packed, wallA, wallB) each reported exactly propext, Classical.choice, Quot.sound. The checked source Git blob is dc602aca9da3b987849b8cdae62878d03d4b94e5; the corrected source retains its final blank line. The first commit's source was identical except for that trailing newline. Both normal and optimized Python literal checks passed on the first committed head: 72,361 donor pairs and 30 conditional packs per word. The final exact-head CI and the independent donor builds remain separate gates.

Run `python3 check.py` and `python3 -O check.py` for independent explicit pack replay; `lean +leanprover/lean4:v4.36.0 Repair.lean` for kernel checks. The proof uses standard `decide`, not native proof shortcuts. No 539 construction, global upper bound, or new-to-literature priority claim.

Next attack: branch on the six endpoint colours; choose a mandatory pair, use its conditional pack as a Hamming-distance lower bound, and search outside the excluded balls. A different family may evade these two walls.
