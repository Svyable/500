# Atlas 482 — close the next bound-three gaps

Parent #92 is certified at 5bc1ca4a09578680cae01eeef6fa0e10bb048eea; [kernel job](https://github.com/Svyable/500/actions/runs/49300429757/job/151690994690) passed 34 + 17 exact declarations and two kernel replays. This stack adds three new stable witnesses.

| p | c | numerator | MT19937-64 seed | prefixes | suffix cylinders |
|---|---:|---:|---:|---:|---:|
| 7 | 31 | 64820189555610429619036543 | 3118 | 1216324 | 138545234 |
| 7 | 33 | 3176512867709392263648492009 | 3318 | 758302 | 86470574 |
| 11 | 27 | 5775943543827695449671987376 | 2718 | 150183 | 17142194 |

## Exact new endpoints

For the existing Formal Conjectures minimax function D:
- D(7^(c*2^j)) <= 3 for every odd c <= 33 and every j >= 0.
- D(11^(c*2^j)) <= 3 for every odd c <= 27 and every j >= 0.
- In particular D(7^n)<=3 for all 1<=n<=34 and D(11^n)<=3 for all 1<=n<=28.
- The certified two-adic twist interval extends to the new ranges of odd c>=3: 0<=a<=2(2^j−1) gives D(2^a*p^(c*2^j))<=3.

Proof uses the literal canonical words in gap_seeds.json and finite kernel reduction of their continuants and legal digits, then the certified fold lemma from the parents. No numerical search or external result is a logical premise. The explicit odd-part decomposition transports the all-j results to contiguous positive exponent ranges.

## Search and remaining gaps

Direct continuant-line search uses the parent ADVANCE.md method: choose a legal random prefix with continuant near sqrt(N)/(8+uniform_mod_57), solve Qx+Ry=N, and skip exact Euclidean suffix cylinders when the first forbidden digit is encountered. The word certificates above were independently reconstructed from the numerators. An asymmetric join search also tested u=2,...,p−1, middle digit m=1,2,3, with pure prefix denominator Q=p^n and auxiliary denominator uQ. The necessary prefix-continuant link is R_aux=(p−mu)Q−uR; no witness appeared in the tested orientation/split variants. This is not a general obstruction. Fresh direct searches succeeded at the three displayed targets. Additional bounded searches at 7^35 and 11^29 did not find stable words. No nonexistence claim.

## Novelty and limits

Komatsu (2005), DOI 10.5644/SJM.01.1.02, covers odd parts through 11 at bound three for seven. Math Discoveries' Nov 29 2026 result page (https://mathdiscoveries.org/results/zaremba-powers-of-7) reports bound-three coverage through 13. Our parent already improved that located record; the new witnesses extend it further. A limited search found no matching result at the new endpoints. Priority remains unverified; the folding mechanism is established prior work. General Zaremba, uniform bound five for all powers of seven/eleven, and uniform bound three all odd exponents are not solved. The next seed gaps in this branch are 7^35 and 11^29.

New-head audit includes 51 ancestor and 14 new declarations, exact checkout, fatal warnings, ordinary and optimized Python regression, and leanchecker. No status inherited. AI-assisted. Draft, no merge or registry submission.
