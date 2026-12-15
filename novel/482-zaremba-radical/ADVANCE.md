# Four further towers

For odd c through 33 at base 7 and through 29 at base 11, every exponent
c·2^j now has a continued fraction with digits at most three. The same
extension applies to the two-adic twists below for c at least three.

| Base | Exponent | Numerator |
|---|---|---|
|7|31|64780242634683021435327797|
|7|33|3174609381778689734627646096|
|11|27|5706193827899537839686080353|
|11|29|700354728983898614481642355790|

I sampled legal prefixes with continuant Q near sqrt(N)/12 and previous
continuant R. I enumerated positive suffix pairs Qx+Ry=N by stepping
(x,y) by (−R,Q), rejecting any Euclidean quotient above three or final
digit other than two. The independent Python check reconstructs each
fraction and checks three square folds. The Lean audit now covers 26
declarations. Neither search exhaustion nor priority is claimed.

## Parent record

# 482 — bound-three advance (December 14)

The certified parent is PR #77 at eb2cdabdf3a02fb004b13c4ee436ca05e22c6d84; [its kernel replay](https://github.com/Svyable/500/actions/runs/49186251538/job/151310494480) passed 34 named declarations. This stack adds six exact words and new quantifiers without altering that head.

## Exact statement

Let D(q) be the existing Formal Conjectures minimax function. For every natural c,j with c odd, D(7^(c*2^j)) <= 3 for c <= 29, and D(11^(c*2^j)) <= 3 for c <= 25. The new six seed fractions are explicit:

| p | c | numerator | legal prefix trials | tested suffix cylinders |
|---|---:|---:|---:|---:|
| 11 | 19 | 26645133658021181285 | 52635 | 6007016 |
| 11 | 21 | 2811175854124123831237 | 19020 | 2192345 |
| 11 | 23 | 371471161140686192578202 | 50585 | 5751353 |
| 11 | 25 | 45765144780805079203399377 | 722634 | 82316249 |
| 7 | 27 | 23742489268818051689560 | 306487 | 34945210 |
| 7 | 29 | 1363947898255218164576162 | 307951 | 35156930 |

Every word in advance_seeds.json has first and last digit 2, all digits in {1,2,3}, correct continuant, coprime numerator, and canonical Euclidean expansion. Finite kernel reduction proves stability, and the parent fold theorem proves all j. A second theorem, for any stable q with bound three, proves stability of 2^a*q^(2^j) for all 0<=a<=2*(2^j-1). Specialize to odd c>=3 in the new seed ranges. The full interval follows from redundant binary digits e in {0,1,2}: if a<=2C+2, a=2b+e with b<=C (choose floor(a/2) except for the top endpoint); the fold multiplier 2^e is at most four. This is a closed-form corollary of the established fold theorem, not an independent claim of historical novelty.

## Discovery and novelty boundary

For a prefix continuant matrix [[Q,R],[A,S]] of determinant ±1, solve Q*x+R*y=N with x>y>0. Choose a positive representative y0 of -det*A*N mod Q. Write y=y0+Q*j and x=x0-R*j. During Euclid, each remainder is affine in j while earlier quotient digits are fixed. For the first forbidden quotient, intersect the exact linear inequalities of the preceding Euclidean cylinder and skip to its right endpoint plus one. The search used a deterministic MT19937-64 prefix generator (seed 10*c+1; digit weights 48%,30%,22%; target prefix denominator floor(sqrt(N))/(8+uniform_mod_57)). Candidate words, not the search, are the proof inputs. Search attempts at 7^31, 7^33, 11^27, 11^29 yielded no word within the executed budgets; no impossibility claim.

Komatsu (2005), DOI 10.5644/SJM.01.1.02, covers odd parts 1,3,5,7,9,11 at bound three for 7. The Nov 29 2026 Math Discoveries report (https://mathdiscoveries.org/results/zaremba-powers-of-7) lists bound-three coverage through 13. The parent independently extended this to 25. No matching public result through 29 or 11 odd parts through 25 was found in the current limited search. Priority remains unverified; the general conjecture and the next odd exponents are open in this work.

## Certification

Parent check_small_digit.sh is replayed at the new head, followed by new finite tests under normal and optimized Python, fatal-warning build, 17 new exact axiom reports and leanchecker replay. No new-head success asserted before CI. AI-assisted. No registry or merge action.
