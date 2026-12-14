# The 3s+1 core construction through s = 13

For n = 3s+1, take all subsets containing at least three points from a fixed core of size m = 3s−1. The family has no s pairwise disjoint members, since these would use at least 3s core points. The two unrestricted points multiply the count of excluded sets by four. Thus the construction has size

    V(s) = 2^(3s+1) − 4(1 + m + binom(m,2)) = 2^(3s+1) − (18s² − 6s + 4).

In the range 3 ≤ s ≤ 13 the core is optimal if and only if s ≥ 6. The quantifier is bounded. Nothing in the finite certificates proves optimality for every s ≥ 14.

| s | n | Missing sets forced | Maximum |
|---|---|---|---|
| 6 | 19 | 616 | 523672 |
| 7 | 22 | 844 | 4193460 |
| 8 | 25 | 1108 | 33553324 |
| 9 | 28 | 1408 | 268434048 |
| 10 | 31 | 1744 | 2147481904 |
| 11 | 34 | 2116 | 17179867068 |
| 12 | 37 | 2524 | 137438950948 |
| 13 | 40 | 2968 | 1099511624808 |

For s = 3,4,5 give s−2 designated points weight two and all remaining points weight one. The total weight is 4s−1, so taking sets of weight at least four is feasible. The resulting sizes 884, 7936 and 65116 exceed V(s) by 8, 12 and 4. Strict improvement suffices for the negative direction.

## Reproduction

Run bash verify_transition.sh using Lean 4.36.0 and Python 3.10 or later. Only the standard library is needed. Range.lean proves attain for all positive s and beaten for s = 3,4,5. Transition.lean combines the existing 19-point result with the remaining upper certificates in exact_range and transition. Valid uses lists of distinct natural masks below 2^n. Free excludes s distinct, mutually disjoint masks, including the possible use of the empty set.

The source lists data/coreN.json are arrays of groups, each a list of subsets in one-based coordinates. The search used the shifted inequality approach in generate25.py. For 22, 31 and all larger instances here an integer optimization over the support of the dual removed fractional weights. The original optimizer and any rounding decisions are outside the trusted proof. The emitter explores repetition counts, allocates consecutive labels by increasing deadline and encodes at most four shifts per output set. The kernel checks the resulting paths, disjointness and inequality of all output masks. Hence each group contains a missing source for any shifted feasible family. Disjoint bit signatures prevent a source being charged in two different groups. Signature collisions can cause rejection only. Compression transfers the bound back to every family. Blocks25 now uses 64 low bits for source masks. Each of the four moves uses two six-bit indices. This encoding supports up to 64 points.

For the extension beyond 31, the search kept only inequalities tight on the proposed core family. Any positive dual multiplier on a slack constraint would prevent equality at that family. After the linear solve, an integer solve restricted to the positive support produced disjoint groups. If two masks share a signature for every seed, an unused coordinatewise larger source of the same size can replace an inside source. It shifts down to the original. This repair was used at 37 points. The emitter rebuilds all paths from the final groups.

The general 19-point compression and encoding proofs are reused from this branch's parent work. The families are classical. See Kupavskii and Sokolov, [Families without s-matchings: the other end](https://arxiv.org/abs/2605.00996), Theorem 1, for sufficiently large s at fixed offsets. The finite checks here are independent of that result. No historical priority or uniqueness claim.
