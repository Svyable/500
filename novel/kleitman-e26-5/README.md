# Five disjoint members on 26 points

The certificate proves e(26,5) = 67,058,096. Its extremizers are exactly the copies of the three-marked-point family P. This treats m = 5 in the Chi–Wang candidate list. Priority remains unconfirmed.

## Verification

Use Lean 4.36.0 and Python 3.10 or newer. Run `bash verify26.sh` here. The script uses the version of the 21-point proof in this checkout. It specializes the dimension, weights, number of rows and minimal outsiders. It checks all generated paths and row labels in Lean, replays the modules with leanchecker and audits dependencies. The generator is untrusted. The top declarations are K26.e26_5 and K26.e26_5_unique. For just the two independent finite checks run the following.

    python3 -O unique.py
    python3 -O replay.py 5 26.txt

The certificate SHA-256 is 6ceb2c4fe7db996a6a876c7b14c359ec7e1d14343d79ffa49496a18fefe9352d.

## Certificate

Assign weight two to three points and one to the other 23. All sets of weight at least six form P. Their number is 2^26 less the sum over j = 0,1,2 of C(3,j) times the number of subsets of 23 ordinary points with size at most 5−2j. This subtracts 50,768. Five disjoint members would require weight 30 from a ground set of weight 29.

After replacing the empty set and shifting, each line of 26.txt forces a distinct omission. The format and proof are the same as in the 21-point directory. The 50,767 rows use 129,710 nonempty triggers without sharing any between rows. Each line permits five nonempty disjoint downward shifts with repetitions of triggers allowed. Add the empty set to obtain the matching upper bound. The final gap disappeared by changing the assignment of triggers. A proposed row with just one competing row can displace it, transferring the search to a different outsider. Only the final packing is needed for verification.

At equality every unused nonempty mask is present and each row has exactly one absent trigger. A hypothetical outsider of size 1 through 5 would force, respectively, one of masks 1, 3, 11, 57 or 248 by shifting. Propagation from each assumption yields a contradiction.

## General result

K21.General.reduce covers every m ≥ 3 and n = 5m+1. Every family with no five disjoint members reduces to a shifted family of the same size without the empty set. If the reduced family is the threshold family for some three marked points then so was the original.

In a nontrivial shift ending in a copy of P, one moved set has weight m and its image has weight m+1. The destination point has weight two and the source point weight one. Suppose an opposite orientation persists at the boundary. Outside the two offending sets choose a common set of weight m−1. It must extend in at least one orientation. This gives two disjoint sets of combined weight 2m+1 covering both exchanged points. The remaining weight is 3m+3, including at most two heavy points. We can extract two ordinary blocks of m+1 points successively because 2m+2−4 ≥ m+1. The remainder weighs m+1. All three avoid the exchanged points and were present before shifting, a contradiction. Thus the whole shift reverses by a single relabeling.

The general upper bound and shifted classification beyond the checked dimensions are still required.
