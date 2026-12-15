# Dilation thresholds for finite shapes

Write w for the maximum offset and N = 2^w. Assume the pattern contains 0 and a positive offset. For positive p,q and any admissible growing exponent schedule, some positive dilation is achievable precisely when

    p m < q |T|

for every m from 1 through N and every set T of residues meeting each cyclic translate of the pattern. Thus the cutoff is the minimum of the rational numbers |T|/m. Equality fails. The same finite test works for every schedule.

## Proof for review

A failing cyclic test repeats to obstruct arbitrarily long intervals of lengths divisible by m. Conversely, represent deletions by ones in an infinite binary word meeting every translate. Among the first N+1 starting positions, two length-w windows agree. The intervening segment can be repeated periodically even if it is shorter than w. Every translate still meets a one. It can also be erased without breaking coverage. Each erased segment of length m contributes at least one unit of slack q |T| − p m. After erasing repeatedly, the remainder has length at most N. This gives the finite_loss inequality in Periodic.lean and an explicit sufficient witness length p N² + N + 1. The existing dilation theorem converts the witness into the desired universal tests.

## Independent calculation

Run `python3 periodic.py 11` to reproduce four.csv. The 87 rows are primitive shapes {0,a,b,c} through c=11, taking the lexicographically first representative under reflection. Periods shown need not be minimal. Run `python3 periodic.py 2 7 10` to print the 14/45 example with the full integer potential.

Each state encodes w successive bits, oldest first from the low bit. Append a bit only if the resulting window meets the pattern. Charge the bit leaving the window. For candidate density r/s the verifier checks every edge x → y of weight b against

    potential[y] ≤ potential[x] + s b − r.

Summation around a cycle proves the lower bound. An explicit cyclic deletion word attains it. An independent powerset scan checks spans up to four. The Python results are computational. The Lean criterion does not depend on Python or certify the individual CSV entries.

For background on the classical periodic covering argument see [Bollobás, Janson and Riordan](https://doi.org/10.1002/rsa.20346). The contribution here concerns the explicit finite loss and transfer to the repository's universal tests. Priority unaudited. Fixed spacing and actual prime shifts are separate questions.
