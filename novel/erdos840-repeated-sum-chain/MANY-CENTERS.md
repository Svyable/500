# Stack 3: many-center reflection packing

Source: merged PR #7 (certified 7ece562c3b0b755157ba6505c0141461fc09f5b8), stacked on certified PR #37 head 5d5792b7154fc7b63290763c64e5a5cd1490952a. No external proof code copied. AI-assisted. Elementary incidence mechanism, novelty priority not established.

Let A be a finite integer set, and R a finite set of q centers containing every repeated sum (two distinct unordered representations, diagonals allowed). Write C_s={x∈A:s−x∈A}.

**Exact target**: sum_{s∈R}|C_s| ≤ |A| + binom(q,2) floor((q+3)/2).

1. Sort each actual common core. Reflect its increasing enumeration via the already certified PR #37 overlap chain. If the common core has r≥2 elements, the 2r−3 distinct repeated sums inject into R. Hence r≤floor((q+3)/2); the r=0,1 boundary is immediate.
2. Count each row (element of A) with m memberships. The excess above one is at most the number of pairs of memberships. Summation gives I≤|A|+sum_{s<t}|C_s∩C_t|.
3. Every pair of different centers has overlap at most the same uniform cap. There are binom(q,2) pairs, yielding the target.

The implementation uses duplicate-free lists, actually sorts the overlap, constructs a finite injection, and counts incidences by recursion. No assumption of independent witnesses or artificial disjointness. The cover assumption cannot be omitted: A=[0,4] and R={4,5} give 9 memberships, greater than 5+2.

**Written downstream deficit transport (not yet Lean):** if R is exactly the set of repeated sums, m_s counts unordered representations of s, delta_s is 1 when s/2 belongs to A and 0 otherwise. Then |C_s|=2m_s−delta_s. Summing 2D+2q=I+sum delta_s, so 2D+q ≤ |A|+binom(q,2)floor((q+3)/2). Here D=binom(|A|+1,2)−|A+A|. The Python replay checks this identity but it must be separately formalized before claiming Lean deficit transport.

For fixed q, this gives D≤|A|/2+O(q³). This does not establish any improved quasi-Sidon constant. Exact main conjectures #840/#864 are unchanged.

Run bash check.sh on the pinned core Lean v4.36.0 toolchain. It checks the donor 8+12 declarations and all 14 new declarations, with warnings fatal and only standard foundational axioms, then independent finite tests in normal and optimized Python. Certification requires observed exact-head success.
