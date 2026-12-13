# Sharp repeated-sum obstruction (Erdős 840 / 864)

Scope: an independently stated finite free variant, not a solution of either main problem. The restricted pair-sum chain is elementary; no literature priority is claimed. No third-party proof source copied. AI-assisted.

Let A be any subset of the integers. A repeated sum is one with two distinct unordered representations, diagonal pairs allowed. Suppose A contains r>=2 starts x_0<...<x_(r-1) of one positive shift d: both x_i and x_i+d belong to A. Then at least 2r-3 distinct sums have repeated representations in A+A.

Proof: for i<j, x_i+x_j+d is repeated, via (x_i,x_j+d) and the sorted pair (x_j,x_i+d). The latter has a strictly greater smaller summand. The following 2r-3 sums are strictly increasing:
- x_0+x_1+d,...,x_0+x_(r-1)+d;
- x_1+x_(r-1)+d,...,x_(r-2)+x_(r-1)+d.

The bound is sharp for every r>=2: A=[0,r] intersect Z and d=1 have precisely r starts and precisely the repeated sums 2,...,2r-2. Every sum in that interval has the two representations (floor(s/2)-1,ceil(s/2)+1) and (floor(s/2),ceil(s/2)); no sum outside the interval can have two sorted representations. Positive shift is essential (A={0,1}, d=0).

Exact Lean statement: RepeatedSumChain.popular_shift_repeated_sums uses an injection Fin (2*r-3) -> Int, all values repeated. RepeatedSumChain.interval_repeated_sum_iff and interval_shift_start_iff certify the sharp family. This encoding does not hide a finite-cardinality or asymptotic premise. The increasing enumeration of the r starts is explicit.

Bridge: when #864 allows at most one repeated sum, a positive shift cannot have three starts. More generally if the number of repeated sums is bounded by q, a positive shift has at most floor((q+3)/2) starts (or at most one). This bounds multiplicities but does not solve #864 or #840.

Sources for context: https://www.erdosproblems.com/840 and https://www.erdosproblems.com/864. Existing Svyable collision-ledger draft PR https://github.com/Svyable/formal-conjectures/pull/43 is related but not imported. The proof uses Lean core only.

Verification: bash check.sh (pinned v4.36.0). The script requires fatal warnings, exact eight axiom reports restricted to propext/Classical.choice/Quot.sound, and finite independent tests in normal and optimized Python. No certification is asserted until a run at the PR head passes.
