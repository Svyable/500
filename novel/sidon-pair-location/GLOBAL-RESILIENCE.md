# Global Sidon collision budgets and common-deletion resilience

A new quantitative finite variant, stacked on the certified matching/cycle lane (#94, defc9fec6dc473fb85d51749cd6e0bd9ada8dcf1). No external proof copied; AI-assisted. No priority or parent-conjecture resolution claimed.

For a Sidon set A of k distinct old labels and a finite set X of n distinct outsiders, let M(x) count normalized mixed certificates x+a=b+c, b<=c, and let E=sum_X M(x). A certificate determines x uniquely, so E<=k^3. If X is entirely above the old prefix (A written in increasing order), then every mixed head is strictly below both tails and the count of all such slots is (k^3-k)/6. Consequently 6E+k<=k^3. This sharpens the global budget in the exterior regime. The slot count is classical combinatorial counting, not an asserted improvement of the greedy growth exponent.

New common-deletion result: for any positive q, s and t natural, k<=qs, there is a list D of old labels of length <=ts such that, with R the number of x in X for which (A\D) union {x} is Sidon,

    t n <= E + t q^t R.

The statement concerns **individual** insertions into one common retained set, not the union of all released points. Repeated deletion labels are allowed and can be removed. No probability premise. Partition A into q blocks of size <=s; discard candidates with M(x)>=t (at most E/t); every remaining candidate has a repair of at most M(x)+1<=t by deleting the mixed heads and at most one midpoint endpoint. Pad each candidate's list of covering blocks to exactly t blocks. There are q^t possible block words, so one word covers >=|good|/q^t candidates. The proof uses an exact finite pigeonhole bound on actual successful repairs. It works even if none of the original candidates was insertible.

For a cubic-scale sparse maximal Sidon set A subset [1,N] with k<=K*N^(1/3), n=N-k, choose t fixed >2 K^3 (or sufficiently larger for finite small N), then choose q fixed with t/q<epsilon/2, s=ceil(k/q). The theorem implies a single deletion of <=epsilon*k old labels releases >=c(K,epsilon)*N individual candidates for all sufficiently large N. This asymptotic corollary is written; the exact finite inequality and all its combinatorial inputs are the formal target. It is not a claim of simultaneous extension or progress on the original maximal Sidon construction. #156's upper bound has been reported solved (Howe et al., Small maximal integer Sidon sets by finite phase colorings, Nov 21 2026, https://hexagonmath.org/2611.00767v1).

#340 remains open: https://www.erdosproblems.com/340. The actual growth question needs a greedy-specific collision/overshoot saving on forward slots. In a greedy gap [a_k+1,a_{k+1}-1], every point is blocked by the prefix and no midpoint can occur. Our exact forward ledger charges all collision multiplicities once, and the quantile bound shows long cubic-scale gaps have many low-cost repairs after common deletion. This is a structural constraint on hypothetical large gaps, not a contradiction: the greedy rule does not allow deletions. The missing step is a greedy-specific theorem forcing overlap or overshoot of almost all forward slots, to reduce the number of distinct blocked locations to k^(2+o(1)). We do not replace that with the resilience theorem.

The finite implementation uses lists (cardinal statements are read with duplicate-free sets), core Lean 4.36.0, and imports the exact insertion criterion from MatchingRepair. A separate checker exhausts small Sidon sets, candidate lists, and deletion subsets against the bound. All named transitive axiom reports are checked. No external submission.

## Exterior sharpening and exact robust-blocking wall

For X entirely above A, the midpoint is impossible, so a candidate with M(x)<=t needs at most t old labels removed. The same common-deletion proof now gives

    6(t+1)|X|+k <= k^3+6(t+1)q^t R,

with D length <= ts, k<=qs and R individual extensions. In particular, if every candidate resists every deletion of at most t old labels, then 6(t+1)|X|+k<=k^3. A greedy gap only provides the t=0 hypothesis. Uniform robust blocking for t about k^(1-o(1)) would give a quadratic-scale bound on a single exterior gap; this is NOT established for greedy prefixes, and even a bound on individual gaps does not by itself give a quadratic bound on a_k. The exact theorem is a quantitative way to measure the missing hypothesis rather than a proof of it. No claim of asymptotic improvement for #340.
