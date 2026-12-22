# Search below the 27-term construction

This branch records finite evidence. The merged [Lean theorem](https://github.com/Svyable/500/blob/8df15b64a5a9ebf67dd5bd6842b1c7ff46965aa3/research/four-bias/Twenty.lean) proves 20. Neither the translation below nor the solver verdicts are checked in Lean.

Run with Python 3.12 and ortools==9.15.6755. Use `python Search.py 21` or `python Search.py 22`. The argument N is an **upper** limit. Any genuine counterexample of size at most N would survive in at least one case. Only INFEASIBLE excludes a case. The initial control fixes the triples and quartics of composed NAE at budget 27 and must be feasible.

## Reading the log

In the positive branch entries are (branch, N, A, Z, k), with an extra final index for the split described below. In the negative branch they are (branch, N, k). Each is followed by status, seconds in the solver, and branch count. The entry at 27 is a control. In the positive model the array called u in Python is the support mask. The first level coefficients called u below are expressions passed to charge.

The unresolved step for a kernel proof is to verify the reduction and replay infeasibility with checked certificates. This experiment does neither. The upper bound of 27 is backed by the composed NAE example in Lean.

## Results

The [21 run](run21.txt) excludes all 17 cases in this model. The [22 run](run22.txt) uses the same model with one of the 17 cases split into five. All 21 subproblems returned INFEASIBLE. The latter log collects individual runs, with the same constraints also used in preliminary scripts. Elapsed times depend on load. The evidence suggests a minimum of at least 23. This leaves 23 through 26 to test before the explicit upper endpoint.

## Two corners

Normalize as in [Support.md](../four-bias/Support.md). Write a and b for indicators of zero pairs at the origin and at the opposite corner. Write t and r for values on triples at the two corners. Let z indicate zero opposite singles and write A and Z for the sums of a and z. We have A+Z ≤ 3. For an array, brackets denote summing over subsets and subscripts summing over supersets. For example a[T] counts failed pairs in T, while q_T sums quartic weights through T.

Use the integral Walsh coefficients of g = 8(1−2f), with u, p, v, q the coefficients on levels 1, 2, 3, 4. The fourth differences at either corner give, for each four-set D,

    2 ≤ t[D] + a[D] − q(D) ≤ 3,
    2 ≤ r[D] + b[D] − z[D] − q(D) ≤ 3.

Taking mixed differences in the Walsh expansion gives the following identities. At a triple T the signed and unsigned equations are v(T)+q_T = 2(t(T)+a[T]) and −v(T)+q_T = 2(r(T)+b[T]−z[T]). At a pair ij they are p(ij) + v_ij + q_ij = 4(1+a(ij)) and p(ij) − v_ij + q_ij = 4(1+b(ij)−z_i−z_j). Thus

    v_ij = 2(a(ij)−b(ij)+z_i+z_j),
    p(ij) = 4+2(a(ij)+b(ij)−z_i−z_j)−q_ij.

The sum of v is 2Z, so summing the pair identities gives sum b = A+5Z. Summing at a fixed i gives v_i = a_i−b_i+7z_i+Z. At a singleton the odd and even sums are u(i)+v_i = 4z_i and p_i+q_i = 8−4z_i. Substitution gives

    u(i) = b_i−a_i−3z_i−Z,
    q_i = 12+a_i+b_i−5z_i−Z.

## Active coordinates

By the [energy identity](../four-bias/Equality.lean), the budget C = N−18−2A−binom(A+Z,2) bounds the sum of the following costs from above.

* Each first or second coefficient h costs h(h+1)/2.
* Each third coefficient h costs h(h−1)/2.
* Each nonzero fourth coefficient h costs (h−1)(h−2)/2.

Here C ≤ 4. The cost therefore puts first and second coefficients in [−3,2], third coefficients in [−2,3] and nonzero quartics in [−1,4]. The first four-set inequality further gives q ≤ 2+A. Let L be the sum of absolute odd coefficients. Integrality gives L ≤ sum of odd squares ≤ 4Z+2C, since the first and third sums are −2Z and 2Z. The odd part O = (g(x)−g(complement x))/2 takes only 0 and ±8. If L < 8, O vanishes identically.

Call a coordinate active if some nonzero odd coefficient uses it. Flipping an active coordinate changes O somewhere by at least 8, by uniqueness of the Walsh expansion. The absolute incident odd weight is therefore at least 4. Summing these incidences gives at most 3L−4Z since singleton absolute weight is at least 2Z. This explains the active count bound in the script.

At each bad opposite singleton i, O({i}) = −8, so i is active. Adding **any** inactive coordinates to {i} keeps f equal to one. Thus t({i,j,k}) = 1 for inactive j,k. Taking a third difference on any inactive triple T in this constant slice also gives t(T)+a[T] = q(T ∪ {i}).

## Coverage and signs

For each eight-set W, the Walsh coefficient of g² at W vanishes. Only disjoint quartic pairs can contribute. Consequently the sum of q(D)q(W minus D) over unordered partitions into two four-sets is zero.

For nonnegative q this forces intersecting support. The sum of q is 27+A−Z > N, so choose a set E of weight at least two. Relabel the Z marked coordinates first and split by k = |E ∩ marked|. Within each of the four resulting classes order by activity and the two incident pair counts. These statistics travel with coordinates under relabelling.

For N = 22, A = 0, Z = 1 and k = 0, further split by the number of active points of E. This is the final index, ranging from 0 through 4. Within each class use the indicator of a failed opposite pair with the unique marked vertex as an additional ordering key. This counts all possibilities because the marked vertex is fixed under the permitted permutations.

Any negative coefficient costs at least three credits. Hence there is exactly one, of weight −1, and A = 0. Z = 3 is impossible by cost. At Z = 1 the remaining odd budget gives L ≤ 6, impossible. At Z = 2 no slack remains for the lower levels. The four positive triples and four negative singletons must all contribute −1 to O at each of the two marked singletons. All four triples then contain both marked coordinates. A pair formed from one marked coordinate and the third point of one such triple has v_ij = 1, contradicting evenness.

This leaves Z = 0. The odd part vanishes, so both pair arrays are zero and both triple arrays agree. The first four-set inequality gives q ≤ 2. Some positive coefficient must be 2. Fix the negative edge and one double, splitting by their intersection size 0 through 3. The signed search retains the eight-set identity, the first four-set inequality, q_T = 2t(T) and q_i = 12. Dropping the other constraints can only enlarge its feasible set.

## A converse for arbitrary support sizes

[General.py](General.py) is a separate model without the low-budget case split. It allows **both signs**. For fixed A, Z and an upper support limit N it suffices to retain the binary layer data, the fourth inequalities, the two triple equations defining v and q_T, the v_ij and q_i equations, and the totals for a, b, z, q. The bound −3 ≤ q ≤ 2+A is immediate from the first fourth inequality. Within the two z classes, sorting by a fixed key combining the incident a, b and support counts is harmless. The following is a written proof of sufficiency.

Construct a multilinear polynomial F by assigning coefficients in increasing order of size

    0,  1,  −1−a(ij),  t(T)+a[T],  −q(D).

Then F has the requested values on the first four layers (sizes 0 through 3). On layer four the value is t[D]+a[D]−q(D)−2 and belongs to {0,1}.

To check the other half, expand G(x) = F(1−x). Each coefficient on a set S is the sum of coefficients of F over supersets of S, multiplied by (−1)^|S|. Write Q = 27+A−Z. Summing v_ij gives 3 times the sum of v, so the sum of v is 2Z. Consequently the cubic coefficients of F sum to Z+2Q, since twice each equals v(T)+q_T. Thus G has constant term

    9−36−A+Z+2Q−Q = 0.

At a singleton i the coefficient is

    7 + a_i − (v_i+3q_i)/2 + q_i = 1−z_i,

using v_i = a_i−b_i+7z_i+Z and the q_i equation. At a pair ij it is

    −1−a(ij) + (v_ij+2q_ij)/2 − q_ij = −1−b(ij)+z_i+z_j.

At T it is q_T−t(T)−a[T] = r(T)+b[T]−z[T]. The quartics are unchanged. Evaluating G now gives the opposite singleton, pair and triple data exactly, and its fourth values are r[D]+b[D]−z[D]−q(D)−2. The radius-four balls about opposite corners partition the nine-cube. This proves F is Boolean everywhere. The polynomial has the specified quartic support. No implicit higher-layer completion is required.

Run `python General.py 26 0 0 60` for one case with a 60-second limit. The arguments are N, A, Z and seconds. UNKNOWN exits with code 2 and carries no mathematical information. A feasible output is reconstructed and evaluated on all 512 inputs before printing the nonzero monomials. Use `python TestLift.py` for the composed NAE test, including rejection at 26 and after removing one quartic. This converse and these experiments are separate from the Lean theorem.
