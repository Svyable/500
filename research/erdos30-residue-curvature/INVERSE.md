# Exact local range test for residue ramps

Follow-on to #369, using the geometric smoothing setup from Aleksei
Voskresenskii's all-N Sidon upper bound (ed78ad7005ea20604655b1de0acbea874f965ca6).
This is a structural checker, not a new upper-bound coefficient.

For positive integer width W, modulus q≥2 dividing W, residue r, and
integer field f(t), write g(t)=f(t)-2f(t-1)+f(t-2). Given a bounded
start interval [L,L+n), the local test is:

* f(t)=0 for t<L.
* On t≡r, g(t) is either 0 or W; decode a start precisely when g(t)=W.
  All decoded starts must be in [L,L+n).
* On t-1≡r, Wg(t)=-(W+1)g(t-1)+g(t-W-1).
* Away from these two residue classes, g(t)=0.

These are necessary and sufficient for f to be a sum of width-W
triangular ramps starting at distinct marks in the specified residue
and interval. **InverseRamp.residue_range_iff** proves the exact
equivalence, with binary list multiplicities. No preimage or right
support is assumed: the proof reconstructs the list directly, then
uses left-zero uniqueness of second difference. The resulting field
also has bounded right support. Global Sidon difference uniqueness is
a separate check on the decoded starts. The scaled short ramp 2K_3
with W=6, q=3 passes the support/binary-start tests but fails the
expiry test, both facts kernel-proved.

## Written quantitative diagnostic (not a Lean endpoint)

For integer Sidon marks A, k=|A|, integer distances multiplicities C_d,
and normalized centered residue fields U_r=F_r/W-F/(qW), the discrete
first derivative has exact squared energy

    sum_r ||Delta U_r||² =
      (1-1/q)(1+1/W)k
      - (2/W²) sum_{d=1}^W d(1_{q divides d}-1/q) C_d.

Indeed Delta K=W delta_0 - 1_[1,W]; its lag-d autocorrelation is
W(W+1) for d=0, -d for 1≤d≤W, and zero beyond. Keep just pairs in
the same residue and subtract 1/q of the scalar energy. Since
C_d≤1, summing the negative terms and using ||Delta U||²≤4||U||² yields

    sum_r ||U_r||² ≥ (1-1/q)/4 ((1+1/W)k - 1/q - 1/W).

This is an order-k separation from the **uniform** decomposition,
not a saving against the actual nonuniform clipped Gram optimizer.
In fact the full formal C_d=1 ledger already gives first-derivative
energy (1-1/q)((1+1/W)k-1/W); O(k) missing distances change that
statistic by at most 2k/W. Do not treat it as a coefficient gain.
The exact identity and bound were checked by integer controls on
20,562 nonempty Sidon instances, not formalized in this module.

## Verification
Lean 4.36.0 warning-fatal build, twelve audited declarations,
standard axioms only, leanchecker replay, deliberately reversed expiry
control rejected; independent Python controls in inverse_controls.py.
No claim of independent literature priority.
