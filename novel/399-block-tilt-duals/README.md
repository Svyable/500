# Trifference: two- and three-coordinate tilt obstructions

This concerns a proof method in the [December 12 trifference preprint](https://zenodo.org/records/25136973). It does not improve the rate bound.

Let \(K_{a,k}(x,y,z)=a^{d(x,y)+d(x,z)-k}\) on ternary words of length \(k\), where \(a\ge1\). Define \(c_k(a)\) as the infimum of \(\sum_i |b_i|\) over all real representations \(K_{a,k}=\sum_i b_i f_i(x)g_i(y,z)\) with both factors bounded by one in absolute value. The second factor can depend jointly on both words. In particular this is not a restriction to factorized choices in individual coordinates.

**Result:** For \(k=2,3\), the right derivative of \(c_k\) at 1 is exactly \(2k\), the same as the product expansion in [the Walsh-tilt draft](../399-walsh-tilt/README.md). The analytic reduction below uses an exact finite integer certificate; the finite check is not Lean-certified.

## Dual certificate

Write \(W_k(x,y)=w_m\), where \(m\) is the number of coordinates agreeing between \(x,y\). For any real vectors \(s,t\) bounded by one,
\[
 \left|\sum_{x,y} W_k(x,y)s(x)t(y)\right|
 \le \max_{s(x)\in\{-1,1\}}\sum_y\left|\sum_xW_k(x,y)s(x)\right|=M_k.
\]
The maximum over \(t\) is the displayed absolute sum (take the sign at each coordinate). Maximizing a convex function of each \(s(x)\) separately needs only the two endpoints. The exact integer checks give
\[
 (k,w,M_k)=(2,(2,-1,0),36),\qquad
 (3,(14,11,-22,-8),2808).
\]
Pair the functional \(F\mapsto M_k^{-1}\sum_{x,y} W_k(x,y)F(x,y,y)\) with the kernel. It has absolute value at most one on each admissible factorized term. The number of \(x\) agreeing with fixed \(y\) in exactly \(m\) positions is \(\binom{k}{m}2^{k-m}\), so the pairing gives
\[
 c_2(a)\ge 2a^2-1,\qquad
 c_3(a)\ge\frac{112a^3+132a-132a^{-1}-8a^{-3}}{104}.
\]
Both lower bounds equal one at \(a=1\), with right derivatives 4 and 6. The coordinate product of the existing Walsh expansion gives \(c_k(a)\le a^{2k}\), so the derivatives are exact.

## Why this does not bootstrap to four coordinates

The normalized two-coordinate functional does not tensor. On four coordinates use the sign \(+1\) if \(x_0=x_2\), and \(-1\) otherwise. The paired operator \(W_2\otimes W_2\) gives a vector of absolute sum 1944, exceeding \(36^2=1296\). To see it without search, summing over the inactive digit in each block gives the three-by-three matrix \(C=3J-5I\). The active two-digit sign matrix is \(2I-J\); applying \(C\) on both sides gives \(50I-22J\). Its absolute sum is 216 and the two inactive output digits multiply this by nine.

This rejects the tensorized witness only. It does not determine the four-coordinate optimum, and it leaves code-dependent or genuine cross-coordinate improvements open.

## Replay

```sh
g++ -O3 -std=c++17 check_duals.cc -o /tmp/check-trifference-duals
/tmp/check-trifference-duals
```

The program checks 512 two-coordinate sign vectors and all 67,108,864 three-coordinate sign vectors modulo global sign reversal, plus the explicit four-coordinate tensor counterexample. All arithmetic is integral. A separate Gray-code update enumeration returned the same three-coordinate maximum.
