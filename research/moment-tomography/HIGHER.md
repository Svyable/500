# Higher moment rectangular ambiguity

This successor of the exact 7×7 boundary proves the general equivalence:
a binary m×n grid has a nontrivial collision of all row/column moments of
orders 0,…,k−1 if and only if each axis separately has a nonzero ternary
vanishing-moment vector. Necessity uses a nonzero signed difference cell;
sufficiency is the positive and negative parts of the outer product.

The one-dimensional minimum-degree height-one problem is classical:
Peter Borwein and Michael J. Mossinghoff, *Polynomials with height 1 and
prescribed vanishing at 1*, Experimental Mathematics 9(3), 2000, 425–433,
[primary paper and Table 1](https://www.cecm.sfu.ca/~pborwein/PAPERS/P153.pdf).
See also Viviana Ghiglione (2019), cited in README.md, and T.J. Barton’s
8×8 everywhere-complementary example cited there. No priority claim, no
donor proof copied. The higher-order theorem concerns ordinary binary grids,
not the everywhere-complementary subproblem.

## Exact lower certificates

The weight w(i)=Σ_{d<k} 16777216^d i^d is a linear combination of moments.
Every vector with zero low moments has zero weighted sum. No converse about
the encoding is needed. The certificate recursively generates all nonzero
ternary assignments on each half; a nonzero assignment that gives key zero
is explicitly retained. Negate the right keys, concatenate, sort using a bounded structurally recursive permutation-preserving merge, and check
absence of zero and strict consecutive inequalities. A proof of completeness
of the generator and soundness of the sorted-list check shows that the
certificate excludes every nonzero ternary vector. The arithmetic tests run
through Lean's kernel, not an external trusted oracle.

For k=4, n=11 the halves have at most 242+728 nonzero assignment keys.
For k=5, n=15 they have at most 2186+6560. The separate integer witnesses
at n=12 and n=16 are the classical height-one switches. Zero extension
transports the sharp thresholds to all rectangles when the certificates pass.
