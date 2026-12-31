# Finite equal-radius book geometry — unverified source checkpoint

This standalone candidate is a **finite construction layer**, not a proof
of the asymptotic upper constant, or a resolution of the original
Erdős #80 or #600. It leaves the existing exact-quarter and lower-bound
stacks untouched.

Source: Daniel Seijo, EPAD submission 7uxb8r; mathematical proof
[§3](https://github.com/palmentropyc/erdos-80/blob/1f9c0762bda4d153a2b9624e17957b699d4f60a0/PROOF.md).
The donor had no license file available to us, and no donor code was
copied or executed. Fox–Loh [arXiv:1106.0290](https://arxiv.org/abs/1106.0290)
is the prior lattice-book method. Source-side proof is independently
written.

For one finite integer sphere A, two tagged copies A,B and just the
admissible-sum third class C, all three edge types are triangle-covered.
For a fixed eligible AB edge (a,b), the triangle c gives e=c-a-b.
The two equal-radius constraints imply
`2 dot(a,e) = 2 dot(b,e) = -normSq(e)`, hence e is perpendicular
to a-b. The inner product band for (a,b+e) is equivalent to
`normSq(e) ≤ 2(w+dot(a,b))` under the original AB edge condition.
Conversely any e in this local offset set gives c=a+b+e in C.
The finite image is injective, so its cardinal is the exact book size.
The lower face dot(a,b)=-w therefore gives exactly one page, c=a+b.
The upper face gives the uniform cap 4w; it can attain that cap.

The checked source candidate also injects the AC and BC page sets into
any supplied finite lattice ball covering offsets of squared norm ≤4w.
No need to assume an independently selected representative for each sum:
the equal sphere gives the same inner product for every decomposition.

Controls (independent JS integer-vector enumeration; not kernel proof):
* Four radius-squared-2 corners (±1,±1), w=1, a=(-1,-1), b=(-1,1):
  uniform cap 4 permits two offsets {0,(2,0)}, precise cap 2 permits one.
* Four unit axes, w=1, a=b=(-1,0): four pages, including e=(2,0)
  with norm squared 4.
* Unit axes at w=0: including *all* sums incorrectly permits c=0 for
  a=(1,0), b=(0,1), with normSq(e)=2>0. Admissible sums exclude zero.
* Unequal A={0,(1,0),(-1,0)}, w=0: c=0 is an admissible sum but edge
  a=(1,0), c=0 has no page.
* Independent root check: 36 shells, 98,636 eligible AB edges,
  302,114 triangles, 21,046 lower-face singleton books,
  77,590 strictly improved numerical caps. These are arithmetic tests,
  not a substitute for Lean.

**Verification outstanding.** This commit adds source and notes only,
no workflow or public branch. The target environment is Lean/Mathlib
v4.36.0, Mathlib pin fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
A later scoped verification should compile the source warning-fatal,
audit every public theorem for standard-only axioms and replay the
exact module independently. Existing `research/erdos-80-counting`,
`research/erdos-80-edwards`, `research/erdos-80-hst` and
`research/erdos-600` are separate finite models; no modifications.
