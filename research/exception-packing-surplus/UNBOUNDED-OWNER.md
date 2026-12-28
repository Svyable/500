# Unbounded local rough first-owner obstruction

Child of #640 exact 5e92d9a7, using actual Erdos460.ProblemSpec at
e80f0ac896f7a3b0f05d271de12e54f2cf6032ae, and the previously certified
FirstOwner interface. No donor source copied.

For any positive integer K and arbitrary lower threshold B, there exist a
single endpoint n, forced-rough b≥max(B,2), and K distinct offsets d≤5b that
are **actually first-owned by b** and rejected under either greedy convention.
Their total reciprocal mass times b is at least K/5. This is an unbounded
relative price even on uniformly bounded target/owner ratio, with a rough
owner, not an arbitrary blocker assignment or a proper owner.

## Proof
Euler prime reciprocal divergence (Mathlib's
not_summable_one_div_on_primes) forces unbounded prime counts in dyadic
shells: a uniform bound on each shell would give a geometric upper bound on
all finite reciprocal sums. Pigeonhole K labels in one class modulo
(K+1)!, taking the shell beyond both B and K+1. Write P for the prime
label product and C_p=P/p.

For each prime q≤5b choose a nonzero residue t modulo q such that
C_p*t≠2 modulo q for all chosen p. When q≤K+1, all label residues are equal
and nonzero, so all C_p residues are equal; at most two residue classes
are forbidden (only zero when q=2). When q>K+1, at most K+1 classes are
forbidden, allowing a choice. Finite CRT lifts these residues simultaneously
to a positive t>5b.

At n=b+Pt the translate n−b is rough at b. For d=b+2p, n−d =
p(C_p*t−2). The cofactor has no prime factor ≤5b; a prime shared with any
earlier e<b, including zero, would be at most d−e≤5b and hence must be p.
But p>b and p cannot divide b−e. Thus the actual first positive owner
is b for every selected target. This proof needs neither a prime number
theorem nor a probabilistic model.

## Exact remaining pointwise wall
This does not prove divergence or boundedness of the full or forced-rough
sum. It only kills a height-free, per-owner constant tariff even after
restricting target/owner ratio and requiring the owner to be rough.
The construction chooses enormous common heights and provides no uniform
divergent source or all-endpoint aggregate bound. A genuine solution needs
to price joint overloaded owners at a **single common endpoint with
height/prime-product coupling**, or find a different uniform source. The
weaker three-label conservation theorem in #640 remains useful on its stated
domain, but cannot be converted to an unrestricted near-owner tariff.
