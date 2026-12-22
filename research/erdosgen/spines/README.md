# ErdősGen: five reusable proof mechanisms

These are research infrastructure, not claims of closure of the linked conjectures.
Lean 4.36.0, without Mathlib. The modules use no admissions or custom axioms.

## Private pages and the parity zip

For a trifferent three-coordinate code, form its tripartite pair-shadow.
Trifference is equivalent to exact triangle closure and the private-page
condition: if two distinct words share two coordinates, their opposite
coordinates occur nowhere else. Under the no-private-symbol premise this
becomes an edge-disjoint exact triangle decomposition (the induced-matching
view of a Ruzsa–Szemerédi graph).

A single fresh-color word can extend such a core exactly when the old row
and column palettes are disjoint. For a whole fresh-color matching one also
needs the rectangle on its endpoint sets to contain no old edge.

In the standard Boolean level construction, even q=2s has one side of degree
s+1 and one of degree s. Take two disjoint copies, swapping sides in the
second. Complementary palettes between the low-degree sides identify a
fresh-color matching. This recovers the odd q+1 balanced Boolean layer.
For odd q all palettes have size (q+1)/2, so no fresh-color cell exists.
The checker tests q=3 through 10; the general extension criterion is Lean,
the general Boolean cardinality application is written, not a Lean endpoint.

## Prefix seams

Finite walks of rooted paths whose adjacent labels are prefix-comparable
and have depth at least d preserve a common depth-d prefix. A prefix switch
therefore forces either a shallow label or incomparable adjacent labels.
Incomparable descendants cannot meet. This is an abstract walk result;
the passage from finite closed interval covers to overlap walks and the
applications to Wirsing and repair trees are not yet formalized here.

## Multiplicative fiber capacity

Pairwise coprime tags p_i dividing N, all coprime to a fixed divisor q of N,
satisfy q * product(p_i) | N. If A < p_i^2 and the list is nonempty,
then A^k q^2 < N^2. This capacity permits collisions in a finite shadow
without making a false injectivity claim. The arithmetic transport lemma
shows 3*(b mod p)<a for 0<p<b<a and p|a-b. The greedy-owner adapter for
Erdős #460 and scale amortization remain open.

## Paper-only follow-ons

For a multiplicative subgroup M of units modulo e, stratify h != 1 by
d=gcd(h-1,e); let t_d be the stratum size. The differences B(h-1) are
injective exactly when reduction of M modulo e/d is injective for every
nonempty stratum and the normalized (h-1)/d occupy distinct cosets of the
image of M. In particular |M| t_d <= phi(e/d). This may sharpen #481
multiplier tests. For odd e, a nontrivial kernel modulo rad(e) would yield
a prime-order p element congruent to 1 mod e/p, contradicting that
capacity. Even e=8, M={1,3} is a counterexample to the radical extension.

For an integer rank-r matrix A, the gcd of maximal minors is its
saturation index; rank loss s_p modulo p forces p^s_p to divide
that index by Smith normal form. Distinct primes multiply. In Wirsing's
cubic rank-three packet this improves the primitive-normal upper bound
by the accumulated index, but a theorem forcing enough rank loss is absent.

## Reproduce

Run `bash replay.sh` with Lean 4.36.0 and leanchecker on PATH.
Python checks are separate finite evidence. No novelty claim for classical
shadow/Boolean graph constructions or standard Smith normal form facts.
