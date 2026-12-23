# Scope and priority audit

Checked 21 December 2026; reconciliation and Allen credit added 22 December 2026. The two Lean claims are in the namespace UnitGap.
The contribution to assess for priority is the **combination** of a strict
improvement at every budget from five, explicit quadratic order, every larger
order, degree at most seven and a coefficient difference of one.

## Prior work

* [Aliste-Prieto, de Mier and Zamora, Discrete Mathematics 344 (2021),
  112255](https://doi.org/10.1016/j.disc.2020.112255),
  [preprint](https://arxiv.org/pdf/2002.08186#page=9). Theorem 12 already
  separates consecutive truncations by a crossed bridge for every budget
  from two. Equation (21) and the degree-four calculation on page 10
  even give unit coefficients for their construction. The term containing
  the part of size n(k)+n(l)-1 cannot come from the second product since
  n(k), n(l) are at least three. The lowest-degree factors from P_k and P_l
  are monomials of coefficient one. Thus neither the bridge nor a unit
  coefficient in isolation warrants a priority claim. Proposition 14 gives
  the exponential upper bound. Conjecture 15 proposes equality.
* [The same authors' earlier Prouhet–Tarry–Escott work](https://www.sciencedirect.com/science/article/pii/S0012365X16303077)
  gives a different source of restricted-polynomial collisions.
* [Svyable/500 #307](https://github.com/Svyable/500/pull/307) already
  records the small seeds and failures at budgets five and six.
  [#309](https://github.com/Svyable/500/pull/309) gives a quadratic bound
  for subcubic trees and refutes a tail. The present constants use a
  different degree bound. The mixed construction and written argument
  precede this Lean port at [9f398e0](https://github.com/Svyable/500/commit/9f398e05d404d46e99c4a1c24834c189aaa92626).

* [Ashton William Allen, "Minimal trees with equal restricted
  U-polynomials", November 2026](https://www.ashtonwilliamallen.com/research)
  is earlier and must be credited first for the large-budget refutation:
  unreviewed, it reports two trees on 189,905 vertices sharing the
  restricted U-polynomial at k = 30 (against the conjectured minimum
  196,606) and a counting bound Phi(k) = O(k^4 (log k)^2), so Conjecture 15
  fails for all large enough k. That claim is not replayed here and its
  threshold is not explicit. It does not, as stated, give an explicit
  threshold at every m >= 5, a unit coefficient gap at m + 1, degree at
  most seven, every order from a quadratic threshold onward, or a Lean
  certificate. Accordingly **no first-refutation or priority claim is made
  for this package**; the claim to assess is only the explicit, certified
  combination above, and even that remains subject to Allen's earlier
  large-k priority if his argument verifies.

A web and arXiv search for restricted U-polynomials, smallest trees,
Conjecture 15, coefficient separation and counterexamples found no other
external source establishing this combined explicit result. The search is
neither an exhaustive citation census nor evidence of historical priority.
No human review or endorsement by the conjecture's authors is implied.

## Reconciliation: one lead package (22 December 2026)

This every-budget package (#317) is the single lead package for
Conjecture 15 in this repository. No third variant is to be opened; new
work either strengthens this package or is recorded as a specialization
of it.

| Package | Range | Order bound | Degree | Separation | Model / status |
|---|---|---|---|---|---|
| **#317 (lead)** | every m >= 5 refuted; theorem for m >= 2 | every n >= N(m), N(m) <= 27/40 (m+2)^2 - 2/3 | <= 7 | unit gap at m + 1 | inductive rooted-tree model, Lean 4.36.0, base `main`, self-contained |
| #309 (specialization, retained draft) | every m >= 13 refuted | Phi(m) <= v <= 4(m+1)^2 + 1 for m >= 1 (511-vertex pair covers m = 13, 14; the quadratic bound alone beats the prediction from m = 15) | <= 3 (subcubic) | agreement through m only in the headline | ordinary unrooted model, Lean 4.19.0, stacked on #297/#301, distribution snapshot only |
| Allen (earlier, external) | k = 30 explicit; all large enough k | 189,905 at k = 30; Phi(k) = O(k^4 (log k)^2) | not stated here | agreement through k | unreviewed, not replayed, no Lean certificate |

Why #317 leads: it is the only package that simultaneously gives the
explicit threshold m >= 5, every larger order, and the unit gap, and it
lands on `main` without the #297/#301 stack. What #309 still owns, and
#317 does not claim: subcubic (degree <= 3) ordinary unrooted trees.
Merging #317 therefore does not supersede #309's subcubic theorem; #309
stays a retained draft specialization and is not merged as a competing
lead, and its Palomar snapshot is not submitted from this reconciliation.

Exact wall: neither package has a Lean equivalence theorem to Mathlib
`SimpleGraph`; the graph interpretation is the prose dictionary below
(#317) and in #309's `ORDINARY.md`. Unrestricted Stanley (full
U-polynomial / chromatic symmetric function distinguishing trees), the
exact values of Phi(m), and human review all remain open. Allen's
earlier large-k claim, if verified, owns first refutation for large k;
this package's contribution is explicitness (m >= 5), the unit gap,
every-order extension, and machine certification.

## Formal dictionary

The statement uses finite trees as unordered forests of children under one
root. A dot is one vertex. Glue identifies the roots of disjoint copies.
Stem creates a new root and edge. This is a presentation by constructors,
without labels or a Mathlib SimpleGraph dependency. A tree with e edges has
e+1 vertices. The degree at a glued root adds. A stem increases the old
root degree by one and introduces a degree-one root.

RootIso is generated by commutativity, associativity and the empty forest
at every vertex. These give all reorderings, since branches can be flattened
and adjacent branches swapped. A rooted graph isomorphism pairs the branches
at its root and restricts to rooted isomorphisms there, giving this relation
by induction. Conversely each move preserves the rooted graph. An unrooted
isomorphism can first be aligned at a root by moving along the path to its
image. At each edge its two sides are rooted trees and the move is exactly
Iso.slide. This explains the conventional graph interpretation. There is no
separate Lean equivalence theorem to a particular external graph library.

Mask assigns one Boolean per stem, with Cartesian product on disjoint edge
sets. The theorem once counts each assignment once. The function parts
computes component sizes recursively. Only root components can merge across
a glue. A deleted stem closes the child's component, leaving the new root
alone. Theorem pieces verifies the total order and number of components.
Theorem semantics identifies the proof's evaluator with maskCoeff, which
counts a component histogram after exactly k edge deletions. Theorem
invariant shows this count survives root slides and all forest rearrangements.

## Verification

Read the definitions through Separation at the start of Challenge.lean.
Both modules retain proofs to avoid admissions even on the statement side.
This makes the Challenge longer than the recommended size. It is a reordered
presentation of the same argument, not a second mathematical proof.

Run bash verify.sh on the pinned toolchain followed by lake comparator and
python3 check.py. Comparator requires a functioning bubblewrap environment.
The control drops a multiplicity from the order-eleven seed and requires
Lean to report a false equality. Acceptance by Palomar is a separate step.
