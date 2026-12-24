# Scope and priority audit

Checked 21 December 2026; reconciliation and Allen credit added 22 December 2026; status updated 23 December 2026 after #317 merged. The two Lean claims are in the namespace UnitGap.
The contribution to assess for priority is the **combination** of a strict
improvement at every budget from five, explicit quadratic order, every larger
order, degree at most seven and a coefficient difference of one.

## Prior work

* [Ali Romman, aliromman/math #7](https://github.com/aliromman/math/pull/7),
  merged 26 November 2026 (commit
  [8ac612a](https://github.com/aliromman/math/commit/8ac612a6ed771a5a0fc99384f7d038431a96f6c8),
  `conjectures/RestrictedUMinimum/`), is earlier and must be credited first for the
  refutation at every m >= 5. It proves in Lean, against Mathlib `SimpleGraph`
  isomorphism and with the standard axioms, a 32-vertex pair at m = 5, a nonisomorphic
  pair below the conjectured minimum for every m >= 5 (`pointwise_counterexample`) and
  Phi(m) <= 3(m+1)^2 (`quadratic_bound`). It uses the same two-exchange determinant
  argument, and its tabulated pairs for m = 5, 6, 7, 8 are isomorphic to the pairs built
  here. Relative to it, this package adds only the balanced construction carried to every
  m (orders strictly smaller for every m >= 10, e.g. 90 against 171 at m = 10 and 194
  against 683 at m = 15), the unit coefficient gap at m + 1, maximum degree at most seven,
  and every order from the threshold onward. It has a graph-library bridge that this
  package lacks. Unreviewed.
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

An earlier version of this audit said that a web search found no other external
source. That was wrong: Romman's refutation above was public four weeks before this
package. Further sources may exist; the search is not a citation census.
No human review or endorsement by the conjecture's authors is implied.

## Reconciliation: one lead package (22 December 2026)

This every-budget package (#317) is the single lead package for
Conjecture 15 in this repository. It merged to `main` on 23 December 2026
04:34 UTC (merge commit `183b7c8053c77f793c565248782849fcc79b8745`, head
`2995cb6`). No third variant is to be opened; new work either strengthens
this package or is recorded as a specialization of it. The retained
drafts #307 (seed/bridge input), #297/#301 (ordinary-model stack) and
#309 (subcubic specialization) carry matching reconciliation banners in
their PR descriptions (23 December 2026) and are not competing leads.

| Package | Range | Order bound | Degree | Separation | Model / status |
|---|---|---|---|---|---|
| **#317 (lead, merged)** | every m >= 5 refuted; theorem for m >= 2 | every n >= N(m), N(m) <= 27/40 (m+2)^2 - 2/3 | <= 7 | unit gap at m + 1 | inductive rooted-tree model, Lean 4.36.0, merged to `main` `183b7c8`, self-contained |
| #309 (specialization, retained draft) | every m >= 13 refuted | Phi(m) <= v <= 4(m+1)^2 + 1 for m >= 1 (511-vertex pair covers m = 13, 14; the quadratic bound alone beats the prediction from m = 15) | <= 3 (subcubic) | agreement through m only in the headline | ordinary unrooted model, Lean 4.19.0, stacked on #297/#301, distribution snapshot only |
| Romman (earlier, external) | every m >= 5 refuted | pairs of order 32, 42, 54, 66, 78 at m = 5..9 (same as #317 for m = 5..8), 171 for m = 10..14, Phi(m) <= 3(m+1)^2 | not stated | agreement through m | Lean + Mathlib SimpleGraph, merged 26 Nov 2026, unreviewed |
| Allen (earlier, external) | k = 30 explicit; all large enough k | 189,905 at k = 30; Phi(k) = O(k^4 (log k)^2) | not stated here | agreement through k | unreviewed, not replayed, no Lean certificate |

Why #317 leads: it is the only package that simultaneously gives the
explicit threshold m >= 5, every larger order, and the unit gap, and it
landed on `main` without the #297/#301 stack. Range-wise m >= 5 subsumes
#309's m >= 13; degree/model-wise it does not. What #309 still owns, and
#317 does not claim: subcubic (degree <= 3) ordinary unrooted trees.
Merging #317 therefore does not supersede #309's subcubic theorem; #309
stays a retained draft specialization and is not merged as a competing
lead, and its Palomar snapshot is not submitted from this reconciliation.
Priority label: **no first-refutation claim for either package** — Romman
(26 November 2026) is earlier for the m >= 5 statement itself and Allen
(November 2026, unreviewed, not replayed) is earlier for large k; the
assessable contribution is only the explicit/unit-gap/every-order/
degree-bounded Lean combination, subject to human review.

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
