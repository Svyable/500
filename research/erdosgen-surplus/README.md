# Positive budgets as sparse surplus coordinates

This is the reusable abstraction of the unit-slack optimization in #438.
Given a finite set of occupied keys K, positive integer weights w, and a
total budget B, the exact identity is

    sum(w) = |K| + sum(w - 1).

Consequently, at most B-|K| keys can have weight greater than 1, and
every subcollection S consumes at most |S| + B-|K|. This is a **shared**
surplus invoice, not one independent budget per subcollection.
The Lean equivalence `allocationEquiv` maps every admissible positive
allocation to its nonnegative excess vector, with inverse adding one
at each coordinate. The search space is preserved exactly, not probabilistically.
It can be stored as the support of at most the slack number of nonzero entries
instead of full dense allocations.

Five named theorems compile warning-fatal with standard axioms and independent
Lean kernel replay. This abstract identity is elementary/classical; no
mathematical priority claim. The real application is #438, where a one-unit
surplus eliminates allocation enumeration. Further applications require the
same positive-weight and global-total hypotheses; this alone does not close
#650, matching, or another open conjecture.
