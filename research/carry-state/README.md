# Carry-state arithmetic and squareclass transfer

An independent arithmetic formalization inspired by [Logvinovich and Perez's IT³
repository](https://github.com/Dr-Logvinovich/IT3-Topological-Periodic-Matrix/tree/10abd0ed6b90dba6eaf038d373315c0a1bf9d0c7) (MIT).
The source suggests finite-state borrow counting and explicit negative regression tests.
This contribution makes **no** claim about a maximum atomic number, nuclear
decay, spectral action, or Collatz orbit convergence.

## Endpoints

- `PeriodicAudit.rail_pair` and `PeriodicAudit.scores_unbounded`: adjacent
  binary rail pairs share a score, and those scores are unbounded.
- `CarryState.dyadic_borrow`: for every non-underflowing subtraction of
  a power of two, the full XOR weight is that of the quotient and its predecessor.
- `CarryState.recurrence`, `base_zero`, `base_one`: for every natural
  evaluation point t and bit width l, define
  F_l(t) = sum over 0 <= x < 2^l of t^(HammingWeight(x XOR (3x+1))).
  The recurrence is F_(l+2) = F_(l+1) + 2 t F_l, F_0=t, F_1=t+t².
  It counts the entire output, including high carry bits.
  `CarryState.mean_numerator` gives the exact scaled sum: 9G_l + (-1)^l = (3l+10)2^l, where G_l sums the Hamming distances.
- `CarryState.squareclass_product`: for an arbitrary finite support and
  commutative monoid, the product of two support products equals their
  symmetric-difference product times the square of their intersection product.
  This is the exact square correction, not a claim that arbitrary signatures
  are injective.

The carry-state proof partitions the input into even/odd suffixes.
The actual transitions follow from binary XOR arithmetic; the three carry
states have a two-state recurrence by symmetry. No enumeration cutoff occurs
in the universal theorem.

## Reproduction

Lean 4.36.0; Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Run `replay.sh /path/to/pinned/mathlib` after installing the cache.
The script checks source integrity, fatal warnings, named axioms, independent
kernel replay, and two rejected false conclusions. The CI workflow
checks the exact repository commit. No registry submission is implied.

Prior-work caveat: finite transducers for the Collatz map are classical (see [Rispal and collaborators' research notes](https://www-igm.univ-mlv.fr/~rispal/sujet.eng.html)). The precise Hamming generating recurrence and mean were derived here; independent novelty review remains outstanding.
