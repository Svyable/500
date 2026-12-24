# SpringSense donor audit for Erdős 751

Audits the finite Erdős 751 proof that formal-conjectures credits to SpringSense
(`erdos_751.variants.finite`), before any de Bruijn–Erdős composition is built on it.

- Donor: https://github.com/SpringSense-Innovation-Institute/ai-for-math-lean/tree/ae3ead960a494cf81b28541c477e50997cb03999/erdos-problems/erdos751
  (commit by scp020, Jan 27 2026; Lean v4.23.0, Mathlib v4.23.0). Mathematics: Bondy–Vince (1998)
  via a 4-critical induced subgraph. The donor repo has no licence file, so its code is cloned by CI
  at the fixed commit and is not copied here.
- Consumed declaration: `Erdos751.Main.erdos_751_strong`.
- `Audit.lean` restates FC's `erdos_751.variants.finite` verbatim (with FC's `cycleLengths`) and
  proves it from the donor, shows `BV.Cycle` lengths are exactly FC cycle lengths, proves the
  cycle clause the join needs (an injective homomorphism, in particular a subgraph inclusion,
  carries cycle lengths into the host), and prints transitive axioms for nine declarations.
- CI: `.github/workflows/springsense-751-audit.yml` (fixed donor SHA, static scan, warning-fatal
  audit file, axioms must be within `propext`, `Classical.choice`, `Quot.sound`).

Not done here: de Bruijn–Erdős itself and the infinite composition for parts (i)/(ii).
