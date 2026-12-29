# Held exact FC type comparison: Erdős #457 coefficient-1 upper bound

Independent verified source frozen at Svyable/500@714fa5781b07c4c11240c36ba5700446b9b81785
(source blob 6a293e578dfb78a5e673625e0f610c63c3d8b231); [green native CI](https://github.com/Svyable/500/actions/runs/52544349759),
nine standard-only audits, warning-fatal compilation and fresh kernel replay.

Actual FC source pinned to 81b9ece3370fcb843744d41c74fa69ae8a125ac4, file FormalConjectures/ErdosProblems/457.lean blob
c3849a908ca258430ac1ae48bdca43336dab9fc1; utility
FormalConjecturesForMathlib/Data/Nat/Prime/Infinite.lean blob 66d228b90ec4f5266cc4f2aaa586326e7f946728.
Same Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

The only modification of the independent source copy is replacing its copied
Nat.exists_prime_not_dvd utility with the actual FC utility module import.
No verified proof body or q definition is changed.
The separate comparator imports the actual FC module and proves q defeq,
bidirectional theorem-type equivalence, typed implication, and exact target
proof. It references the FC target only through its type, never uses its
existing placeholder proof.

No upstream PR, comment, or merge. The original #457 question was already
solved elsewhere; this is the distinct coefficient-1 upper bound only.
The stronger coefficient-reduction and #1181 questions remain open.

Pending isolated comparator CI until exact-head build/audit/replay finishes.
