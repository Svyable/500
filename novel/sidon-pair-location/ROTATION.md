# Optimal Sidon insertion by arbitrary cycle openings

Let A be a finite Sidon set of natural numbers, with repeated summands
allowed, and let x be outside A. The residual list consists of distinct
mixed collisions x + a = b + c, with b ≤ c. Adjacent collisions share an
old label. The goal is to delete as few old labels as possible to make the
insertion of x Sidon.

At a leaf, pay a label shared with its sole neighbor. At an isolated
vertex, pay any label there. If the residual has no leaf or isolated
vertex, pay **any** shared label. Remove every collision hit by the paid
label and repeat. Every legal sequence is optimal for mixed collisions.
For full insertion without a midpoint pair, use this sequence directly.
If 2x = b + c, take the smaller cost from the two sequences starting by
deleting b or c. All later steps permit arbitrary tie-breaking.

[Rotation.lean](Rotation.lean) strengthens the whole-cycle reduction and
two-child recurrence. It uses the predecessor permutation f proved in
[CycleRepair.lean](CycleRepair.lean). Each old label occurs as head at
most once and as tail at most once. Consequently the inverse image under
f of the collisions hit by one label can be covered by one label. Given
a prescribed shared edge p → q, inspect a cover's payment for p. If it
pays the head, it already covers only p and q with that payment. If it
pays a tail, pull the cover back one step along f. The chosen payment
then covers a subset of {p,q}. In either case discard the payment to
obtain a residual cover one shorter. Adding the prescribed label proves
the converse.

The main theorem `any_core_edge_iff` gives the exact budget equivalence
for every shared label. `greedy_trace_exists` and `greedy_trace_exact`
prove existence and optimality. `greedy_no_midpoint` and `greedy_midpoint`
give the full insertion statements. The traces are proof objects. No
runtime bound or result about growth of the greedy Sidon sequence is claimed.

Run `bash check-rotation.sh` for the predecessor build, standard-axiom
audit and independent exhaustive tests. The tests cover every Sidon subset
of {0,…,15} of size at most six and every outside candidate in that interval.
They check all 476 shared choices in 158 leafless residuals. Two controls
show why the hypotheses matter.

* For A = {0,2,3,8,12} and x = 4, choosing shared label 0 before the
  leaves costs three deletions. Labels 2 and 8 suffice.
* For A = {0,1,3} and x = 2, choosing midpoint endpoint 1 costs one
  deletion while endpoint 3 costs two.

This is an unconditional variant of the insertion problem. No priority
claim or resolution of Erdős 340 is made. AI-assisted.
