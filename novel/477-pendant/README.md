# Atlas 477 · Ordered graceful completion

[The proof](Solution.lean) starts from an arbitrary finite Mathlib tree and
any nominated vertex. [The specification](Spec.lean) fixes the graph
predicates used by both the challenge and solution.

* **PendantGraph.ordered** accepts any ordering beginning at the hub with
  an earlier neighbor for each subsequent vertex. The embedding is strictly
  increasing in that order.
* **PendantGraph.complete** constructs a suitable order from distances.
  The only size condition on the host is m ≥ 6n² for n original edges,
  including the singleton case.

The host is a tree on labels 0 through m. The image of its unordered edges
under absolute difference is exactly [1,m]. The original graph occurs as
an induced subgraph with the hub at zero. Outside the copy, precisely one
two-edge arm per old vertex neither equal nor adjacent to the hub is added
at the hub. All other new edges are spokes. The edge weight indexed by its
child is an involution on the positive labels.

## Why the graph bridge works

Choose an earlier neighbor at each step. The [array construction](../477-patterson/PENDANT.md)
realizes these edges. Their intersection with the original tree is
connected by descent in the order. A tree is minimally connected, so
all original edges survive. The pullback is acyclic and a tree is
maximally acyclic, so there are no extra edges. The outside edge audit
identifies both endpoints of every auxiliary arm and excludes other joins.

## Literature and scope

A search for graceful supertrees, consistent rooted labelings, ordered
labelings, involutions and prescribed path extensions found these distinctions.

* [Unrestricted embedding](https://doi.org/10.1016/j.disc.2016.07.009)
  already has a linear bound below 4n. A [subsequent result](https://arxiv.org/abs/2611.01340)
  reports at most 2n minus the diameter.
* [Liu](https://arxiv.org/abs/2612.24069) proves a linear threshold for
  arbitrary leaf distributions. Including the arms in the core covers
  eventual ordinary gracefulness here as well.
* [Wu](https://aixiv.online/abs/2612.04431v1) also gives coordinate-preserving
  extensions using long pendant paths. Here every added path has length
  one or two and the prescribed order and weight involution hold together.

The combined constraints and the matching lower bound in the increasing
involutive model are the potential contributions. Priority is unconfirmed.
For a path rooted at an endpoint, increasing labels force the n distinct
positive differences to telescope to at least n(n+1)/2. Thus a uniform
linear threshold under this ordering constraint is impossible. This last
observation is a written argument. Ordinary gracefulness has no such order
constraint. The original conjecture remains open.

## Replay

Run `bash novel/477-pendant/check.sh` with elan installed. The script uses
Lean 4.35.0 and pinned Mathlib, builds all three modules with warnings fatal,
replays them, audits both statements and compares fresh exports with Lake
Comparator. Only the independent challenge template is filled with proof
holes. A changed threshold must fail specifically on statement comparison.
The separate Lean 4.36.0 job checks the array proof and its broken swap.
