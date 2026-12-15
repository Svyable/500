# General Sidon repair by exact leaf and cycle-opening steps

This is a separate unconditional free variant. It stacks on certified PR #67 at bc0d90fd72e3de82d9036dde691690cda351272e, which includes the earlier matching and exterior results. No priority claim, parent problem resolution, or submission.

For any finite Sidon set A and candidate x outside A, let L be any duplicate-free residual list of valid mixed collisions x+a=b+c. The collision graph is adjacent when two distinct certificates share an old label. From unique head and tail ownership, oriented head-to-tail overlaps have outdegree at most one. The previous nonleaf_has_predecessor theorem supplies a predecessor at every vertex in a leafless residual. The predecessor choice is injective (one outgoing neighbor), hence surjective on the finite list. There is exactly one incoming and outgoing neighbor, and they are distinct since no vertex is a leaf. Thus the leafless core is 2-regular, not just an unspecified pseudoforest.

At a leaf, the certified one-label exact exchange recurrence applies. In a leafless core, choose any pivot p and its two neighbors q,r. Pick a shared label v on pq and w on pr. Every label hitting p is dominated by v or w, because no label can hit three distinct certificates. Thus with B(L,k) the existence of a cover of size at most k:

    B(L,k+1) iff B(L_v,k) or B(L_w,k).

Each residual is strictly smaller. Moreover, deleting the label shared by p and q removes precisely p and q and exposes r as a leaf (opening_exposes_leaf). No arbitrary-edge optimality, linear running time, cycle enumeration or closed cycle-length formula is asserted here. The exact recursion tries both choices and is justified by a concrete dominance exchange, not an assumed optimizer.

RepairTree records an empty, leaf or two-way split derivation, with cost 0, child+1, or min(children)+1. The theorem exists_repair_tree constructs one for every valid duplicate-free residual by strong induction on its length, and repair_tree_exact proves its cost equals the optimal mixed deletion budget for every k.

With no midpoint constraint the full optimum is the mixed-tree cost. With a midpoint pair 2x=b+c the full optimum is one plus the smaller tree cost for the residuals avoiding b and c. The theorems full_no_midpoint_tree and full_midpoint_tree connect these to the actual Sidon insertion statement; full_insertion_optimum gives an attaining deletion list and the universal lower bound. List lengths are the budget; removing duplicate or irrelevant labels cannot increase cost. The proof-tree relation is a certificate, not extracted executable code. The independent Python solver implements the recurrence and checks every induced residual among Sidon subsets of [0,11], all candidate points in [0,11], and every deletion subset. A triangle fixture has cost two. The prior bounds and novelty limitations remain in force. AI-assisted work; no external code copied.
