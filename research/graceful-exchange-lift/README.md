# Native graceful reconfiguration and reflection lift

Independent Lean adapter for the weight-indexed code in [Atlas PR #376](https://github.com/Svyable/500/blob/f0f1e933c9284d996523e4c82227e884063b48fe/novel/477-ranks/exchange.cpp), the written double-star obstruction in [Atlas PR #377](https://github.com/Svyable/500/blob/24eee117372cc85c58a8e54d2203fdea760120dc/novel/477-growth/README.md), and the quotient-lift tactic developed for triple-token rotation in [PR #633](https://github.com/Svyable/500/pull/633). No donor code copied.

An m-edge code has one lower endpoint per length 1,...,m and determines a native SimpleGraph on Fin (m+1). Legal states are native trees. A legal same-size exchange changes exactly one weight field. The label complement is an involution and graph isomorphism. The exact reflection quotient theorem lifts a path from a specified source without intermediate reflections, to the required target up to reflection; one final reflection is enough if permitted. This is an exact endpoint result, not universal reachability.

Two controls separate the assumptions: a length-preserving star edit can isolate a vertex; and the known 5-edge labelled double star is a genuine tree with no predecessor under the one-old-field growth rule in either orientation. Its unlabelled shape may grow under another labelling. No unrestricted Graceful Tree Conjecture claim.

Independent finite enumeration of all length codes at m=1,...,8 found respectively 1,2,4,12,40,164,752,4020 graceful tree codes; their same-size exchange graphs were connected in those sizes only. There is no general connectivity theorem here.

## Exact cut criterion (held child)

The new module makes the actual C++ mask mathematically exact. Delete the chosen length field from a legal source. Replacing it produces a tree iff the proposed endpoints are in distinct connected components of this graph. The proof combines native SimpleGraph acyclicity and the previously certified exact edge cardinality. Appending a new maximum to zero preserves the tree and all old fields. The original one-old-change predicate is equivalent to either appending alone or appending plus precisely one old field update; the component test then characterizes every legal growth step. Concrete accepted/rejected examples use the 2-edge star and two alternatives for the new length-one edge. Independently enumerated 131,298 candidate changes in all valid length codes with up to 8 edges; exactly 37,544 are legal and every outcome agreed with the cut test.

No universal reachability, no unrestricted Graceful Tree Conjecture proof. The prior certified module is unchanged.

The independent growth-specific check covers 976 valid appends at original sizes 0–7, followed by 25,251 possible old-field changes, of which 7,608 pass. All agree with the recombination test.
