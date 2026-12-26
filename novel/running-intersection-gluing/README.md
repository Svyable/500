# Running-intersection relation gluing

Classical relational database local/global consistency, not a new mathematical priority claim. Reference: Beeri, Fagin, Maier and Yannakakis, *On the Desirability of Acyclic Database Schemes*, JACM 1983; [Maier, The Theory of Relational Databases, chapter 13](https://web.cecs.pdx.edu/~maier/TheoryBook/MAIER/C13.pdf); [Atserias–Kolaitis, ICDT 2026, Theorem 6](https://doi.org/10.4230/LIPIcs.ICDT.2026.16). Proof written independently using actual dependent tuples on finite scopes. No donor code copied.

The newly inserted variable scope intersects the union of all earlier scopes only through a named parent; parent-edge consistency is bidirectional extension of local tuples. An actual patch to a global assignment preserves every earlier projection and realizes the new tuple. Induction proves **every allowed tuple of every relation extends**, so the global solution set projects exactly onto each input relation, even for empty relations. The value type can be arbitrary nonempty; there is no probability, integer or physical realization assertion. 

Control: three actual Boolean relations on scopes {0,1}, {1,2}, {2,0}, with equality on first two and disequality on last. Each coordinate is unrestricted and each pair of relations is edge-consistent, but their joint solution set is empty. Thus cyclic pairwise consistency is not a global gluing theorem.

Positive control: remove the closing disequality relation, leaving the two equality relations on a running-intersection path. The kernel proves both input relations are exact projections of the natural join.

## Native finite probability gluing

`ProbabilityGluing.lean` uses Mathlib's actual PMF carrier and native map/ofFintype. For two finite laws p,q with common separator pushforward m, the joint cell is p(a)q(b)/m(f(a)) when separator values match, else zero. A null separator forces the contributing left mass to zero; division introduces no spurious mass. Both finite marginal sums are exact, hence normalization. The agreement-supported coupling exists **iff** separator laws agree. Transport through actual dependent tuple merge on two finite overlapping scopes produces a law on the union with precisely the original local marginals. Controls: opposite deterministic Bool separator laws cannot glue, and a null deterministic separator cell stays zero. Not a new distribution carrier or mathematical priority claim. Does not duplicate MathEconLib #1086's TV coupling inequality; no MEL code edited.
