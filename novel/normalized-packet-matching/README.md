# Normalize each capacity column, then match once

Method inspiration: Peiwei Wu and Qian Peng, *The (10,8)-problem of Brown, Erdős and Sós*, [Hexagon 2612.07701v1](https://hexagonmath.org/2612.07701v1), [MIT source pinned bb00f2d](https://github.com/zxcipo753/brown-erdos-sos-ten-eight-three-sixteenths/tree/bb00f2d3688d745272f74887b9dcff643ab083ab). Their method closes small clusters and then matches once on exact interfaces. This is an independent finite resource lemma for such a second phase, not a new BES proof.

Given a finite bipartite compatibility relation, each covered right resource divides one unit among its compatible objects. A left-transitive symmetry makes normalized row totals constant, even with heterogeneous right degrees. Total right capacity then suffices for a genuine Hall matching. A small heterogeneous-degree example illustrates the extra generality; another equal-capacity covered example falsifies omission of the row condition. No algorithmic complexity or unrestricted Erdős Matching Conjecture claim.

The relation may be any finite compatibility graph; a problem-specific transitivity and coverage argument remains necessary. No donor code copied.
