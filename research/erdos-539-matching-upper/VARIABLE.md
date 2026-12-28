# Depth-varying suspension width (new explicit coefficient candidate)

This file is stacked after the certified 0.8895 endpoint; it does not modify
the previous files. The proposed bound on the same literal zero-inclusive
h is h(n) ≤ sqrt(n) exp(0.77 sqrt(log n)) eventually, with cutoff
ceil(exp(25,000,000,000,000)).

The general separated suspension and cofactor transfer are unchanged
(ProofCouncil Appendix A). Instead of forcing its level count to equal the
base scale at every depth, choose a base strip of length V² and width 2V.
At depth t=2^s choose K=t²V, which is a positive integer. Separation is
still strictly larger than every coordinate difference, so the equal-level
positive contribution and the two one-block contributions obey the existing
suspension bound without new cross terms.

Normalize size by V^(4t−1), positive differences by V^(2t), and ordinary
differences by V^(4t−1). The base budgets are (size, positive, ordinary)
≥2r, ≤4, ≤8, where r=99999/100000 at V≥200000. The depth-varying width
gives recurrences S'=t²S², C'≤C²+2t²D, D'≤2t²D². The exact coefficient
budgets are
 S_t=r^t 8^t/(4t²), C_t=8^t/2, D_t=64^t/(8t²).
In particular C_t²=2t²D_t: this width balances the two equal-cost positive
payments at every depth.

For t≥10^6, S_t≥exp(2.06t) and log8≤2.08. Scale V=ceil(exp((L−2.06t)/(4t−1))),
with ceiling loss exp(1/100000). Choose the dyadic bracket
154t/75≤sqrt(L)<308t/75. The exact scalar multiplier gives the 0.77
coefficient; the asymptotic ideal dyadic envelope under these variable-width
majorants as losses vanish is 3sqrt(log(8)/2)/4≈0.7648. This is a property
of the majorants, not a global lower bound, not the exact order of h and
not a priority claim. ProofCouncil's separated construction admits general K;
the explicit width balance is the improvement under investigation here.
