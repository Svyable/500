# Erdős #327: a lower-bound model that cannot succeed

Written elementary obstruction, not Lean-verified and not a new density bound. For (k=1,2), a set of positive integers is admissible if (x+y\nmid kxy) for all distinct members (x,y).

**Fixed-prime valuation model.** For any finite set of primes, a nonempty set determined solely by the valuations at those primes cannot be 2-admissible. If it is 1-admissible it contains only odd integers, hence has upper density at most 1/2.

To prove it, include 2 among the observed primes. Suppose some valuation cell is selected. Let (L) be any positive multiple of 4 and of every observed prime. Set (h=L/2+1), odd and coprime to all observed primes. If (b) is any integer in the cell, take (d=hb). Both (d) and ((L+1)d) are in the same cell since (L+1) is a unit at every observed prime. Their reduced coprime pair is (1,L+1), so they conflict exactly when (L+2\mid kd). This always holds for (k=2); it holds for (k=1) if the cell has positive valuation at 2. As (L) is arbitrarily large, the counterexample can evade every fixed reduced-sum cutoff.

**Periodic model.** The same conclusions hold for a set determined by residues mod (M). Choose (L=4M), and take (d\equiv b\pmod L) in a selected residue class, with (h\mid d). This is possible since \(\gcd(h,L)=1\). Multiplying by (L+1) preserves the residue. Again the doubled conflict always holds, and the original conflict holds for an even selected residue representative. In both models the (k=1) obstruction is sharp at the level of density: the set of all odd integers is admissible.

These statements rule out fixed, scale-free residue and valuation selectors. They do not rule out a construction depending on (N), the normalized location (n/N), or the all-scale prime-factor counts used by [Sawin](https://arxiv.org/abs/2607.15419). They do not establish a separation between the two unrestricted densities.
