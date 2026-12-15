# One final basis, three simultaneous Rota blockers

Fix a field with a root w ≠ 1 of w² + w + 1 and fix the first two bases to the identity and Fourier bases. The second placement is indexed by the six permutations of three labels. This module proves:

* `RotaVetoLeap.simultaneous_three`: any nominated triple of placements is defeated by one invertible final basis. The second basis is also proved invertible.
* `RotaVetoLeap.four_loses`: any adaptive menu of at most four choices can be defeated by a final basis and a veto of one whole second permutation.
* `RotaVetoLeap.five_loses`: any adaptive menu of at most five choices can be defeated by a final basis and a veto of a vector-column cell, which deletes both permutations using it.

The two menu covers are evaluated by kernel `decide`; the field arguments are symbolic. All three statements are for the specified normalized field board. The universal matching upper bounds, residue-ring transport, and sharp thresholds for both residue-field cases are not asserted by this packet. See Bollen–Draisma, [An online version of Rota's basis conjecture, §4](https://arxiv.org/abs/1312.5953v3) for the single-placement Fourier obstruction. The extra step here is simultaneous rejection.

Sven Hardy Benson directed the investigation; AI-assisted mathematics and formalization. This draft is separate from the two isolated Palomar snapshots.

```sh
lake exe cache get
lake --wfail build
```
