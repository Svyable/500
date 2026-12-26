# Exact suffix-switch repair distance

Independent extension of Robert D. Barish's [formal Wang/rectangle tiling development](https://github.com/RBarish-UTokyo/Wang-Rectangle-Simply-Connected-Region-Tiling-Complexity/tree/51f09fd8df783bfd1afd2a43a8fe0cf8db8535eb), Apache-2.0, exact source commit `51f09fd8df783bfd1afd2a43a8fe0cf8db8535eb`. The dependency imports the actual `Tiling.Wang.Words` definitions (`Sw`, `Op.Rel`, `ORun`) and `Tiling.Wang.Count.brk`, including its global-complement invariance. No donor file has been copied or modified. Donor's own transitive NP-completeness library is pinned by its manifest at `5b2a587059094d045be8e4f718a93ad89fa06005`. This project stays on the donor's Lean version `v4.35.0-rc2`.

Given equal-length words with equal first bit, the minimum number of freely chosen donor switch operations is the number of internal changes in their pointwise mismatch word. Every switch removes at most one such change; an optimal actual `ORun` matches the lower bound. A switch-only run exists exactly when the length and first bit agree. The example from 0000 to 0101 needs three switches, with an attaining native donor run.

The internal count has no added boundary sentinel; it is not the donor's whole-region potential with accounting endpoints. Neither a prescribed pivot schedule nor the full simply-connected tiling decision problem is claimed solved here. The elementary suffix-flip mechanism is not claimed mathematically novel. The contribution is an exact certificate and shortest-run constructor in Barish's actual formal vocabulary.

`lake update && lake build` builds the new module, not the complete donor's tiling or NP-completeness endpoint. See focused CI for named axiom audits and independent replay.
