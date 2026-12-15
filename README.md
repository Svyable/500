# Winning second placements in online Rota games

**Palomar review candidate.** The owner has yet to select a license. The snapshot has no license grant and is awaiting that decision before submission. The full proofs live here. This is the module-format version of the [development in Svyable/500](https://github.com/Svyable/500/blob/4f597a9942bcd9a32596abcd90f664e512547dea/novel/476-prime-successor/SecondGain.md).

## Statements to audit

A basis arrives as the rows of an invertible matrix. A permutation assigns one of these vectors to each slot. The player must choose irrevocably before seeing the next basis. Each round the opponent chooses any unused row index, any ordered basis and a set of excluded permutations. The terminal condition requires the vectors in every column to be a basis. The number of exclusions in each later round $k$ must be less than $\prod_{j=1}^{n}\lceil j/k\rceil$.

[Challenge.lean](Challenge.lean) gives an independent statement of the game, its quotas and these three results.

* **General lower bound.** With $p\ge5$ prime, $n=p+1=2m$ and any field of characteristic $p$, fix the first two bases and any ordering of the first one. At least $(2m^2+2m-2)((m-1)!)^2$ orders of the second basis leave a winning continuation against every legal sequence of later arrivals. See [SecondGain](SecondGain.lean).
* **Repeated-basis equality.** In rank four over any field of characteristic three, if the coordinate basis arrives twice with identity first order, there are exactly nine winning replies even with later vetoes. See [RepeatedFour](RepeatedFour.lean).
* **Sharp uniform bound.** Over the three-element field in rank four, a count of at least $k$ winning replies holds for every ordered pair of bases and every prescribed first placement exactly when $k\le9$. See [Ternary](Ternary.lean). Thus the adversary may exclude eight second placements and one third placement. Nine second exclusions can force defeat.

The second statement supplies the extremal example for the third. No sharp claim in higher dimensions or universal minimum over extension fields is made here.

## Proof and verification

A nonzero signed completion score suffices for online play. The proof counts a family with this property by prescribing two images, exchanging entries on triples and analyzing multiplicities in a transition matrix. The upper bound uses the impossibility of repairing a repeated column vector. This distinction matters because zero score alone does not prove that a move loses.

[Solution.lean](Solution.lean) re-exports the proof modules. The three deliberate statement holes in Challenge are isolated from Solution. All proof declarations are complete. The only permitted axioms are propext, Classical.choice and Quot.sound.

Run `lake build Challenge Solution` followed by `lake comparator` on a compatible Linux system with the required sandbox support. The pinned Lean release and Mathlib revision are in the project files. The local comparison used independently generated exports on macOS with sandboxing disabled. Lean and Nanoda accepted the solution. This check does not confer Palomar registration.

[Svyable/500 #60](https://github.com/Svyable/500/pull/60) already found the sharp ordinary-game ternary count computationally. The present proof classifies small support using two marked positions. It also protects against a third-round veto. The result for larger primes improves the earlier adaptive bound by $(m-1)((m-1)!)^2$ placements.

The research and formalization were AI-assisted. See [formalization.yaml](formalization.yaml) for attribution, limitations and source relationships. No external peer review or priority certification is claimed.
