# Trifference: sharp uniform-coefficient bridges

`FiniteShortening.lean` incorporates Svyable/500 #107's shortening source
and proves the missing finite cardinality inequality. This handles the
small kept-family projection exception instead of assuming injectivity.

`SharpUniform.lean` checks the twenty rational guards, the length-four
equality, and composition with the shortening recurrence. Its
`sharp_uniform` endpoint explicitly assumes the small-length guards,
`T(6) ≤ 14`, the guards for lengths 14–19, and the same-sequence tail
inequality from length 20. Verification of those inputs in one Lean
closure remains separate. The published Della Fiore–Gnutti–Polak
result (https://arxiv.org/abs/2201.06846) is stronger than the remaining
six-coordinate input, but is not imported. The adaptive tail from
#95 is not silently inherited. No new small-code or priority claim.

Replay: `lake exe cache get Mathlib.Tactic Mathlib.Data.Rat.Defs`,
`lake --wfail build`. Local Lean 4.33.1 warning-fatal replay passed
for both sources; exact pinned 4.36 CI is separate.

## Length-six projection route

`ProjectionMoment.lean` checks the pair tariff, the arithmetic of the four candidate leaf profiles, and the global contradiction assuming the exact projection-count identities and capped length-five leaf rule. The geometry-to-counts adapter and the exhaustive length-five certificate are not part of the Lean closure yet. This is a route to the weaker sufficient input `T(6) ≤ 14`; Della Fiore, Gnutti and Polak already established the stronger exact `T(6)=13` (arXiv:2201.06846). No extremal-size priority is claimed.

The direct dual replaces the equality-case argument: weights `(9,28,39,65)` pull back to `65*d + 8*[d=4]`. The same leaf bound 1605 on all 18 shortenings gives at most 28890, but their aggregate for a balanced size-15 length-six code would be at least 29250. A formal numeric fixture shows the former 125 cap without its equality condition is insufficient. Remaining gates: actual pair-count adapter and capped length-five certificate.
