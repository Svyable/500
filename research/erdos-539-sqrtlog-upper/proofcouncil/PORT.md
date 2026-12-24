# ProofCouncil source port

Original public commit: `4f05fbd371e53efa4edbfccd40b9b7dcd3ec3755`, https://github.com/eth-sri/proof-council/tree/4f05fbd371e53efa4edbfccd40b9b7dcd3ec3755/lean/Erdos539. The accompanying MIT LICENSE applies to all nine vendor files. The original Lean 4.29.1 development is ported to Lean 4.36.0 / Mathlib fc4f59e5.

- `Iteration.lean`: explicit `simp only` and `convert ... using 2` to handle Finset instance judgmental mismatch in two base cases. Statements unchanged.
- `NumberBridge.lean`: updated deprecated `Nat.infinite_setOf_prime` to `Nat.infinite_setOfPred_prime`; replaced the old Finsupp coercion/sum rewrite with `Finsupp.finsetSum_apply`. Statements unchanged.
- Other files: only a trailing newline differs from the original blobs. All nine exact local files were built warning-fatal and the main module independently replayed.

| Module | Donor git blob | Port git blob |
|---|---|---|
| Main | `f32b1132471fd27f08c8d965ecd2b28cc17ffb34` | `5f373af44d9cfb86578a41406696812dcfaf5233` |
| NumberLower | `452dc8793eaa0ea28d56b35ea84ebd1b4b31b862` | `0eecb4cbd3a686daa1e79fb213dbeb82a65670a4` |
| DifferenceLower | `09f76e912e792e30df7c0318be5dc096ebd42620` | `2b7ca65463c1163214465f6e9b4a78825095f452` |
| NumberBridge | `3c0b0acbadddce445c520796fd9315083538af9b` | `cb04ef07dda23f2f071ae110c269658a97633bb5` |
| Basic | `d7973fe65db04be586ece3e0022c842c37d425d1` | `65506159e4287d61063652fc52481a9d6f38001c` |
| Bridge | `a4a51f9e1c7cc045052c1ba82b7e4c826c4b48f5` | `f64bec88ca6f3d7c7a55c95e1f966aa21bbfdd18` |
| Iteration | `94aff8418ca9c65c85e47e70b9b42f184fb3993c` | `d6421227523a13f94cc3cfeb67af6ebe7206f938` |
| Base | `c98724919f905476b317b592dac351f48bd62fc6` | `81ad0dc560b88543d92649ad4271501461679499` |
| Suspension | `646bfb2c8928628019195bd21ea23d904d47437b` | `41ed185ba3cf303aa6eb8065eb38cea3e0e9c449` |
