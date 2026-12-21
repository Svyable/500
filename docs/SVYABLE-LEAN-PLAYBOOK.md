# Svyable Lean research playbook

Think like a beginner who questions the obvious and an engineer who ships a proof. Optimize for a real closure, a decisive falsifier, or a reduction that exposes the exact wall. Don't optimize for lemma count.

**Target card:** exact conjecture and source; original problem versus variant; quantifiers, domains and boundary conventions; repo, branch, base SHA, Lean pin; expected final declaration; accepted status and criteria for claiming closure.

1. **Start where we finish.** Draw the dependency graph backward from the final Lean declaration. Match the statement to the source. Make every unproved implication an explicit premise. Name the first missing implication that would change the verdict, and the cheapest test that could kill it.
2. **Look at the shadow.** Draw the object before naming it. Project onto ranks, residues, distances, endpoints, or a boundary state. Name what was forgotten. Search for two different objects with the same shadow and opposite outcomes. Reuse a certificate only after Lean proves that it lifts to every full object it claims to cover.
3. **Mirror, flip, meet.** Try the converse, contrapositive, and negation separately. Transport the witness under reflection, not just the picture. Work backward from a counterexample and forward from established lemmas; at the seam show the interfaces agree. Prove the involution before counting one side for both.
4. **Recursive formalization: meet, then bisect again.** Split at the exact seam, using half-open ranges [lo, mid) and [mid, hi) where appropriate. Prove certified children cover the parent and an uncovered case survives in a child. Test just below, at, and above the cut; remove the seam and require rejection. If both directions miss the same leaf, change the invariant. Finite coverage is not infinite uniformity.
5. **Spiderweb, not hydra.** Prefer a shared lemma over repeated cases. Use small boundaries only if they retain every crossing constraint; pairwise agreement need not give a global witness. Run cheap probes on many real slices. Compare the two strongest surviving routes using end-to-end proof cost.
6. **Grow traps.** Assume sharpness and derive its forced shape, then test whether it exists. Attack equality, degenerate cases, boundary signs, omitted witnesses, malformed certificates, missing imports and shards, and near-extremal examples. If a trap kills a shortcut, record the smallest counterexample and what still survives.
7. **Stack dominoes.** Separate untrusted witness search from a small sound checker. Give the final declaration explicit obligations early. Archive exact inputs, check cross-shard edges and imports, and reuse independently audited proof terms. Transport across a family only by a proved semantic bridge.
8. **Build a restartable kernel pipeline.**
   - Separate *logical coverage shards* from *retry checkpoints*. Keep the proof's partition; subdivide only within one shard. Save each successful piece as soon as its checks pass. A runner exit preserves no work that wasn't saved and verified.
   - A plan identifies work; a receipt binds it to the exact ordered module list, source/inputs, checker and prerequisite builds, Lean version, and artifact digests. On recovery reject stale, duplicate, missing, foreign, or corrupt pieces. Join requires exact module coverage before the usual Root/All (or equivalent) replay. No artifact is a substitute for proof.
   - Distinguish runner death, dependency/toolchain failure, elaboration failure, incomplete target coverage, and independent checker/comparator failure. Retry only failed infrastructure work. Fix actual Lean errors; add dedicated replay for checks that never built the target. Keep healthy siblings running.
   - Measure peak RAM, wall time to the slowest piece, and verified work lost on retry. Start heavy recovery at one process; raise concurrency only on measured headroom. Before new infrastructure, prove checkpoint recovery on a real slice, and test both the recovered and clean paths. For shared proof reuse, require one timed comparison on two real profiles.
9. **Test the test.** Match exact statement, exact commit, exact declaration, and exact workflow that built it. Build warning-fatal, require zero admissions and standard transitive axioms, and independently replay the release theorem. Deliberately delete a required import or checkpoint and mutate one handoff. Green metadata, a Python-only check, or a sample build is not a proof of the final statement. Separate original math, donor transport, and finite evidence.
10. **Land, don't hype.** Commit checked progress to the approved research branch; keep upstream/Palomar actions behind the user's approval. Report one verdict per lane: **THEOREM / FALSIFIER / EXACT WALL**. Give the exact statement, declaration, SHA, replay, and remaining gap. Don't equate a finite variant with the original problem.

## Exact spines: one trunk, many branches

Write the original target as the trunk. Draw its reduction tree, then mark each edge **equivalence**, **one-way implication**, or **heuristic**. An exact spine is a chain of equivalences that preserves the verdict. An exact decomposition can have many branches: prove the branches are disjoint and exhaustive, and state how they recombine. Do not call a useful sufficient condition an equivalence.

1. **Recover both ways.** Pin the quantifiers and boundary cases; write the forward map and reverse recovery separately. If recovery fails, give two objects with the same projection and different answers, or state exactly what must be added to the state.
2. **Keep a common witness.** If branches share an endpoint, input, or valuation, keep its identity in the Lean statement. Existence in each branch does not produce one witness for their conjunction. Check the boundary and try combining incompatible siblings.
3. **Charge what grows.** A finite-prefix equivalence does not justify an infinite limit. Make the cutoff and its dependence on the witness explicit. Test whether an adversary can choose a new witness at every depth.
4. **Prove the recombination.** Formalize the equivalence, the disjoint partition or the comparison inequality as separate declarations. Substitute them into the actual final statement before calling the spine closed.

**Erdős #460 example.** Fix a common endpoint `n > B ≥ 2`. A rough offset `a` has no prime `p ≤ a` dividing `n − a`. For `1 ≤ a ≤ B`, all rough decisions are determined by `n` modulo the product of the primes up to `B`; the converse need not hold. In the special branch with no rough offset in `[2,B]`, the condition is *equivalent* to that entire product dividing `n`: induct through the primes, then use a prime factor of each composite offset. This pins down one branch, not all low-mass branches. The same endpoint can have a small prefix and a large tail. To prove divergence, the cutoffs must grow and the estimates must still apply to the same `n`.

## The impossible algorithm

What could you compute if you had a counterexample? Try to build the algorithm and break the reduction at the same time. The model for this question is the [divisor Tate preprint, §§1.3 and 2.2](https://github.com/openai/math/blob/main/preprints/The-Tate-conjecture-for-divisors-in-positive-characteristic-December-19-2026/paper.pdf). Its exchange obstruction concerns a specific class of linear operators with a specified rank error. A new problem needs its own reduction.

1. **Fix the witness.** State what the counterexample gives you and who can inspect it. Write down the order of the quantifiers. Can the same witness serve every input of the claimed size?
2. **Choose the task.** Give each party its input, public data and required output. Exhibit the whole family of inputs. If you multiply the numbers of choices at different scales, prove those choices can be made jointly.
3. **Decode.** Specify the transcript and everything the decoder sees. Try to find two inputs with identical views and different required outputs. A collision kills that decoder. Record which extra observation separates the pair and what it costs.
4. **Bound the cost.** Count messages, indices, side information and access to the witness under the rules of the chosen model. Distinguish fixed public data from advice that varies with the input.
5. **Amplify only if needed.** Prove the error bound after composition and recompute the total cost. Repeated observations of a shared witness can have perfectly correlated errors.
6. **Match the lower bound.** Check the input promise, error metric, randomness and allowed operations on both sides. Exhibit a strict inequality at a size the counterexample supplies.
7. **Split the Lean proof.** Prove the lower bound independently. Build the forbidden algorithm from the mathematical hypothesis in a second declaration. Compose them and audit the final declaration. If the construction remains a premise, report the missing implication.

For exact finite recovery, start with `encode : X → T`, `decode : T → X` and `h : Function.LeftInverse decode encode`. Then `Fintype.card_le_of_injective encode h.injective` gives `Fintype.card X ≤ Fintype.card T`. Here `T` must contain the decoder's full view. To beat this bound, the proposed construction must work for **every** input in `X`.

**Erdős #460.** At every integer `t ≥ 1`, the endpoints `30t` and `30t + 6` have identical rough decisions at offsets 1 through 4. Only 1 passes. At offset 5 the first translate is divisible by 5, while the second is `30t + 1`, coprime to 30. Thus the four decisions alone cannot predict the fifth. A decoder with extra residues sees a different input. In the opposite direction, a single endpoint can determine many correlated blocker forests. Before charging for independent messages across scales, prove joint realizability and recovery under the same endpoint constraints. This test leaves divergence open.

## Field examples

- [Erdős #650: keep coverage shards, checkpoint within a shard](https://github.com/Svyable/erdos-650/blob/c023e28c32f6222bd8d7f148e88ac007e33a6a21/research/f3-closure-instruments/SVYABLE-LEAN-PLAYBOOK.md#650-immediate-application).
- [Proof Atlas rainbow: replace Python-only green with exact-target Lean replay](https://github.com/Svyable/500/pull/216). Finite cases only, not the full conjecture.
- Formal Conjectures: this is a research and proof verification workflow. Keep upstream's statement conventions, attribution, and submission requirements. Use the Svyable fork for draft work; the playbook does not authorize upstream writes.
