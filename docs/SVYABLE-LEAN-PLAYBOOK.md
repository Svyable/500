# Svyable Lean research playbook

Think like a beginner who questions the obvious and an engineer who ships a proof. Optimize for a real closure, a decisive falsifier, or a reduction that exposes the exact wall. Don't optimize for lemma count.

**Target card:** exact conjecture and source; original problem versus variant; quantifiers, domains and boundary conventions; repo, branch, base SHA, Lean pin; expected final declaration; the definitions beneath its statement and their ledger levels (see "Specification ledger"); accepted status and criteria for claiming closure.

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
9. **Test the test.** Match exact statement, exact commit, exact declaration, and exact workflow that built it. Build warning-fatal, require zero admissions and standard transitive axioms, and independently replay the release theorem. Deliberately delete a required import or checkpoint and mutate one handoff. Green metadata, a Python-only check, or a sample build is not a proof of the final statement. Separate original math, donor transport, and finite evidence. A proof checks the statement, not that the statement means what the source means: that is the specification ledger's job.
10. **Land, don't hype.** Commit checked progress to the approved research branch; keep upstream/Palomar actions behind the user's approval. Report one verdict per lane: **THEOREM / FALSIFIER / EXACT WALL**. Give the exact statement, declaration, SHA, replay, and remaining gap. Don't equate a finite variant with the original problem.

## Pincer: two jaws, one neck

A pincer is not two related bounds. It is two logically sufficient routes approaching **the same exact missing statement**, with the same object, parameters, quantifier order, and constants. Work out from the middle; turn the surviving gap into a measurable invariant.

1. **Pin the neck.** Write the target declaration and its negation; specify the witness, domains, endpoints, and uniformity. Name the smallest missing implication that would close it.
2. **Lower jaw.** Start with a real construction, unavoidable payment, injection, monotonicity, or growth law. Prove attainment or a lower bound with a reusable witness. Charge objects at the same scale; establish disjointness or bounded multiplicity before adding their weights.
3. **Upper jaw.** Assume a counterexample or extremizer. Derive its forced shape and an upper budget, conservation law, entropy/rank restriction, or exact obstruction. Look for slack, equality conditions, and a small falsifier of the proposed budget.
4. **Meet at the seam.** Use one carrier (e.g. mass, rank, capacity, defect, or expiry), with explicit conversion inequalities. Prove the strict incompatible inequality or match the extremizer to the bound. For weighted problems, count and reciprocal mass are different carriers; for asymptotic problems, infinitely often and eventually at every endpoint are different quantifiers.
5. **Cut again if the jaws miss.** Test equality and the first failing instance; identify the uncharged degree of freedom, change the invariant, and repeat. Never label a gap as closure. Publish the tightest proven implication and a falsifier of an attractive false shortcut when useful.

## Book-proof compression: trunk, branches, mycelium

Seek the short *mathematical explanation*, not artificially short source code. The final Lean theorem is the trunk, its independent lemmas are branches, and links to sound results in other fields are the mycelium. Any new name must correspond to a definition that makes a genuine implication easier.

1. **Reverse the stack.** Begin at the exact final theorem. Peel away infrastructure, duplicated cases, and search artifacts until reaching the irreducible structural lemma. Write the shortest human proof spine (hypotheses → invariant → decisive identity or inequality → conclusion).
2. **Find the hidden invariant.** Compare a witness, nearest counterexample, equality case, and a representative generic case. Inspect computations for repeated low-dimensional patterns; propose the definition that explains them, then actively seek two same-shadow/opposite-outcome examples.
3. **Replace enumeration only with proof.** Identify each replay branch the new invariant discharges; prove exhaustive coverage and the transfer back to the original object. Leave a sound checker as fallback for any residual case. Measure replay removed, not theorem names added.
4. **Audit the book page and kernel in both directions.** Each line in the exposition must match a lemma or an explicitly cited input; each necessary hypothesis in the final Lean proof must appear on the page. Reprove the key identity independently, mutate the sharp claim, and check both bounds and equality/attainment.
5. **Release honestly.** A short final declaration with an unproved premise is not a short proof. A 50-line FC requirement is not a loophole for a long proof split into helpers: check current upstream guidance and use independently verified external proof plus the prescribed registry link when required.

**Example (#460):** a rejected centre can force proper reciprocal mass when only finitely many exceptional primes occur in a prefix. The upper jaw bounds rough mass using the prime factors of the shifted rough offsets. The next neck is a weighted lower or upper budget valid at the *same endpoint*, across all necessary scales. A recurring CRT block is not a pointwise lower bound. The result remains open until that uniform seam is proved.

## Specification ledger: trust capped by the weakest definition

A kernel-checked theorem about a wrong definition is a correct proof of the wrong thing. Typed goal-state checking, exact-head replay and certificate scissors check the proof. The ledger checks the statement: every definition beneath it is tested against the source, and every theorem's trust is capped by the weakest of those definitions.

**Credit.** This method is taken from Anthropic and David Jordan's Golden Library ([announcement, Dec 23 2026](https://www.anthropic.com/research/tools-for-a-golden-library); repository [formal-math-library/quantum-topology at 4934c65](https://github.com/formal-math-library/quantum-topology/tree/4934c65), whose README reports 380 fully proved landmark results). What they actually do, from the post and the repository's `STANDARD.md`, `docs/` and `audit/`:

- **Separate roles.** A *cataloger* records source passages, test facts and kernel-backed tests and never sees the authored definitions. An *author* writes the definitions and statements, which are locked once proof work starts. A *referee* reads them back against the source, runs the tests, plants deliberate errors, and answers the author only in one-word verdicts. An *auditor* looks for failed tests, planted errors that went undetected, and known Lean traps such as junk values and vacuous instances.
- **Freeze tests first.** Added tests are drafted outside the working tree until frozen; the draft standard asks for tests frozen before the definition is written.
- **Plant wrong definitions.** Each deliberately wrong definition must demonstrably fail at least one test. Degenerate examples that any definition would satisfy are ruled out.
- **Cap by the weakest dependency.** A *conductor* scores each result's faithfulness from 0 to 100% (tests proved, planted errors caught, independent readings that agree), capped by the lowest score among its dependencies. Unfreezing a definition marks everything built on it as draft.
- **Their outside audits are flags, not verdicts.** The thousands of critical and major flags they report in other libraries are described as suspected discrepancies from the literature, not yet confirmed by human inspection. Cite them that way.

**Our version.** We keep their rules and make them machine-checked per repository. Roles map onto our agents: the cataloger writes a *source-only oracle* (a program that reads the source wording and no Lean) and freezes its output; the referee writes the Lean checks; the auditor is CI. When the same agent has already seen the definitions, say so in the ledger: the cataloger was not blind, and the oracle is the mitigation.

1. **Enumerate.** List every repository definition reached from the statement of each target theorem: conclusion and hypotheses separately, Mathlib excluded. Definitions used only inside proofs do not cap trust. Use the extractor; do not list by hand.
2. **Cite.** For each definition give the source passage verbatim and a one-line reading of what it must mean. Settle loose source wording explicitly (conventions, truncations) and record the choice.
3. **Freeze.** Generate test rows from the source-only oracle into a Lean file, record its sha256, and have CI regenerate and diff it. Prove the definitions pass every row by kernel evaluation.
4. **Plant.** Write one plausible misreading per clause (wrong inequality, wrong object of the gcd, wrong polarity, wrong range, wrong weight). Prove each one fails a frozen row. A misreading no row can catch is either an *equivalent mutant* (prove it equivalent for all inputs and record that the clause is harmless) or a hole in the tests (add rows).
5. **Witness.** Prove an exact nondegenerate value: nonempty sets, both sides of a split populated, two conventions that differ, a conclusion that fails for some input.
6. **Grade and cap.** Levels: −1 FALSIFIED, 0 STALE, 1 READ (source and reading recorded), 2 TESTED (frozen tests pass and every planted definition is rejected), 3 WITNESSED (adds a nondegenerate witness), 4 AGREED (adds an all-inputs agreement theorem with an independently written, source-shaped definition). The effective level of a definition is the minimum of its own level and those of the repository definitions it uses. **A theorem's trust is the minimum effective level over the source definitions in its statement.**
7. **Walls are hypotheses.** An unproved predicate (a wall) may appear only in a theorem's hypotheses; the theorem is then marked conditional. Give each wall a control (for example a parameter range where it is vacuous) so nobody mistakes it for content.
8. **Invalidate on change.** The extractor fingerprints each definition (type, value, and the compiler-generated auxiliaries it uses). A fingerprint that differs from the ledger makes that definition STALE (0), and the cap drags every dependent definition and theorem to 0 until it is re-verified and re-recorded. The checker's self-test proves this on every run.

A FALSIFIER for this move is a definition that fails its fidelity check: a frozen row it does not pass, or a source reading it does not match. Report it like any falsifier, with the smallest failing row.

**Two lessons from #460.** (a) The prescribed clause a_1 = 1 is an equivalent mutant: without it the scan selects the same values for every n, so no test can catch its removal, and that is now a theorem rather than a gap. (b) In the main convention, "prime p ≤ a" and "prime p < a" give the same part (ii) sum for every n, because a selected a already has gcd(n − a, n) = 1. Tests on the sum alone are blind to that boundary; only definition-level rows and the [ErGr80] rows see it. **Test each definition directly, not only through its consumer.**

**Format.** One JSON file per repository (`svyable-fidelity-ledger/v1`; [schema](fidelity-ledger/schema.json)), checked by [fidelity_ledger.py](fidelity-ledger/fidelity_ledger.py) against the output of [LedgerExtract.lean](fidelity-ledger/LedgerExtract.lean). Matheconlib and every other repository use the same format. The core of a record:

```json
{"decl": "FCReference.Erdos460.Proper", "fingerprint": "0x…", "level": 3,
 "source": ["EP460", "FC460"], "reading": "some prime p ≤ a divides n - a",
 "frozen_tests": ["rows460"],
 "verified_by": [{"decl": "Fidelity460.fc_passes_frozen", "kind": "frozen"},
                 {"decl": "Fidelity460.fcProperB_iff", "kind": "bridge"}],
 "planted": [{"decl": "Fidelity460.Mutant.properLt_rejected",
              "misreading": "prime p < a instead of p ≤ a", "result": "rejected"}],
 "witness": [{"decl": "Fidelity460.witness_proper_30"}]}
```

and of a theorem: `{"decl", "conclusion_closure", "hypothesis_closure", "trust", "conditional"}`. The checker refuses a ledger when a named declaration is missing or uses non-standard axioms, a closure contains an unrecorded definition, a fingerprint or frozen-file hash has changed, a claimed level lacks its evidence, or a recorded trust differs from the recomputed minimum.

**Pilot:** [Erdős #460 fidelity ledger](https://github.com/Svyable/erdos-460/pull/351): eight definitions (the scan, the selected set, the part (ii) condition and its complement, the three sums, and the density counting function), eight planted wrong definitions all rejected, exact witnesses at n = 30, and capped trust for 460(ii), #301 and the #300 bridge. Result on CI: all nine recorded theorems sit at trust 3 (WITNESSED), the two #300 bridges are marked conditional on their walls, and no definition has reached level 4 yet.

## Named moves: two wallets, private ink, mirror cut, book fold, certificate scissors, choose your tariff

These names are retrieval cues from the Svyable Math Dream vocabulary, not proof status. A move earns its name only when its exact hypotheses, transformation, and Lean declaration are pinned; resemblance to a past success is a search heuristic, never a lemma. The clone inherits the proof plan, never the proof status.

**Where each name lives.** *Shadow*: move 2, "Look at the shadow". *Pincer*: "Pincer: two jaws, one neck". *Spine*: the "shortest human proof spine" of Book-proof compression, step 1. *Trunk* and *mycelium*: "Book-proof compression: trunk, branches, mycelium". *Mirror cut*: below, sharpening move 3. *Two wallets*, *private ink*, *book fold*, *certificate scissors*, *choose your tariff*: below.

### Two wallets, one decoder

Two competing resources (the wallets) pay for the same objects, and a single injective decoder reads the combined payment back without collision. Formally: exhibit two budgets or encodings of each object and one decoder `decode` with a proved left-inverse or injectivity on the exact domain claimed, so distinct objects cannot spend the same combined receipt. The five-colour collapse is the exemplar shape: two resource constraints that each look lossy jointly determine the object once the decoder is proved injective. Falsifier: two distinct objects with identical combined receipts, or a decoder that works only on the sampled family. Lean obligation: state both wallets, the decoder, and injectivity/left-inverse as declarations; counting from the wallets alone, without the decoder theorem, is not this move.

*Field use (#378, five-wide strip).* Each word gets two wallets: twelve units from its column and twenty-four from its row. The decoder forces retained degrees r+d ≤ 6, and floor(24/r)+floor(12/d) ≥ 12+[d=1] pays every retained word. In the adjacent-layer version the whole row pays r(r−1) and the whole column d(d+1), because consecutive integer roots trap a quadratic: p(p+1) − x(2p+1−x) = (x−p)(x−p−1) ≥ 0. The reusable Lean abstraction is `tariff_cap` ([Rectangular.lean](https://github.com/Svyable/500/blob/a4d3e56b14a56d1d72ef29c62e1b31cf31ca7795/novel/378-trifference/two-block/Rectangular.lean#L272)); see [FiveWide.md](https://github.com/Svyable/500/blob/a4d3e56b14a56d1d72ef29c62e1b31cf31ca7795/novel/378-trifference/two-block/FiveWide.md) and [LayerBook.md, "Two wallets"](https://github.com/Svyable/500/blob/a4d3e56b14a56d1d72ef29c62e1b31cf31ca7795/novel/378-trifference/two-block/LayerBook.md#two-wallets).

### Private ink

Exceptional objects pay for their own removal out of a limited, explicitly bounded resource (the ink), instead of being charged to the main budget. Formally: name the exceptional set, the resource, and a proved bound showing total ink spent on all exceptions stays within the resource, uniformly over the claimed family. Falsifier: an exceptional family whose removal cost grows past the ink supply, or ink quietly replenished from the main budget. Lean obligation: the exceptional set, the per-object cost, and the uniform total bound as declarations; a per-case payment with no uniform cap is bookkeeping, not private ink.

*Sharper form: private ink pays twice.* Deleting a globally private symbol both removes an object and reduces the resource alphabet required by the remaining decoder. Lower the wallet intercepts by the saved palette count; the quadratic capacity then drops more than the number of deletions. This is stronger than a plain bounded-exception argument. The second payment must be justified by the actual reduced-palette theorem, not counted as free slack. In #378 it removes the whole additive q-word error at every nonempty adjacent-layer mixture: `collision_rebate` and `exact_adjacent_mixture` in [Rebate.lean](https://github.com/Svyable/500/blob/a4d3e56b14a56d1d72ef29c62e1b31cf31ca7795/novel/378-trifference/two-block/Rebate.lean), written up in [Rebate.md](https://github.com/Svyable/500/blob/a4d3e56b14a56d1d72ef29c62e1b31cf31ca7795/novel/378-trifference/two-block/Rebate.md#svyable-reusable-move-private-ink-pays-twice).

### Mirror cut

Negate, flip the symmetry, and test the boundary: apply the involution or sign/order reversal to the whole statement, transport the witness under it, and check the equality and degenerate cases where the mirror fixes points. This sharpens "Mirror, flip, meet" (move 3) into a cut: the mirrored statement must either prove the original, refute it by a transported counterexample, or expose the exact seam where the two sides disagree. Falsifier: a fixed point of the involution where transport fails, or a boundary case the mirror maps outside the domain. Lean obligation: prove the involution and the transport lemma before counting one side for both; a picture that looks symmetric is not a mirror cut.

### Book fold

Fold a sprawling certificate down to an invariant plus its equality case, retaining the original certificate as a negative control. Formally: name the invariant the certificate was secretly computing, prove the certificate's verdict equals the invariant's verdict on the exact domain, and characterize equality/attainment separately. The unfolded certificate stays in the repo as the falsifier harness: mutate the invariant and require the certificate to catch it. Falsifier: an input where invariant and certificate disagree, or an equality case the invariant cannot see. Lean obligation: the invariant, the agreement theorem, and the equality-case classification as declarations; deleting the certificate after folding destroys the control and is not a book fold.

### Certificate scissors

Cut the derivation at a verified interface, retain its exact contract, and discard the search history. The picture is the power tower: a 1 anywhere in a tower truncates everything above it, and the value is decided entirely below the lowest 1. Applied to derivations: once a layer's interface is verified — exact statement plus standard-axiom audit — downstream work consumes only the contract; the search history that produced the proof (failed attempts, dead ends, agent churn) is discarded, so height above the cut costs nothing and claims cannot compound faster than the evidence. Every new layer must still prove its own interface to the base. Falsifier: a cut at an interface that is merely asserted, or whose contract was weakened to fit the proof, is not a certificate cut; and if a consumer needs anything from the discarded history beyond the contract, the cut was made at the wrong place. Lean obligation: consumers depend on the interface declaration and its axiom audit only, never on the proof term or its provenance.

### Choose your tariff

Choose your tariff: certify two incomparable payment rules, then take the cheaper verified one on each instance. The two witnesses prove neither tariff should be discarded. A tariff is a complete payment rule for one obligation: stated hypotheses in, a bound out, and a certificate that replays. When two tariffs price different features of the same instance, do not pick a winner in advance; certify both, evaluate both on the instance at hand, and pay the cheaper verified price. The per-instance selection is itself part of the certificate, not a heuristic layered on top of two proofs. Falsifier: the minimum of two numbers is a certificate only if both numbers are certificates on that instance — taking the cheaper of a verified bound and an uncertified heuristic proves nothing; and a tariff may be discarded only on a dominance proof (one rule at most the other on every instance), never on a few favourable examples. Lean obligation: the selector is a theorem with two certified branches — from (Cert₁ ⇒ bound b₁) and (Cert₂ ⇒ bound b₂), conclude bound min b₁ b₂ by per-instance case analysis; both branch certificates are hypotheses of the selector, not folklore.

*Field use (#1168, edge partition).* Two certified tariffs pay for the colour count in a triangle-free edge partition. The local tariff is the Lovász local lemma with the exact dependency count d(G) = max over triangles T of Σ_{e∈T} (t_G(e) − 1): it certifies r whenever e(d+1) ≤ r², pricing local dependency concentration. The mass tariff certifies r whenever r exceeds max over edge-subsets F of 3T(F)/|F|, pricing global triangle density. Neither dominates, and the two witnesses are the standing control any claimed dominance must survive. On K₃₀, d = 81, so the local tariff certifies 15 colours (82e ≈ 222.90 < 225 = 15²) while the mass tariff needs r > 28. On a book of 100 triangles sharing a single edge (201 edges, every subset with 3T(F)/|F| < 1.5), the mass tariff certifies 2 colours while the local tariff, with d = 99, needs r ≥ 17. Each tariff is blind to exactly the feature the other prices. Donor LLL: Monteiro, [PALOMAR-2026-12-24-000080](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000080&version=1) (Apache-2.0); full packet with both discharges and the witnesses in `erdos1168-lll-donor-20261223/REPORT.md`.

## 10x Sven

Sven's own compressed checklist, kept in his words. Each line points to the move above that carries it out; nothing here adds a new rule.

- **Upstairs Platonic object shadows downstairs; spot shape before vocabulary.** The full object lives upstairs, the computation sees its shadow. Draw it before naming it. See move 2, "Look at the shadow".
- **Pyramid: base lemmas, apex theorem.** Build from the final declaration down to the irreducible lemmas. See move 1, "Start where we finish", and "Book-proof compression".
- **Bridge exact lemma.** The bridge is one exact missing statement, not a family of related bounds. See "Pincer: two jaws, one neck", step 1, and mycelium.
- **Clone structure.** Transfer the proof plan to a new instance; the clone inherits the plan, never the status. See "Named moves" and move 7 ("Transport across a family only by a proved semantic bridge").
- **Reflect move log, reconstruct stronger bridge.** Record which moves worked and which missed, then rebuild the bridge with the invariant that the miss exposed. See "Pincer", step 5, "Cut again if the jaws miss".
- **Adversary weighted constraints expose deficit: certificate win, failure constraint.** Let the adversary choose weights on the constraints. Either every weighting leaves a deficit, and that is the certificate (the win), or one weighting fails, and that failing constraint is the next target. See move 6, "Grow traps", and the upper jaw of "Pincer".
- **Uniformity gap eliminated, not shrunk.** A smaller gap at more scales is still a gap. See "Pincer", step 5 ("Never label a gap as closure"), and the #460 example.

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
