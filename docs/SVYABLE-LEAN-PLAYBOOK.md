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

## Opportunity preflight: an FC sorry is not an open theorem

Before dispatching a proof lane, inspect the exact statement, its current category and all `formal_proof` links in the file. Search the registry by problem number, statement and author, including earlier versions; search open and closed upstream PRs and external proof repositories for the exact variant. Record the actual proof statement and verification scope, license and source pin. An unmerged proof-link PR, an archived result or an editorial rejection does not imply an unresolved theorem. Retire duplicate targets before computing; keep independently useful transport lemmas as infrastructure with attribution.

**Negative control (Dec 23, 2026):** the #751/#739/#110 join scout found four local sorries and missed four earlier closures. [Niedzielski's registered 751 package](https://palomar-registry.org/entry?id=PALOMAR-2026-12-13-000005&version=1) covers 751(i)/(ii); 739's aleph-zero variant has its own registry entry; [FC #7755](https://github.com/google-deepmind/formal-conjectures/pull/7755) links Janoski's exact 110 de Bruijn–Erdős variant, already reviewed and Comparator-checked. The latter was withdrawn from Palomar as a routine corollary; only the FC link policy remains. None is a new proof target.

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

## Named moves: two wallets, private ink, mirror cut, book fold

These names are retrieval cues from the Svyable Math Dream vocabulary, not proof status. A move earns its name only when its exact hypotheses, transformation, and Lean declaration are pinned; resemblance to a past success is a search heuristic, never a lemma. The clone inherits the proof plan, never the proof status.

**Where each name lives.** *Shadow*: move 2, "Look at the shadow". *Pincer*: "Pincer: two jaws, one neck". *Spine*: the "shortest human proof spine" of Book-proof compression, step 1. *Trunk* and *mycelium*: "Book-proof compression: trunk, branches, mycelium". *Mirror cut*: below, sharpening move 3. *Two wallets*, *private ink*, *book fold*: below.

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

### Certificate scissors (the Fibonacci tower cut)

Sven's arithmetic mnemonic: a right-associated tower of positive natural numbers such as `1^2^3^5^8` equals 1. A 1 anywhere in the tower makes its suffix equal 1, so replacing the suffix *above that 1* changes nothing. It does not license deleting a necessary layer below the cut.

**Research move.** Find a certified intermediate statement that every downstream argument can consume as a complete, explicit interface. Separate discovery (which may be enormous, parallel, and disposable) from proof (which must remain replayable). Give the interface a mechanism name and freeze its definition, parameters, input hypotheses, conclusion, imports and transitive axioms at a pinned revision. A downstream lane may replace the old construction history by the certified declaration, but may not replace any premise or strengthen its meaning.

1. Trace backward from the clients to the first common verified declaration. State the contract and the exact transport into each client.
2. Cut away independent search history, duplicate derivations and agent ownership from the downstream proof. Preserve the actual proof source, required artifacts, pins, checks and provenance.
3. Replay the clients against the cut. Require a dropped-premise control or a deliberately incompatible replacement to fail. Under an equivalent implementation, require the same client endpoints. If a proof still reaches across the cut for a hidden assumption, the interface is incomplete.
4. Treat a lost worker as a restart from the last verified contract, not permission to trust an unfinished assertion. Fair replacement restores progress only when the needed work and inputs are available; a valid base alone does not prove every extension.

**Lean obligation:** an exact contract theorem, explicit client composition lemmas, an audited dependency closure and an interface-mutation negative control. If a proposed compression removes a necessary proof input, it is a falsifier, not a certificate scissors move. Height is free only in the mnemonic; actual proofs still require checked interfaces.

**Field example (#460):** `proper_mean_26` and the exact `properSum_eq` bridge cut through the earlier 42-bound bookkeeping, certifying both finite conventions and dyadic returns without duplicating the original charging proof. See [#344, exact audited head](https://github.com/Svyable/erdos-460/tree/bdb86017fa221f52818acf0f25da667a13f252f8) and the [kernel replay](https://github.com/Svyable/erdos-460/actions/runs/51513068101). The 1.8262 limiting majorant is a different, still-unverified interface; do not import its numerical evidence as a theorem. **Field example (#30):** `restrictedSteiner_all_k` composes with `tripleGraph_sharp_witness` to obtain the actual integer witness `repair_keep_one_cap_sharp` ([#102, exact audited head](https://github.com/Svyable/erdos-30/tree/c6ebfa9ebc9a2a406777cd18bbb812ec5036c49c)); the clients consume degree and linearity, not the details of the Bose/Skolem construction.

### Cap the cake, then switch the slope

When a layer-cake tail counts a subset of a fixed population, cap each individual layer by the population before summation. Do not pay for impossible excess. Then keep the original cutoff variable symbolic; compute its one-step cost difference and locate the sign change instead of guessing the cutoff.

**Exact field mechanism (#460(ii)).** With population N, first three layer tails cost at most N each, later geometric remainder at most N and period correction at most 8N. Thus `minFac_level_sum_le_12` gives ≤12N, near charge ≤24N, far charge ≤2N, and `proper_mean_26` gives ≤26N. `proper_dyadic_52` and both FC conventions follow; all eight named declarations are audited at [bdb8601](https://github.com/Svyable/erdos-460/tree/bdb86017fa221f52818acf0f25da667a13f252f8), [replay](https://github.com/Svyable/erdos-460/actions/runs/51513068101). The original registered 42N remains true.

For row density x and integer p≤L, the cost is 1/L + x Σ_{p≤d<L}1/d. The difference at L+1 is (x−1/(L+1))/L. Under x=c/N, c,N>0 and pc≤N, `finite_cutoff_minimum` proves the global optimum at floor(N/c), including ties; [4c91914](https://github.com/Svyable/erdos-460/tree/4c9191473de5112696231ab26b623d9e804c0073), [five audited declarations and replay](https://github.com/Svyable/erdos-460/actions/runs/51515033247). Grouping actual least-prime rows into the sharper finite majorant is a separate ongoing interface. The limiting 1.8262 majorant is written evidence, not this Lean theorem or the true greedy mean.

**Negative controls:** a bound 4N on a subset of N exposes the wasted first-layer charge; a cutoff smaller than p is outside the domain, and a cutoff past the sign change need not improve the cost. **Transfer:** use population probability ≤1 before summing event tails in finite-distribution and policy-loss certificates; optimize the actual statewise cost not a guessed global threshold. Prove the new cost difference and domain before cloning. No claim that this solves rough pointwise divergence.

### Borrow a design, return its missing vertices

Sometimes the sharp object is easier to construct in a nearby admissible size. Prove a controlled deletion loss, construct at the admissible size, then restrict and transport back to the exact target. The deletion budget must be in the same units as the obstruction.

**Exact field mechanism (#30).** A Steiner triple system of order n≡1 or 3 mod 6 exists by explicit odd cyclic Bose or even cyclic Skolem construction. Deleting R vertices removes at most |R| incident blocks per surviving vertex, because each pair occurs at most once. The next admissible order n≥k costs at most three deletions, yielding degree at least `tripleDegreeCap k`. Composing `restrictedSteiner_all_k` with `tripleGraph_sharp_witness` gives real integer Sidon witnesses in `repair_keep_one_cap_sharp` for k≥5: exact extra deletion cost for keeping one selected mark is max(0, floor((k−1)/2)−1−1_{k mod 6∈{4,5}}), matching the earlier upper bound. [c6ebfa9](https://github.com/Svyable/erdos-30/tree/c6ebfa9ebc9a2a406777cd18bbb812ec5036c49c), [13 module replays](https://github.com/Svyable/erdos-30/actions/runs/51513156182).

**Negative control:** demanding a regular triple system on an inadmissible order violates parity/divisibility; the false Fano-degree test is rejected. A restriction of a non-linear family can lose more than one block per deleted vertex. **Transfer:** finite graph/hypergraph coloring, extremal packing, or matching witnesses near an admissible design order. Require pair-uniqueness or the corresponding bounded-incidence deletion lemma before reusing the budget. This exact repair model is not the unrestricted #30 asymptotic coefficient.

### Omit a row, then count by rank

An almost extremal union that remains large after deleting any component cannot pay with private elements. Push equality through the incidence count, then use a second invariant per rank to rule out configurations that global counting allows.

**Exact field mechanism (#650):** given the five-row ≥13 theorem on the common-window four-hit model, six rows on thirteen marks would have no private marks, requiring ≥26 incidences despite only 24. Seven rows on fourteen marks likewise force every mark to have degree two: each rank's seven incidences would need to pair, impossible under the proved same-rank bridge. `six_four_window` and `seven_four_window` give sharp 14 and 15 marks, with actual lattice witnesses. [8a8d5e9](https://github.com/Svyable/erdos-650/tree/8a8d5e98c1909e2e5d866b0afd1982a864e98007), [five replays and 44 audited declarations](https://github.com/Svyable/erdos-650/actions/runs/51498752584).

**Negative control:** without deletion stability one can have private marks; without rank preservation an even total of incidences does not force an even tally in each rank. **Transfer:** degree-two extremizers in Sidon hypergraph repair or Boolean support classification; prove the per-class conservation law rather than assuming global equality implies local equality. The mixed four/five/six-hit double-contact cut is written only; full ≤6-hit #650 assembly remains open.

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
