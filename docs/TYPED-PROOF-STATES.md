# Think in Lean: the typed-state loop

Use Lean goals as the common language of the swarm. A human picture is the
discovery surface; a typed obligation is the contract. This protocol extends
[Start where we finish, Pincer and Certificate scissors](SVYABLE-LEAN-PLAYBOOK.md),
not the mathematical proof rules themselves.

## One state, one move

1. **Freeze the apex.** Save the independent Challenge statement, exact
   environment (Lean, Mathlib commit, imports, options), names, source SHA,
   and scope. A syntactic hash is an identity check; definitional equality
   and the release Comparator decide statement fidelity.
2. **Expose the neck.** Write a named auxiliary theorem with all necessary
   hypotheses. Keep every remaining obligation explicit. Record the actual
   elaborated goal and local hypotheses, not the prose guess at them. A
   diagnostic `sorry` may mark a scratch goal only; never count it as a proof.
3. **Name the move before the tactic.** Choose one structural move (mirror,
   pincer, tariff, book fold, etc.). Write its expected post-state first.
   A lane gets a state and its ownership boundary; other lanes may read it,
   but cannot alter its contract. A new pass earns credit only if it
   removes an obligation, changes the evidence-backed wall, or kills a
   predeclared route with a falsifier.
4. **Apply and inspect.** Execute the minimal tactic/lemma; compare actual
   and expected goals. The tool's returned state, not the agent's
   confidence, determines the next move. Reconstruct context when
   necessary; a pretty-printed goal alone is not a portable theorem.
5. **Scissors and compose.** Once an exact typed interface replays, use it
   as a lemma, not as copied history. Extract useful sublemmas only if
   they consume explicit premises and can be independently applied.
6. **Lock and mutate.** Compare the candidate with the original Challenge.
   Mutate the target or premises, inject a custom axiom, introduce an
   admission, and omit a dependency. Ensure the appropriate gate catches
   the change. A changed goal that is definitionally equal is not a
   weakened statement. Do not mistake a failed tactic for a falsifier.
7. **Release.** No external search tool is part of the trusted proof.
   Exact pinned warning-fatal Lean build, zero admissions/unsafe axioms,
   independent replay and Comparator remain the release requirements.

### Tool adaptation (optional AXLE)

[Axiom Lean Engine](https://github.com/AxiomMath/axiom-lean-engine) is an
MIT Python client/CLI for a hosted Lean utility service; see
[Xin et al., arXiv:2606.26442](https://arxiv.org/abs/2606.26442).
Use the same workflow with local Lean; no engine installation, API key,
service dependency, or automatic upload is required.

- `extract_proof_states` exposes goals per line; `extract_decls`,
  `have2lemma`, `sorry2lemma`, `merge`, and `normalize` are candidate
  decomposition tools. The interface must be verified after extraction.
- `verify_proof` checks the candidate against an independently written
  signature. `check.okay` only means compilation; always inspect failed
  declarations and diagnostics. Set `ignore_imports=false` explicitly;
  the service otherwise may substitute imports.
- For mechanical repair allow only `remove_extraneous_tactics`,
  `apply_terminal_tactics`, and `replace_unsafe_tactics` as sandboxed
  suggestions. Never accept `insert_sorries`, binder/option changes, or
  relaxed transparency as final proof evidence. Recompare the repaired
  statement and require no admissions. Do not upload private or
  unpublished source without the maintainer's authorization. Use public
  snippets or deliberately synthetic examples.
- A remote service uses its own cached environment. A version label alone
  does not pin our Mathlib or custom imports. Keep the local kernel,
  `leanchecker`, and Comparator. AXLE explicitly warns about adversarial
  Lean metaprogramming in its verification model.

## Dec 24 pilot, Lean 4.36.0

The following tests are real calls to the hosted service on public/synthetic
source, not a proof or safety claim about every AXLE request. Requests used
`ignore_imports=false`, no permitted admissions. The tested executor was
`8759f5fb98d1e870ff77836bdb0f8f00ed838b14`.

| Control | Observed |
|---|---|
| Correct module theorem | verify accepted (request 5d04a7ab-4e47-465a-8ec2-d5a8bb1fd89e) |
| Same name, weaker conclusion True | verify rejected (9ddd2bc9-5397-40a8-a0d6-22696a8a6514) |
| Custom axiom False used by module theorem | verify rejected (5567fb15-2c84-4922-a92c-a10d5c357001) |
| Admission | check compiled, failed-declaration list nonempty; verify rejected (cf23f65d-621f-477c-8590-dfe9b44b2122) |
| Definitionally equal restatement | verify accepted, expected |
| Extra tactic after closing proof | explicit restricted repair removed one tactic (26ba0246-39fc-4642-a7c8-c9339f4e3865) |

### First mathematical application: #460 five-prime tariff

Start at the finite all-admissible mean cap 19/10. The existing transfer
has a head potential inequality plus a tail and finite-period error,
each made arbitrarily small. Thus the only new analytic neck needed
is a tighter finite head potential (with margin). Instead of trying
unrelated routes, keep the same invariant and add one exact prime row.

Let `row(r,p,L)=1/L+(r/p)∑_{p≤d<L}1/d`. The first four prime
rows cost exactly 725419242731/702742540500. The next row has residual
8/35, p=11, cutoff 48 and residual after payment 16/77. The single
inequality to prove is

  fourHead + row(8/35,11,48) + (16/77)(2−log(16/77))
    + 3(16/77)/11 ≤ 379/200.

This follows from (77/16) < (17/16)^26 and
log(17/16) ≤ 1/16, giving −log(16/77) ≤ 13/8, followed by exact
harmonic/rational arithmetic. AXLE accepted the independently specified
scalar theorem (request cad74792-e30c-46cc-b479-a4e11ca49595):
0.758s reported total Lean work, 5.26s wall time for verification,
first mathematical draft. Substituting 1.88 as the bound failed
(09afb2dc-e79f-4e82-8313-a552b6c1ab85). The pure local candidate
[SharpPopulation.lean](https://github.com/Svyable/erdos-460/blob/9704788dc083e48a3a43526cc237a4c5ea663cc0/research/1081-depth-tariff/SharpPopulation.lean)
states the same neck and its composition into eventual mean ≤19/10
and at least 21/40 of endpoints universally good at threshold 4.
Full local exact-head CI/replay is pending; no stronger population
theorem is claimed by this pilot until it passes.

## A/B scorecard

Keep the old workflow as baseline. On a *fixed exact target* and pinned
input, compare time to an audited closure, actual proof attempts,
change in live obligations, accepted dependency edges, false acceptances
under controls, and CPU/retry waste. Pre-register the stopping rule.
Do not compare an easy scalar goal against an entire historical proof.
The pilot demonstrates a fast useful feedback seam and clean controls,
not yet a controlled superiority result on a complete problem.
