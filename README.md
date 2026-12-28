# e(16,5) = 65,116 — root-only mechanical preflight snapshot

The exact theorem `KleitmanE165Cert.e16_5` states both the upper bound
and attainment for duplicate-free 16-bit-mask families with no five
pairwise disjoint distinct members. It is the finite s=5, m=3 instance
of the Erdős–Kleitman problem. No uniqueness or general-m claim is made.
The attaining family P(5,3,4) is Frankl–Kupavskii's Definition 3 ([arXiv:1607.06122v2](https://arxiv.org/html/1607.06122v2), J. London Math. Soc., 2017). Chi–Wang restate it as P(3,5,4;L), |L|=3 ([arXiv:2605.06389](https://arxiv.org/abs/2605.06389)). The ell=4 case at s=5 is outside Frankl–Kupavskii Conjecture 1's ell≤ceil(s/2) scope and not covered by the cited large-s results. The separate exact
LP-dual upper certificate is the contribution here; historical priority of
the finite endpoint remains unestablished. The larger-s results
([arXiv:2612.09792](https://arxiv.org/abs/2612.09792)) provide background,
not a proof of this s=5 endpoint.

## Immutable proof provenance

Source: Svyable/500 #379, [f33418e5](https://github.com/Svyable/500/tree/f33418e5af100eeb97683392438b064b4bbdcf7f/novel/kleitman-e16-5/package).
The source Challenge.lean (Git blob dd614a8d1645dd46ac6ec2a08b4137738e91dc33)
and Solution.lean (Git blob 5cdc86f0845f935f6889dd413880090ede0ecd1e) are
carried over with comment-only changes: the module docstrings now credit the
attaining family to Frankl–Kupavskii instead of Chi–Wang, and the Challenge
docstring no longer carries a registry-status line. Current blobs:
Challenge.lean 0a0e317e570c9b94ebbec2c1fd35aff6f216b31e, Solution.lean
3c027cd86e45ee851a2fb95d423b5c04a1097af6. Check with
`git diff cfe1fe249cde796e0c99051b66b1a00c8bba56de -- Challenge.lean Solution.lean`.
The latter is a concatenation of the original certified CertDefs/CertMain/
CertValid/CertCoeff0–15/CertFinal proof modules, with the original certificate
checks discharged by kernel decide. The nested independent generator/checkers
are available at the source pin. No proof content or theorem statement was
changed. License: Apache-2.0, identical repository-root licence blob.

This is a root-only project because Palomar checks module-system and source
constraints repository-wide. **Never merge this snapshot into main.**
The root-only export has no dependencies beyond core Lean 4.36.0.

## Mechanical preflight, not registration

The dedicated push workflow checks literal source blobs, source limits,
warning-fatal proof build, standard axioms and independent leanchecker;
it runs mandatory Comparator with Lean's kernel, NanoDa and con-ron (two
con-ron workers, which keeps it inside a 16 GB runner), and independently
calls the official pinned PalomarSubmission workflow
063828e4d5a13cb3a5f7a5f853b3c320e2d980dc in full mode using the selected
root comparator-kleitman-e16-5.json. No registry action is executed by this workflow.
An exact-head successful receipt is required before describing the package
as mechanically preflighted. External human review and priority remain
outstanding.

The Comparator configuration names no definition holes, so `Disj` and `No5`
are compared in full (body included) through the theorem's declaration
closure, not only by type.

This unique Comparator filename establishes a separate Palomar registration identity; no Lean proof content or theorem statement was changed. The immutable snapshot must not be merged into main.
