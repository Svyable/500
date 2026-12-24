# A 57-element set with no ten-mark Golomb ruler

Remove 2, 3, 59, 60 from the integers 1 through 61. By the distance bounds
and reflection argument in [the sharded proof](https://github.com/Svyable/500/tree/bd0e261902fb6c14ac2552fd977e9a9bcbb2d02c/research/golomb57),
seven exhaustive checks exclude all ten-mark rulers. Every subset inherits
the exclusion, so no size below 58 can guarantee a ruler.

The identical [original package](https://github.com/Svyable/500/tree/a2aa587984ebfcdb3b2f5373cbc4859a62f300a8/novel/golomb58)
contains `generate.py` and its source inputs. At that pin, run
`python3 novel/golomb58/generate.py /path/to/donor` with the Hughes donor at the
commit in `formalization.yaml` to reproduce both exact Lean files byte for
byte. The generator combines the original modules in sections, collects
imports and retains the final audits. The sole challenge placeholder
is for Comparator. Run `bash verify.sh` here to check the standalone solution,
including Comparator with nanoda and con-ron, axiom audits and leanchecker.
The sharded run alone does not certify this combined file.

Tyler B. Hughes supplied the checker and soundness argument and adapted
Formal Conjectures definitions. The combined source preserves their notices.
See the [Apache-2.0 license](LICENSE). Priority remains open.

This root-only Palomar snapshot deliberately omits unrelated Svyable/500
files. `Challenge.lean`, `Solution.lean`, and `comparator-golomb58.json` are byte-identical
to the original package. The local Lake manifest fixes the same Mathlib revision.
**Do not merge this isolated submission-snapshot branch into main.**

This unique Comparator filename establishes a separate Palomar registration identity; all Lean source blobs are unchanged. The immutable snapshot must not be merged into main.
