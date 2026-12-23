# A 57-element set with no ten-mark Golomb ruler

Remove 2, 3, 59, 60 from the integers 1 through 61. By the distance bounds
and reflection argument in [the sharded proof](../../research/golomb57),
seven exhaustive checks exclude all ten-mark rulers. Every subset inherits
the exclusion, so no size below 58 can guarantee a ruler.

Run `python3 generate.py /path/to/donor` at the Hughes commit in
formalization.yaml to compare both files byte for byte. Append `--write`
to regenerate them. The generator combines the original modules in sections,
collects imports and retains the final audits. The sole challenge placeholder
is for Comparator. Run `bash verify.sh` here to check the standalone solution,
including Comparator with nanoda and con-ron, axiom audits and leanchecker.
The sharded run alone does not certify this combined file.

Tyler B. Hughes supplied the checker and soundness argument and adapted
Formal Conjectures definitions. The combined source preserves their notices.
See the repository [Apache-2.0 license](../../LICENSE). Priority remains open.
