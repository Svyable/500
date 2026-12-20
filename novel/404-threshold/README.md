# Six is the sharp threshold at every length ≥ 3

Fix an integer n ≥ 3. Seek n finite subsets of the integers and one positive integer P. Every deletion must admit a common translation complement of **least** period P. The full family must have no such complement. The complement may change with the deletion.

[Threshold.lean](Threshold.lean) proves that the least possible size of even the smallest member is **six**, for each n separately. The period can depend on n.

* Any two members survive some deletion together. Counting via unique representations forces their cardinalities to agree. Zero is impossible. Singletons force the whole line as complement.
* A prime-power member would serve as an [anchor](../426-period-spectrum/Anchor.lean). Each pair with the anchor admits the prescribed least period, so the anchor theorem gives a common complement for the whole family. This excludes every remaining cardinality below six and every positive prime power.
* The [unbounded construction](../404-no-helly/Solution.lean) supplies the matching family. We transport its predicate tiles into finite sets with exactly six elements, preserving uniqueness and the exact period subgroup. Distinctness follows from deletion criticality itself.

The new contribution is the sharp synthesis and formal bridge between two existing results in this repository. The individual prime-power classification is related to [Hu, Wang, Wang and Zhu](https://arxiv.org/abs/2611.22849). No priority claim is made. This does not classify larger non-prime-power cardinalities, nor does it rule out shorter common periods. The examples share the ordinary complement 6ℤ.

[CI](../../.github/workflows/404-threshold.yml) compiles the dependency chain from source, replays each module and checks the endpoint axioms.
