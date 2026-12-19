# Classical lower bound for the Erdős matching conjecture

The only claim is the lower bound from the clique construction and the hitting-set construction, for natural numbers r,n,k with 0<r, 0<k and r*k−1≤n. The ambient vertices are labeled by Fin n, matching means pairwise disjoint edges, and arithmetic uses truncated natural subtraction. Neither the conjectured upper bound nor the numerical example is submitted.

Source and attribution: [Svyable's FC proof](https://github.com/Svyable/formal-conjectures/blob/cf3676124b22b0bf945745c5365e96d6577fc53d/FormalConjectures/ErdosProblems/1020.lean); classical constructions as described in [Erdős Problem 1020](https://www.erdosproblems.com/1020). Formal Conjectures Authors copyright retained; the staging split was prepared with OpenAI assistance.

The small shared definition module preserves the source finite-family definitions. The solution does not import the challenge. For replay from this directory: `lake exe cache get`, `lake --wfail build Solution Audit`, and separately `lake build Challenge` (its one placeholder is intentional). The comparator target is `Erdos1020.erdos_1020.variants.lower_bound`. This staging snapshot is not a registry submission.
