# Signed support of second placements

The signed Latin completion score certifies some of the second permutations that win the online Rota game. Its support is the set on which that score is nonzero.

* [Marks.md](Marks.md) proves an integer formula for every partial prescription in the second row at even order. The proof uses cycles and paths. It also relates this formula to the [Lean proof for arbitrary bases](../476-prime-successor/Enhanced.lean).
* [Six.md](Six.md) classifies the minimum in dimension six over fields of characteristic five when the second matrix has at most six nonzero determinant terms. The minimum is **222** if the field contains $\mathbb F_{25}$ and **225** otherwise. The exceptional case is unique up to the stated equivalences.

The formula and classification are written arguments with exact computational checks. Neither determines the unrestricted minimum, and a zero score leaves the actual game outcome undecided.

## Reproduction

Run from this directory with Python 3.10 or later. Only the final command requires NumPy.

```sh
python3 check_cycles.py
python3 check_222.py
python3 check_sparse.py 6
```

The first check enumerates all reduced squares at orders 2, 4 and 6. The second evaluates the exceptional matrix over the quadratic extension. The third classifies the sparse families and tests the equality case. No data files or solver services are needed.
