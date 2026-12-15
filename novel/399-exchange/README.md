# Atlas 399 · Exact exchanges around the 36-word code

Let K be the [four-plane construction](../399-five-occupied/README.md).
For a trifferent code C in the full ternary cube of length 11, put
d = |K ∖ C|. The maximum of |C ∖ K| is given below. The outsiders
can belong to arbitrary cosets. The same bounds hold after any common
coordinate permutation and independent symbol permutations.

| d | Sets admitting an outsider | Maximum additions | Maximum size |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 36 |
| 1 | 0 | 0 | 35 |
| 2 | 0 | 0 | 34 |
| 3 | 72 | 1 | 34 |
| 4 | 2268 | 2 | 34 |
| 5 | 34704 | 3 | 34 |
| 6 | 342558 | 4 | 34 |
| 7 | 2440584 | 5 | 34 |
| 8 | 13275963 | 6 | 34 |
| 9 | 56828976 | 7 | 34 |
| 10 | 194463036 | 8 | 34 |

The middle count records deletion sets permitting at least one outsider.
The final column adds the maximum back to 36 − d.

Thus any code with at least 35 words sharing at least 26 with K is
contained in K. In particular a 37-word code can share at most 25.

## A cyclic switch

Number the words from zero in the order described below. Take the cycle

    0 9 18 33 3 12 21 27 6 15 24 30

On these words interchange 00 and 21 in positions six and seven
(one-based), keeping all other coordinates. The twelve new words
together with the 24 untouched ones form another 36-word code.
For each new word, exactly the two adjacent old words on the cycle
form a bad triple with it and some untouched word. Delete the first
d old words and insert the switched versions of the interior d − 2
words. This attains 34 for every d from 3 through 11. Python checks
the adjacency assertion and all triples separately. The upper bound
at d = 11 remains unchecked. The full switch shows that an overlap
threshold for containment must be at least 25.

## Exhaustion argument

* For each of the 177,111 words u outside K, make an edge for each
  pair in K that fails to separate with u. A deletion set admits u
  individually exactly when it covers these edges.
* In split, lost and kept are disjoint. For an uncovered edge, branch
  on its first deleted endpoint in bit order, requiring every earlier
  endpoint to stay. This partitions all feasible continuations. Stop
  if an edge remains at zero budget. Once all edges are covered, every
  free bit is optional. Unlike a list of minimal covers, these terminal
  rules give exactly one match per feasible (deletion set, u).
* Expand the low 18 bits subject to reserving all forced high deletions.
  For each low mask expand the high half using the remaining budget.
  This produces the exact candidate pool for each mask. Untouched masks
  have maximum zero.
* In search, each candidate individually extends the current code.
  After selecting one, filter each earlier candidate against it and
  every retained or previously chosen word. This tests all newly
  formed triples. Descending order visits each subset once unless
  even adding every remaining candidate cannot improve the record
  for that d. For a pair of outsiders the union of coordinate separation masks
  must contain all retained indices. For a third outsider, start with
  the 11 positions where the pair differs and clear positions where
  the third matches either symbol. A surviving bit witnesses separation.
  The original K is trifferent, checked directly in Python.

## Replay

Run with GCC and Python 3.10 or newer.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror exchange.cpp -o exchange
./exchange > census.txt
python3 verify.py < census.txt
```

Bit 9j + 3x + y deletes the word at offset j with parameters (x,y),
all zero-based. Addition IDs use the first coordinate as the least
significant ternary digit. The last record for each positive maximum
supplies its witness. Python checks each record by enumerating triples
and compares summary counts with the reference run. The upper bounds
depend on the C++ exhaustion. No Lean verification or priority claim.
