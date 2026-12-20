# Six tiles and the classification of their common periodic complements

Sven Hardy Benson · [Statement](Challenge.lean) · [Proof](Solution.lean) · [Two-page obstruction argument](SixTiles.pdf) · [Prior work](NOVELTY.md)

Fix $m=3990=2·3·5·7·19$, $n=m+1=13·307$ and $P=mn=15924090$.
A complement works with a tile if every integer is uniquely the sum of a tile point and a complement point. A period is a translation preserving the complement in both directions. A least period $P$ means the group of periods is exactly $Pℤ$.

## Any five, but never all six

For each row $i∈\{2,3\}$ and column $j∈\{5,7,19\}$ take the points

$$
t_{ij}(x)=3991x+9799440[i\nmid x]+6120660[j\nmid x],\qquad 0\le x<3990.
$$

The brackets are indicators. The three residues modulo $3990,13,307$ are respectively $x,[i\nmid x],[j\nmid x]$. Each tile therefore works with the same lattice $3990ℤ$.

Delete any cell $(a,b)$. Take the integers $z$ satisfying

$$
z\equiv (3990/a)[307\nmid z]+(3990/b)[13\nmid z]\pmod{3990}.
$$

This complement has least period $P$ and works with every remaining tile. No complement with that least period works with all six. Thus checking at most $\omega(3990)=5$ tiles cannot suffice for arbitrary tiles at prescribed least period $m(m+1)$.

## Exactly which complements work with all six?

Among sets admitting $P$ as an ordinary period, the answer is precisely the union of two families. Write $C=\{z:z\equiv f(z\bmod q)\pmod{3990}\}$.

| Domain of the function | Allowed values in ℤ/3990ℤ |
| --- | --- |
| ℤ/13ℤ | Any values lying in one residue class modulo 6 |
| ℤ/307ℤ | Any values lying in one residue class modulo 665 |

Constant graphs belong to both families. Every graph in the first row admits period 51870, every graph in the second admits period 1224930. This explains why the full family fails the least-period test.

**Necessity.** The difference argument in the [book proof](SixTiles.pdf) needs only ordinary periodicity until its final contradiction. It forces all outputs to agree modulo 6 or all to agree modulo 665. In the first case, inputs agreeing modulo 13 force equal outputs modulo 3990. In the second, agreement modulo 307 does so. Dilation by 3991 supplies representatives and fills every resulting fiber.

**Sufficiency.** Given a target integer $t$ and a cell, iterate $g(x)=(t-f(t-t_{ij}(x)))\bmod 3990$. Its outputs agree modulo 6 or 665, respectively. Hence the tile points at those outputs agree modulo the input modulus of $f$. Thus $g^2$ is constant. Its value is the unique fixed point of $g$, giving the unique tile point and hence the unique decomposition.

## What the verifier checks

The two principal statements are Grid.lattice_counterexample, which explicitly identifies the six tiles, and Grid.classify, which uses the very same tile function. Both are in the Atlas426.Newman namespace. Grid.count and Grid.counterexample record the numerical comparison and the existential form. SixTiles.obstruction restates it with addition bijections on pairs and all proper subfamilies.

The five statement placeholders in Challenge are the independent Comparator specification. Solution imports only Mathlib and proves all five results without admissions. Run `lake exe cache get` and `bash verify.sh` with Lean 4.36.0. The standalone audit checks eight axiom reports and kernel replay. The separate full Palomar preflight uses comparator-six-tiles.json.

This combines [the original obstruction](https://github.com/Svyable/500/pull/169) and [the classification](https://github.com/Svyable/500/pull/254). It asserts neither an optimal Helly number nor an unrestricted classification without the period assumption. Developed with substantial AI assistance. See [provenance](formalization.yaml).
