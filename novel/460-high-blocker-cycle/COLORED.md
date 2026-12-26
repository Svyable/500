# Actual cube-root colored cycles

The cube-root high-label graph is distinct from the earlier X/3 high-label graph
in this project. Here an edge consists of a translate n-a = l*p*q, with
a in [X,2X), l a prime strictly above sqrt X and at most cuberoot(n-X),
p,q distinct primes strictly above cuberoot(n-X), and all three labels at
most a. The high graph uses vertices p,q and the low factor l as edge color.

For X>=16 and n>=X^2, the exact theorem proves:

* The pair product p*q for a smaller low color is strictly larger than any
  pair product for a larger low color. The generic arithmetic only needs
  a gap of two between low colors and l^2<=n.
* Two distinct high edges incident to the same high prime cannot have
  equal color: their translates differ by at least l*p>X.
* In an even closed high-vertex chain, the alternating pair products are
  exactly equal by cyclic shift. Pointwise strict ordering of paired
  alternating colors contradicts that identity (strict separation of
  ranges is a sufficient special case).
* Consequently no actual simple cycle can use only two distinct colors.
  Its proper colors and closure force it to alternate, with even length.

The actual triangle at X=1024, n=1087763 has translates 43*127*199,
53*199*103, 83*103*127, at offsets 1024,1422,2040. All satisfy the
cutoffs. This is not a forest. Nor is the graph globally rainbow: at
n=1050255 and X=1024 the disjoint edges (157,163) and (107,239)
both have color 41 at offsets 1024 and 1762.

This isolates a genuine high-label incidence restriction, not a theorem
about all blocker graphs, all greedy owners, or pointwise divergence.
It consumes the existing cyclic shift lemma in UpperHalf without changing
its statements. No novelty or independent external attribution claim.

AI-assisted proof development.
