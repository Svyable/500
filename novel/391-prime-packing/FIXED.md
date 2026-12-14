# Prescribed patterns have rational cutoffs

Use the [universal tests and strict missed-fraction convention](CUTOFF.md). Fix a finite pattern $H$ of natural numbers containing $0$ and at least one positive offset. The target set is arbitrary. Write $\tau_H(W)$ for the fewest points one must delete from $W$ to destroy every translate of $H$.

## One optimizer for every tolerance

Let $w$ be the largest gap between consecutive offsets, or simply $\max H$. Choose a positive $M$ and a collection of primes dividing $M$, with one residue per chosen prime, such that the union of these classes covers $[0,w)$. Such a choice always exists, for example by using a different prime at each site.

[fixed_optimum and rational_cutoff](FixedOptimum.lean) give the exact answer for **fixed** $H$. For all positive $p,q$ and every permitted exponent schedule $e$,

$$
\mathrm{Achievable}(H,p,q,e)
\iff \frac{p}{q} < \max_{\substack{\varnothing\ne W\subseteq [0,M)\\ W\ \mathrm{admissible}}}
\frac{\tau_H(W)}{|W|}.
$$

The maximum is attained. One optimizing admissible set works for all $p,q,e$ as a finite certificate. The universal sequence obtained by amplification may depend on those parameters. The cutoff is rational with reduced denominator at most $M$. Equality fails. For inadmissible $H$ the maximum is zero.

[accepts](FixedDecision.lean) is a Boolean decision procedure given such a period. Enumerate subsets of the period, check admissibility only at primes up to their sizes, and examine subsets for surviving translates. A starting point of a translate must lie in the subset because $0\in H$. The bound can be enormous. The proof gives decidability without a practical runtime guarantee.

**Why a bounded search works.** Any admissible set misses some residue at each chosen prime. A single shift aligns the entire covering with those omissions by the Chinese remainder theorem. Hence an empty interval of length $w$ starts within every $M$ consecutive sites. No translate can cross it. If a witness straddles the interval, at least one side still works, since two cheap deletions would combine into a cheap deletion of the whole witness. Repeat and translate down to obtain a witness inside $[0,M)$. [FixedWindow.lean](FixedWindow.lean) proves each step. The original [finite criterion](Transfer.lean) supplies the converse.

## Exactly when dilation helps a triple

For $H=\{0,a,a+b\}$ with positive gaps, take the reduced and oriented period $m$ from [the variable-dilation result](TRIPLES.md), and put $c=\lceil m/3\rceil$.

* **If $m$ is divisible by three**, an admissible triple itself gives the optimal fraction $1/3$. Dilation cannot improve it.
* **If $m\equiv 2\pmod 3$**, [fixed_gap](TripleEndpoint.lean) requires $mpM+q<cqM$ for every achievable tolerance. Thus the fixed cutoff is at most $c/m-1/(mM)$. For example, the rational tolerance $(2Mc-1)/(2Mm)$ fails at this spacing for every schedule and succeeds at all positive multiples of some dilation for all permitted schedules.

These are the only cases. [dilation_gain](TripleDichotomy.lean) gives the equivalence for all admissible triples. In the second case no fixed spacing can realize the entire open range of variable-dilation tolerances.

The strict improvement comes from an endpoint. Work with the oriented primitive gaps $r,s$, so $m=2r+s=3c-1$. Every vertex $x$ has colors $x+3jr$ modulo $m$ for $0\le j<c$. Let $R$ be the largest vertex. A copy using $R$ must end there. Its middle vertex $z+r$ has last color

$$
z+r+3(c-1)r=R+(r-1)m.
$$

This is the first color of $R$. The deletion of that color can spare $R$. Averaging saves one incidence in total, giving $m\tau_H(W)\le c|W|-1$ for nonempty finite hosts. Reflection and removal of a common factor preserve host size in the witness argument.

## A closed formula at small divisibility

[third_iff](TripleThird.lean) proves that whenever at least one gap is nonzero modulo three, achievability is equivalent to admissibility and $3p<q$. Inside any admissible host, two offsets of a surviving copy coincide modulo three. The omitted residue determines which class contains the singleton. Color the singleton class separately and alternate along the gap between the other two vertices. Every copy sees all three colors, so deleting a smallest color suffices.

In particular, for every positive even $d$ with $3\nmid d$, the fixed triple $\{0,d,3d\}$ has cutoff $1/3$, while its variable-dilation cutoff is $2/5$. The finite algorithm also covers the remaining prescribed spacings. No simple closed formula for all of their values is claimed.

## Priority and checks

* The interval-covering device is classical. See T. R. Hagedorn, [Computation of Jacobsthal’s function h(n) for n less than 50](https://hagedorn.pages.tcnj.edu/files/2022/08/Jacobsthal.pdf), §2, especially Definitions 2.1–2.2 and Remark 2.3.
* For ordinary covering by translates see [Bollobás, Janson and Riordan](https://doi.org/10.1002/rsa.20346). The unrestricted three-point constant and its periodic construction are credited in [TRIPLES.md](TRIPLES.md) to [Frankl, Kupavskii and Sagdeev](https://arxiv.org/abs/2203.03873) and earlier work.
* The results here concern the extra admissibility condition on the finite host. Searches for the combination of admissible tuples, translate deletion, covering density and universal tests, including indexed Lean sources, found no matching fixed-pattern result. This is a limited search. Mathematical and formalization priority remain unconfirmed.
* Run `bash check.sh` for the formal checks. [check_fixed.py](check_fixed.py) independently computes minimum hitting sets for every gap pair fitting on 14 sites and all nonempty hosts there. It compares 1,277,874 cases, including 917,448 endpoint inequalities, and checks the predicted optimum over all 128 nonempty admissible hosts for 74 shapes. This small experiment supplies no proof dependency.

No assertion about the existence of prime shifts follows without a separate approximation hypothesis.
