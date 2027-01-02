# Three residue buckets for Erdős 1143

**Status:** the finite r=3 specialization is independently kernel-replayed in Lean 4.36,
with an exact finite regression checker. No conjecture resolution or novelty claim.
Source owner: Sven Hardy Benson, AI-assisted. General r remains a written argument.

The exact current [Formal Conjectures problem](https://github.com/google-deepmind/formal-conjectures/blob/8f887c20fab71e8d11e27b45393c615fafe8b678/FormalConjectures/ErdosProblems/1143.lean)
uses once-counted integer multiples in a block and asks for an asymptotic order
when the real length ratio is at least three. The classical finite lower bound
in that file is (4|P|\le |S|^2) for blocks of length at least twice the
largest modulus. The stronger asymptotic bounds from the
[Ulam draft note of 29 April 2026](https://www.ulam.ai/research/erdos1143-partial.pdf)
and [Green–Ruzsa](https://arxiv.org/abs/1712.02108), applying Katz–Tao
sum-difference estimates, are not replaced by this finite certificate.
For length ratio at least three, that literature already yields the
asymptotic exponent (6/11), stronger than our square-root order.

## Exact finite argument

Let P be a finite set of primes greater than three, each at most M,
and let S be their union of multiples in the integer interval (a,a+k],
where k≥3M. For each p in P, the first three consecutive multiples
strictly after a are all in S. They occupy each residue class modulo
three once. For each distinct pair of residue classes i,j, send p to
the ordered pair of its corresponding two multiples. Its absolute
difference is either p or 2p. Distinct odd primes cannot give the same
difference in these two forms, so this map is injective. If c0,c1,c2 are
the residue bucket sizes, then

    |P| ≤ c0 c1,   |P| ≤ c0 c2,   |P| ≤ c1 c2.
    9 |P| ≤ (c0+c1+c2)^2 = |S|^2.

The last step follows by adding the three pair inequalities and using
the nonnegativity of squared pairwise differences. For arbitrary prime
sets discard 2 and 3; the corresponding covered positions form a subset
of S. Exact control: P={5}, a=0, k=15 yields S={5,10,15}, equality.

The same **written** argument works with any integer r≥2, block length
at least rM, and primes p>r: the first r multiples occupy each residue
class modulo r once, and pair differences dp with 1≤d<r are uniquely
attributable to p by primality. Thus every pair of distinct buckets has
product at least the number of retained primes; summing and applying
the sum-of-squares inequality gives r²|P|≤|S|². The Lean theorem here
is deliberately the r=3 specialization.

## Exact verification receipt and reproduction

Lean 4.36.0, Mathlib v4.36.0 commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Package manifest records
the corresponding dependency revisions. The corrected proof source
[`799157a2`](https://github.com/Svyable/500/commit/799157a2b9e1a51ea5729c642299ec9881d530c2)
(Residue.lean blob `ad24394764892b5ad0d49cb487dbfb2a117aa509`) passed the
[focused exact verifier](https://github.com/Svyable/500/actions/runs/53268238857/job/164962569373)
at workflow commit `4975af73353586f04f9dcade3ac4cc2bb444fde6`: 1,976 native
build jobs, direct warning-fatal source, 15 named standard-only axiom
reports and independent fresh module replay, with exact checker and lock
pins. The original failed attempt is superseded, not counted as evidence.
Ordinary integration CI is separate; its result is not claimed by this historical receipt.

From this directory:

```sh
node check.mjs
lake exe cache get Mathlib.Data.Nat.Prime.Basic Mathlib.Data.Finset.Prod Mathlib.Order.Interval.Finset.Nat Mathlib.Tactic.Linarith Mathlib.Tactic.SplitIfs
lake build
lake env lean -DwarningAsError=true Residue.lean
lake env leanchecker --fresh --verbose Residue
```

Audit the named definitions and theorems in Residue.lean with
`#print axioms`, allowing only the standard Lean axioms. Confirm
all exact source, lock and toolchain pins. The bounded JS checker
independently checks 183,960 blocks and 2,488,320 injected pairs;
these are arithmetic regressions only.

## Parity refinement

The separately verified [parity refinement](Parity.md) splits the three
residue buckets by parity. If C_same and C_opp are the same- and
opposite-parity capacities across distinct residue pairs, it proves
|P| ≤ C_same and 2|P| ≤ C_opp, simultaneously with the original square
bound. Exact focused proof receipt: [53277353771 / 164991835935](https://github.com/Svyable/500/actions/runs/53277353771/job/164991835935).
This strengthens the finite accounting bound, not the asymptotic exponent.

## Exact parity equality characterization

The [rigidity refinement](Rigidity.md) is independently kernel-replayed.
For nonempty prime families in the same finite block regime, equality in
both parity inequalities holds if and only if there is one selected
prime and exactly three covered positions. The proof uses an exact cubic
count and affine extrema of the saturated prime-triple pair maps. The
[focused verification](https://github.com/Svyable/500/actions/runs/53284083322/job/165013255300)
checks the exact 17 new public theorems as well as both earlier modules.
The original asymptotic problem is not resolved.
