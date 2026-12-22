# Erdős 709 • Distinct shifts and residue energy

This project uses the [same matching definitions](../vertical/Hall709.lean) as PR 332. For a finite set A of positive integers at most M and k ≥ 1, consider (s, s+3kM] for any natural start s. The statements also apply when the inputs are all at least two and M is the maximum, as in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/41fb62036c6ef73383f2ab65df0fb7d22b9bf81e/FormalConjectures/ErdosProblems/709.lean).

## A necessary condition for failure

Fix D ⊆ A. Let U be the union of the multiples in the window of the members of D. Let W be the set of distinct products dt for d in D and 1 ≤ t ≤ k. Write E for the number of ordered triples (d,x,y) in D × U × U satisfying d | 2(x−y), including the diagonal.

**Erdos709.product_energy** (in namespace Erdos709) proves

    k |W|² ≤ |U| E.

If matching fails, **obstruction** supplies one D with |U| < |D| and k |W|² < |D| E. Consequently **average_cube** gives a matching if k³ ≥ C² R |A| and every deficient D satisfies both |D| k ≤ C |W| and E ≤ R |D|². These are explicit hypotheses. Obtaining subpolynomial losses for general deficient sets, or proving a sufficient joint estimate, remains open here.

**Erdos709.separated** proves the matching outright if 2|A| ≤ k³ and every pair of distinct inputs has lcm greater than 6kM. More generally **matching_of_cap** requires H(1+H)|A| ≤ k³ if each positive integer up to 6kM has at most H divisors from A, H ≥ 1.

## Count paths using distinct shifts

Retain any set P of pairs (d,t), with dt taking each value at most B times. Each retained pair gives k marks, the first k multiples of d after s. Cauchy gives at least (k|P|)²/|U| ordered pairs of marks with the same value u when U is nonempty.

For a collision with first divisor d and second shift z, record (d,x,w) = (d,u+z,u+2z). Both new points are in U and 2x ≡ w modulo d. Recover u = 2x−w and z = w−x. The first shift index costs at most k choices and the second retained pair at most B. Both mark indices are then forced. For each d the cross count between residues of 2x and w is bounded by the self count for doubled residues by Cauchy, since doubling can only merge residue classes. Thus **shift_energy** gives

    k |P|² ≤ B |U| E.

Select one representative per distinct product for B=1. This removes one use of a worst-case divisor cap. **matching_of_energy** also allows a different selection and B on each potential obstruction.

## Sharp failure of the pointwise shortcut

For M/2 < d ≤ M and 0 < z ≤ kM, a divisor d of z gives a distinct quotient in [ceil(z/M), 2 ceil(z/M)). Thus at most k such divisors occur. Equality holds for every n ≥ k ≥ 1. Take M=(2k)! (2n+2), z=kM, include z/i for k ≤ i < 2k, and fill the band to n elements. The divisors themselves supply an immediate matching at start zero. Yet z and 2z both occur in U and their difference has k divisors from the input. In particular this defeats a uniform subpolynomial pointwise cap even when n=k³. It leaves a bound restricted to deficient sets possible. See **band_cap** and **sharp_band**.

## Sources and checks

The incidence argument adapts [Chen–Korsky v2, Lemma 2.1](https://arxiv.org/abs/2607.26450v2). The distinct-product selection, explicit constants and sharp band examples are the focus of this implementation. No priority claim. The Hall and Cauchy infrastructure comes from [PR 332](https://github.com/Svyable/500/pull/332). Prepared with OpenAI Codex.

Run from the adjacent vertical project under its pinned Lake environment.

    lake exe cache get
    lake --wfail build Solution
    lake env bash -c 'cd ../cube && bash cube-check.sh'

The script checks all five modules with warnings fatal, replays their kernels and audits nine declarations. Closing the lower endpoint of the band must fail at M=6, k=2, z=12. This is a separate research project and does not change the earlier Palomar snapshot.
