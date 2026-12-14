# Review request for online Rota in dimension p+1

For a prime p > 2 work over a field of characteristic p, with two
distinct marked rows a,b. Put n=p+1. After normalizing the first
basis to the identity, let B be the second basis, Y its inverse,
and S the permutations with nonzero placed score. Each member of S
wins against every continuation by the existing score argument.

Write M=M(a,b,a,b) and W=W(a,b,a,b,b,a) for the existing integer
counts mapped into the field. Set λ=(2M−W)/(4M), defined since M
and 2 are nonzero. For each row or column let t count its entries
where B[x,i]Y[i,x] differs from λ. Then

    4nt ≤ 12|S| + 2t + 3t²
    (n−2)t ≤ 12|S|.

In particular if some line differs in at least half its entries,
any veto set of size strictly less than n(n−2)/24 can be avoided.
The same conclusion follows when no value occurs more than n/2 times
on a particular line. The coefficient need never be evaluated then.
The separate zero_row_veto endpoint works from the input transition alone.
If one row of B has t zeros, the same linear bound holds. For λ nonzero
all zeros are defects. For λ zero, quadratic_scores applies directly.
Thus a triangular transition, for instance, gives t at least n−1.

## Proof to check

Put F[x,i]=4M(B[x,i]Y[i,x]−λ). If neither orientation of two labels
on two slots occurs in S, the two-slot identity gives a zero sum of
the four corresponding F entries. Fix slot i and choose two other
slots. Unless a pair of distinct labels occurs somewhere on these
three slots, adding two rectangle equations and subtracting the third
gives twice the sum of the two entries in column i equal to zero.
Each permutation covers at most six ordered pairs. Inverting all
permutations gives the same argument for rows.

Among n² ordered pairs of entries on this line, discard the (n−t)²
zero pairs and t nonzero diagonal pairs. If the largest nonzero value
class has size q, at most 2q(t−q) further pairs sum to zero. In fact
each of the q entries can pair with at most t−q opposites, and each
other nonzero entry has at most q opposites. Use 4q(t−q) ≤ t² and
then t ≤ n for the two displayed bounds.

## Scope and review questions

* Check the use of both orientations in RawMoment.empty_pair and the
  passage from score support to the online quantifiers in load_veto.
* Can a sequence of invertible transitions have subquadratic score
  support while every line has o(n) defects? The proof forces this
  common value across all lines. It does not force zero defects.
* Even in the entirely flat case with λ=1, a nonsign ratio may have
  a small exceptional class. The existing signed result requires
  every ratio to be a sign. A proof must also cover this case.

Run bash check.sh from this directory. The relevant endpoints are
PrimeRota.Two.load_scores and PrimeRota.Two.load_veto in Load.lean.
This concerns the second online placement. General quadratic vetoes,
historical priority and independent mathematical review remain open.
