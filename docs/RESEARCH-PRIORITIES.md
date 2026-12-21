# Research priorities · 21 December 2026

[All open Svyable PRs](https://github.com/pulls?q=is%3Apr+is%3Aopen+user%3ASvyable+sort%3Aupdated-desc) · [Upstream reviews requested](https://github.com/pulls?q=is%3Apr+is%3Aopen+author%3ASvyable+-user%3ASvyable+review%3Achanges_requested) · [Upstream submissions](https://github.com/pulls?q=is%3Apr+is%3Aopen+author%3ASvyable+-user%3ASvyable)

## Where to spend the next proof session

1. **Erdős 650, open 3N window.** [The exact count](https://github.com/Svyable/erdos-650/pull/163) is proved for finite lists. For A = {x ∈ L | x+d ∈ R}, it gives |E| = |sumKey(E)| + choose(|A|,2) when the occupied differences are injective and every hole lies on difference d. Test profiles for that hypothesis before applying it. A grid with more holes than min(|L|,|R|) fails the test immediately. The [nine-hit budget](https://github.com/Svyable/erdos-650/pull/147) and [long-label exclusion](https://github.com/Svyable/erdos-650/pull/144) are separate parts of the short proof. Keep the [finite-start FC reduction](https://github.com/Svyable/formal-conjectures/pull/48) separate from both.
2. **Erdős 460, anchored greedy scan.** Use [the gap-mass reduction](https://github.com/Svyable/erdos-460/pull/314) as the finish line. The harmonic sum through n−1 minus composite charge must grow at every sufficiently large endpoint. [The joint bound](https://github.com/Svyable/erdos-460/pull/318) caps all above-square charges with p ≥ P ≥ 5 together. Next account for the other charges without using the same reciprocal budget twice. The semiprime classification below the cube needs a wheel. [Simultaneous saturation](https://github.com/Svyable/erdos-460/pull/316) rules out treating each prime as a different endpoint. [Block survival](https://github.com/Svyable/erdos-460/pull/317) still needs an actual block estimate.
3. **Stanley cut twins.** [The release candidate](https://github.com/Svyable/500/pull/309) combines the ordinary graph and determinant proofs with both numerical witnesses. Check publication Comparator and the registry requirements independently. The 511-vertex witness gives an upper bound for Φ(14). Minimality would need a separate lower bound.

## New Lean inputs

| Source | What can be used | What to test before extending |
|---|---|---|
| [650 Lean](https://github.com/Svyable/erdos-650/blob/f7470139c052238c6bb4b0dc753ff9fe910e3f84/research/f3-diagonal/Diagonal.lean) | `swap_iff`, `sidon`, `repeated_iff`, `unique_pair` identify repeated sums with unordered pairs of distinct aligned rows. | Two holes on different diagonals can invalidate the swap argument. `exact_count` uses duplicate-free lists. A Finset adapter would connect the existing profile code. |
| [460 Lean](https://github.com/Svyable/erdos-460/blob/effe56c84c5e2c2208f8737fd32a1888b25bc7c7/research/harmonic-reuse/WheelHits.lean) | `wheel_hit_iff` reads every hit for p ≥ 5 from the offset and residues. `below_square_iff` forces a = 3^j p below p². | `square_boundary` gives a hit at 25 for p = 5 on arbitrarily late wheels. Keep the strict cutoff. This branch depends on #316. |

Both Erdős projects were locally checked with Lean 4.36.0 and the ordinary three-axiom whitelist. The Python controls are finite checks only. Look up CI by head SHA before integrating. No publication or priority claim follows from this table.

## Other decisions

| Project | Next decision | Existing work |
|---|---|---|
| Erdős 517 | Obtain simultaneous variance and concentration control along one cofinal sequence for one fixed Fabry function. The variance-only route has a written obstruction. | [Lean transport](https://github.com/Svyable/erdos-517/pull/137) · [written obstruction](https://github.com/Svyable/erdos-517/pull/146) |
| Erdős 782(i) | Study d > C separately. The C = 2 four-term example defeats the unrestricted greedy shortcut. | [Small gaps](https://github.com/Svyable/erdos-782/pull/3) |
| Erdős 600 | Replace subsequence growth with control at every large n, or find a sparse bad subsequence. | [Cloning](https://github.com/Svyable/500/pull/304) |
| Erdős 278 | Verify positive singleton loss and realizability in the actual overlap problem. | [Order argument](https://github.com/Svyable/500/pull/303) |
| Eccentric Pólya | Connect the trial forms to integration and min–max. Keep the uniform tail beyond 300 explicit. | [Strip certificates](https://github.com/Svyable/unsolved-math-lab/pull/217) |
| Trifference | Compare the alphabet hypotheses before reusing the density bound. A four-color result alone cannot decide T(11). | [Four colors](https://github.com/Svyable/500/pull/293) · [ternary](https://github.com/Svyable/500/pull/295) |
| Tilings | Audit complement and period quantifiers separately before packaging. | [Six points](https://github.com/Svyable/500/pull/294) |
| Sidon | Keep the insertion cost separate from the uniform N^(1/4) defect problem. | [Repair](https://github.com/Svyable/500/pull/299) · [Erdős 30](https://github.com/Svyable/erdos-30) |
| MathEconLib | Check the economic implication at equality in the three-good threshold before stacking another estimate. | [Crossing](https://github.com/Svyable/matheconlib/pull/142) · [threshold](https://github.com/Svyable/matheconlib/pull/143) |
| Formal Conjectures | Check competing upstream PRs and exact statements before moving any fork proof. | [635](https://github.com/Svyable/formal-conjectures/pull/54) · [755](https://github.com/Svyable/formal-conjectures/pull/53) · [1045](https://github.com/Svyable/formal-conjectures/pull/55) |

## Repository directory

The directory links to live queues. It covers the public Erdős repositories returned by the account search and four shared project repositories. Inclusion records discovery only. A closed PR can be unmerged, and a branch may have no PR.

| Repository | Review | Explore | Verify |
|---|---|---|---|
| [500](https://github.com/Svyable/500) | [Open PRs](https://github.com/Svyable/500/pulls) | [Branches](https://github.com/Svyable/500/branches) | [Actions](https://github.com/Svyable/500/actions) |
| [erdos-12](https://github.com/Svyable/erdos-12) | [Open PRs](https://github.com/Svyable/erdos-12/pulls) | [Branches](https://github.com/Svyable/erdos-12/branches) | [Actions](https://github.com/Svyable/erdos-12/actions) |
| [erdos-27](https://github.com/Svyable/erdos-27) | [Open PRs](https://github.com/Svyable/erdos-27/pulls) | [Branches](https://github.com/Svyable/erdos-27/branches) | [Actions](https://github.com/Svyable/erdos-27/actions) |
| [erdos-30](https://github.com/Svyable/erdos-30) | [Open PRs](https://github.com/Svyable/erdos-30/pulls) | [Branches](https://github.com/Svyable/erdos-30/branches) | [Actions](https://github.com/Svyable/erdos-30/actions) |
| [erdos-35](https://github.com/Svyable/erdos-35) | [Open PRs](https://github.com/Svyable/erdos-35/pulls) | [Branches](https://github.com/Svyable/erdos-35/branches) | [Actions](https://github.com/Svyable/erdos-35/actions) |
| [erdos-46](https://github.com/Svyable/erdos-46) | [Open PRs](https://github.com/Svyable/erdos-46/pulls) | [Branches](https://github.com/Svyable/erdos-46/branches) | [Actions](https://github.com/Svyable/erdos-46/actions) |
| [erdos-54](https://github.com/Svyable/erdos-54) | [Open PRs](https://github.com/Svyable/erdos-54/pulls) | [Branches](https://github.com/Svyable/erdos-54/branches) | [Actions](https://github.com/Svyable/erdos-54/actions) |
| [erdos-55](https://github.com/Svyable/erdos-55) | [Open PRs](https://github.com/Svyable/erdos-55/pulls) | [Branches](https://github.com/Svyable/erdos-55/branches) | [Actions](https://github.com/Svyable/erdos-55/actions) |
| [erdos-60](https://github.com/Svyable/erdos-60) | [Open PRs](https://github.com/Svyable/erdos-60/pulls) | [Branches](https://github.com/Svyable/erdos-60/branches) | [Actions](https://github.com/Svyable/erdos-60/actions) |
| [erdos-114](https://github.com/Svyable/erdos-114) | [Open PRs](https://github.com/Svyable/erdos-114/pulls) | [Branches](https://github.com/Svyable/erdos-114/branches) | [Actions](https://github.com/Svyable/erdos-114/actions) |
| [erdos-123](https://github.com/Svyable/erdos-123) | [Open PRs](https://github.com/Svyable/erdos-123/pulls) | [Branches](https://github.com/Svyable/erdos-123/branches) | [Actions](https://github.com/Svyable/erdos-123/actions) |
| [erdos-156](https://github.com/Svyable/erdos-156) | [Open PRs](https://github.com/Svyable/erdos-156/pulls) | [Branches](https://github.com/Svyable/erdos-156/branches) | [Actions](https://github.com/Svyable/erdos-156/actions) |
| [erdos-158](https://github.com/Svyable/erdos-158) | [Open PRs](https://github.com/Svyable/erdos-158/pulls) | [Branches](https://github.com/Svyable/erdos-158/branches) | [Actions](https://github.com/Svyable/erdos-158/actions) |
| [erdos-182](https://github.com/Svyable/erdos-182) | [Open PRs](https://github.com/Svyable/erdos-182/pulls) | [Branches](https://github.com/Svyable/erdos-182/branches) | [Actions](https://github.com/Svyable/erdos-182/actions) |
| [erdos-214](https://github.com/Svyable/erdos-214) | [Open PRs](https://github.com/Svyable/erdos-214/pulls) | [Branches](https://github.com/Svyable/erdos-214/branches) | [Actions](https://github.com/Svyable/erdos-214/actions) |
| [erdos-270](https://github.com/Svyable/erdos-270) | [Open PRs](https://github.com/Svyable/erdos-270/pulls) | [Branches](https://github.com/Svyable/erdos-270/branches) | [Actions](https://github.com/Svyable/erdos-270/actions) |
| [erdos-291](https://github.com/Svyable/erdos-291) | [Open PRs](https://github.com/Svyable/erdos-291/pulls) | [Branches](https://github.com/Svyable/erdos-291/branches) | [Actions](https://github.com/Svyable/erdos-291/actions) |
| [erdos-351](https://github.com/Svyable/erdos-351) | [Open PRs](https://github.com/Svyable/erdos-351/pulls) | [Branches](https://github.com/Svyable/erdos-351/branches) | [Actions](https://github.com/Svyable/erdos-351/actions) |
| [erdos-460](https://github.com/Svyable/erdos-460) | [Open PRs](https://github.com/Svyable/erdos-460/pulls) | [Branches](https://github.com/Svyable/erdos-460/branches) | [Actions](https://github.com/Svyable/erdos-460/actions) |
| [erdos-462](https://github.com/Svyable/erdos-462) | [Open PRs](https://github.com/Svyable/erdos-462/pulls) | [Branches](https://github.com/Svyable/erdos-462/branches) | [Actions](https://github.com/Svyable/erdos-462/actions) |
| [erdos-514](https://github.com/Svyable/erdos-514) | [Open PRs](https://github.com/Svyable/erdos-514/pulls) | [Branches](https://github.com/Svyable/erdos-514/branches) | [Actions](https://github.com/Svyable/erdos-514/actions) |
| [erdos-514-ii-palomar](https://github.com/Svyable/erdos-514-ii-palomar) | [Open PRs](https://github.com/Svyable/erdos-514-ii-palomar/pulls) | [Branches](https://github.com/Svyable/erdos-514-ii-palomar/branches) | [Actions](https://github.com/Svyable/erdos-514-ii-palomar/actions) |
| [erdos-514-palomar](https://github.com/Svyable/erdos-514-palomar) | [Open PRs](https://github.com/Svyable/erdos-514-palomar/pulls) | [Branches](https://github.com/Svyable/erdos-514-palomar/branches) | [Actions](https://github.com/Svyable/erdos-514-palomar/actions) |
| [erdos-517](https://github.com/Svyable/erdos-517) | [Open PRs](https://github.com/Svyable/erdos-517/pulls) | [Branches](https://github.com/Svyable/erdos-517/branches) | [Actions](https://github.com/Svyable/erdos-517/actions) |
| [erdos-607](https://github.com/Svyable/erdos-607) | [Open PRs](https://github.com/Svyable/erdos-607/pulls) | [Branches](https://github.com/Svyable/erdos-607/branches) | [Actions](https://github.com/Svyable/erdos-607/actions) |
| [erdos-628-alpha3-residual](https://github.com/Svyable/erdos-628-alpha3-residual) | [Open PRs](https://github.com/Svyable/erdos-628-alpha3-residual/pulls) | [Branches](https://github.com/Svyable/erdos-628-alpha3-residual/branches) | [Actions](https://github.com/Svyable/erdos-628-alpha3-residual/actions) |
| [erdos-629](https://github.com/Svyable/erdos-629) | [Open PRs](https://github.com/Svyable/erdos-629/pulls) | [Branches](https://github.com/Svyable/erdos-629/branches) | [Actions](https://github.com/Svyable/erdos-629/actions) |
| [erdos-650](https://github.com/Svyable/erdos-650) | [Open PRs](https://github.com/Svyable/erdos-650/pulls) | [Branches](https://github.com/Svyable/erdos-650/branches) | [Actions](https://github.com/Svyable/erdos-650/actions) |
| [erdos-652](https://github.com/Svyable/erdos-652) | [Open PRs](https://github.com/Svyable/erdos-652/pulls) | [Branches](https://github.com/Svyable/erdos-652/branches) | [Actions](https://github.com/Svyable/erdos-652/actions) |
| [erdos-661](https://github.com/Svyable/erdos-661) | [Open PRs](https://github.com/Svyable/erdos-661/pulls) | [Branches](https://github.com/Svyable/erdos-661/branches) | [Actions](https://github.com/Svyable/erdos-661/actions) |
| [erdos-669](https://github.com/Svyable/erdos-669) | [Open PRs](https://github.com/Svyable/erdos-669/pulls) | [Branches](https://github.com/Svyable/erdos-669/branches) | [Actions](https://github.com/Svyable/erdos-669/actions) |
| [erdos-675](https://github.com/Svyable/erdos-675) | [Open PRs](https://github.com/Svyable/erdos-675/pulls) | [Branches](https://github.com/Svyable/erdos-675/branches) | [Actions](https://github.com/Svyable/erdos-675/actions) |
| [erdos-770](https://github.com/Svyable/erdos-770) | [Open PRs](https://github.com/Svyable/erdos-770/pulls) | [Branches](https://github.com/Svyable/erdos-770/branches) | [Actions](https://github.com/Svyable/erdos-770/actions) |
| [erdos-782](https://github.com/Svyable/erdos-782) | [Open PRs](https://github.com/Svyable/erdos-782/pulls) | [Branches](https://github.com/Svyable/erdos-782/branches) | [Actions](https://github.com/Svyable/erdos-782/actions) |
| [erdos-820](https://github.com/Svyable/erdos-820) | [Open PRs](https://github.com/Svyable/erdos-820/pulls) | [Branches](https://github.com/Svyable/erdos-820/branches) | [Actions](https://github.com/Svyable/erdos-820/actions) |
| [erdos-855](https://github.com/Svyable/erdos-855) | [Open PRs](https://github.com/Svyable/erdos-855/pulls) | [Branches](https://github.com/Svyable/erdos-855/branches) | [Actions](https://github.com/Svyable/erdos-855/actions) |
| [erdos-881-k12](https://github.com/Svyable/erdos-881-k12) | [Open PRs](https://github.com/Svyable/erdos-881-k12/pulls) | [Branches](https://github.com/Svyable/erdos-881-k12/branches) | [Actions](https://github.com/Svyable/erdos-881-k12/actions) |
| [erdos-902](https://github.com/Svyable/erdos-902) | [Open PRs](https://github.com/Svyable/erdos-902/pulls) | [Branches](https://github.com/Svyable/erdos-902/branches) | [Actions](https://github.com/Svyable/erdos-902/actions) |
| [erdos-936](https://github.com/Svyable/erdos-936) | [Open PRs](https://github.com/Svyable/erdos-936/pulls) | [Branches](https://github.com/Svyable/erdos-936/branches) | [Actions](https://github.com/Svyable/erdos-936/actions) |
| [erdos-939](https://github.com/Svyable/erdos-939) | [Open PRs](https://github.com/Svyable/erdos-939/pulls) | [Branches](https://github.com/Svyable/erdos-939/branches) | [Actions](https://github.com/Svyable/erdos-939/actions) |
| [erdos-985](https://github.com/Svyable/erdos-985) | [Open PRs](https://github.com/Svyable/erdos-985/pulls) | [Branches](https://github.com/Svyable/erdos-985/branches) | [Actions](https://github.com/Svyable/erdos-985/actions) |
| [erdos-1005](https://github.com/Svyable/erdos-1005) | [Open PRs](https://github.com/Svyable/erdos-1005/pulls) | [Branches](https://github.com/Svyable/erdos-1005/branches) | [Actions](https://github.com/Svyable/erdos-1005/actions) |
| [erdos-1046](https://github.com/Svyable/erdos-1046) | [Open PRs](https://github.com/Svyable/erdos-1046/pulls) | [Branches](https://github.com/Svyable/erdos-1046/branches) | [Actions](https://github.com/Svyable/erdos-1046/actions) |
| [erdos-1047](https://github.com/Svyable/erdos-1047) | [Open PRs](https://github.com/Svyable/erdos-1047/pulls) | [Branches](https://github.com/Svyable/erdos-1047/branches) | [Actions](https://github.com/Svyable/erdos-1047/actions) |
| [erdos-1103](https://github.com/Svyable/erdos-1103) | [Open PRs](https://github.com/Svyable/erdos-1103/pulls) | [Branches](https://github.com/Svyable/erdos-1103/branches) | [Actions](https://github.com/Svyable/erdos-1103/actions) |
| [erdos-1115](https://github.com/Svyable/erdos-1115) | [Open PRs](https://github.com/Svyable/erdos-1115/pulls) | [Branches](https://github.com/Svyable/erdos-1115/branches) | [Actions](https://github.com/Svyable/erdos-1115/actions) |
| [erdos-1148](https://github.com/Svyable/erdos-1148) | [Open PRs](https://github.com/Svyable/erdos-1148/pulls) | [Branches](https://github.com/Svyable/erdos-1148/branches) | [Actions](https://github.com/Svyable/erdos-1148/actions) |
| [erdos-1168](https://github.com/Svyable/erdos-1168) | [Open PRs](https://github.com/Svyable/erdos-1168/pulls) | [Branches](https://github.com/Svyable/erdos-1168/branches) | [Actions](https://github.com/Svyable/erdos-1168/actions) |
| [erdos-1218-gch-palomar](https://github.com/Svyable/erdos-1218-gch-palomar) | [Open PRs](https://github.com/Svyable/erdos-1218-gch-palomar/pulls) | [Branches](https://github.com/Svyable/erdos-1218-gch-palomar/branches) | [Actions](https://github.com/Svyable/erdos-1218-gch-palomar/actions) |
| [erdos-1218-palomar](https://github.com/Svyable/erdos-1218-palomar) | [Open PRs](https://github.com/Svyable/erdos-1218-palomar/pulls) | [Branches](https://github.com/Svyable/erdos-1218-palomar/branches) | [Actions](https://github.com/Svyable/erdos-1218-palomar/actions) |
| [erdos-tier0-abc](https://github.com/Svyable/erdos-tier0-abc) | [Open PRs](https://github.com/Svyable/erdos-tier0-abc/pulls) | [Branches](https://github.com/Svyable/erdos-tier0-abc/branches) | [Actions](https://github.com/Svyable/erdos-tier0-abc/actions) |
| [erdos7](https://github.com/Svyable/erdos7) | [Open PRs](https://github.com/Svyable/erdos7/pulls) | [Branches](https://github.com/Svyable/erdos7/branches) | [Actions](https://github.com/Svyable/erdos7/actions) |
| [erdosproblems](https://github.com/Svyable/erdosproblems) | [Open PRs](https://github.com/Svyable/erdosproblems/pulls) | [Branches](https://github.com/Svyable/erdosproblems/branches) | [Actions](https://github.com/Svyable/erdosproblems/actions) |
| [formal-conjectures](https://github.com/Svyable/formal-conjectures) | [Open PRs](https://github.com/Svyable/formal-conjectures/pulls) | [Branches](https://github.com/Svyable/formal-conjectures/branches) | [Actions](https://github.com/Svyable/formal-conjectures/actions) |
| [matheconlib](https://github.com/Svyable/matheconlib) | [Open PRs](https://github.com/Svyable/matheconlib/pulls) | [Branches](https://github.com/Svyable/matheconlib/branches) | [Actions](https://github.com/Svyable/matheconlib/actions) |
| [unsolved-math-lab](https://github.com/Svyable/unsolved-math-lab) | [Open PRs](https://github.com/Svyable/unsolved-math-lab/pulls) | [Branches](https://github.com/Svyable/unsolved-math-lab/branches) | [Actions](https://github.com/Svyable/unsolved-math-lab/actions) |
