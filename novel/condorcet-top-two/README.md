# The top-two information limit for Condorcet triples

Fix a nonempty electorate. A ballot reports two distinct candidates in order. Select one triple before the rankings are completed. Against each outsider c a ballot counts if its first choice is selected or if its second choice is selected and its first choice differs from c. This is the exact guaranteed support. Every uncounted voter can place c as early as possible after the reported prefix. This completion can depend on c and on the chosen triple.

## Lean results

* Bounds.lean and Scaling.lean give the 10/19 ceiling on eight candidates for every electorate size 19n, and an 18-voter obstruction to strict majority on nine candidates. The explicit witnesses use disjoint components.
* Family.lean proves 10/19 for every profile consisting of an arbitrary weighted directed triangle and an equal-weight cyclic tournament on five vertices. It allows all six triangle weights to vary independently. Reordering ballots leaves the score unchanged by counting. The Lean statement uses a canonical list order.
* Transfer.lean proves a weighted identity and a sufficient condition on arbitrary eight-candidate profiles. The condition remains a hypothesis.
* Packed.lean proves carry bounds and a separation lemma. The large certificate has only been replayed independently in C++.

## A direct argument for the family

Write T for triangle mass and g for the weight of each tournament edge. The target is (10T+100g)/19. Three consecutive tournament vertices guarantee 7g, enough when 10T ≤ 33g.

Let p be the outgoing triangle weight at a vertex and d its total incident weight. Excluding that vertex and selecting the other two plus a tournament vertex guarantees min(T−p+4g,T+3g). Selecting the vertex itself with two tournament vertices at cyclic distance two guarantees at least min(p+7g,d+6g). The tournament pair touches seven edges and each outside tournament vertex points to at most one of the pair.

If 9T ≥ 43g and every exclusion fails, all three outgoing weights satisfy 19p > 9T−24g. Summing gives T < 9g. Choose a vertex with 3d ≥ 2T. Both terms of the second guarantee now suffice.

In the remaining range 33g < 10T and 9T < 43g, an outgoing weight with 19p ≥ 10T−14g wins directly. Otherwise choose a vertex of maximum incident weight. Its degree is at least 2T/3 and the two other outgoing weights are each below (10T−14g)/19. Subtraction gives the desired lower bound on p.

At the extremizer each of the three cyclic triangle edges has weight 3g. Picking one or two triangle vertices loses 3g to an outsider on the triangle. Picking all three vertices in a single block touches at most 9g. Taking g positive realizes the exact ceiling.

## Why 4 and 11 appear

Split the candidates into A of size three and B of size five. Weight each mixed triple having one vertex of A by 4 and each having two by 11. The total is 285. Credit a ballot if the first choice is selected, or if the first is in B and the second is selected. The weighted credit per ballot is 150, except that B-to-A ballots contribute 193. A-first ballots count only when the first choice is selected. For B-to-B ballots the weighted count is 4×21 + 11×6 = 150. B-to-A ballots give 4×18 + 11×11 = 193.

Write D for the weighted sum over mixed triples of the positive part of credit minus worst actual guaranteed support. Let R count B-to-A ballots. If D ≤ 43R+14 then a triple guarantees 10/19. Indeed failure on every triple would give 19 times each guaranteed count at most 10N−1, forcing 19(D−43R) ≥ 285. This explains the integer slack of 14.

## Independent computational result

The eight-candidate guarantee of 51/100 is unconditional under the top-two definition. It implies ten votes for 19 voters. For nine candidates the Lean obstruction has worst guaranteed count at most nine out of eighteen. Padding with unused names and replacing dummy committee members by original names extends the obstruction. It does not give a single completed election defeating all triples.

Run bash computation/check.sh. The search orders candidates by nonincreasing first-choice weight p. For each triple S let A(S) be the weight of pairs touching S. If a witness c leaves support below 51/100, then A(S)−p(k) is also below 51/100 for the least outsider k. A branch tries all five witnesses. Each leaf supplies nonnegative integer multipliers on the ordering inequalities, these initial inequalities, and the chosen witness inequalities. The independent checker requires positive total multiplier D on strict inequalities and every combined coefficient at least 51D/100. Total mass one gives the contradiction. Numerical choices can change tree size. Only integer tests accept a tree.

## Scope and prior work

[ProofAtlas](https://www.proofatlas.ai/collaboration/condorcet-winning-sets-equality-overthrow/) lists an eight-candidate top-two task and the proposed 10/19 lemma. Credit for the target and the prior distribution belongs to that research record. We reconstructed the score from the public description. The [eleven-candidate paper](https://hexagonmath.org/2611.01002v1) uses full rankings. [Is Four Enough?](https://arxiv.org/abs/2604.19851) develops computational and dual methods for Condorcet dimension. A targeted search found no matching proof of this family and weighted identity. Priority is unconfirmed.

The unrestricted 10/19 lower bound and the general full-ranking question remain open here. No registry acceptance is claimed. The isolated Comparator project is generated by running python3 package.py OUTPUT_DIRECTORY. Its Challenge contains statement placeholders as required for independent comparison. The Solution contains the proofs.

