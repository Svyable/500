# Atlas #399 — mixed singleton/double support parity obstruction

**Scope:** unconditional binary-incidence theorems, with an application conditional on the inherited size-40 heavy moments. No cyclic symmetry or light-label complementarity is assumed. The unrestricted T(10) problem remains open.

## Results

- `Atlas399.SingletonParity.p2_min`: a nonempty, distinct binary row family with even cardinality, coordinate counts, and coordinate-pair counts has at least eight rows.
- `p2_not_ten`: such a family cannot have ten rows. A four-point first-moment slice is a parallelogram; a binary projection identifies two pairs, leaving at most six rows. Their degree-two parity forces even multiplicities, which makes the two pivot slices equally large, contradicting their even cardinalities at total size ten.
- `cancel_doubles`: doubled rows cancel in all three degrees of parity.
- `forty_actual_moments`: if the forty heavy-support rows can be permuted into distinct singleton rows S and two copies of D, with column count 14 and distinct-column pair count 4, then |D| <= 14, |D| = 16, or |D| = 20 with S empty. In an actual trifferent code no support occurs three times: such a triple would have no singleton-heavy coordinate. The endpoint takes the split and the moments explicitly; it does not reprove the external small-code classification.

Thus 15, 17, 18, and 19 doubled groups are excluded, regardless of cyclicity. Other multiplicities are not asserted feasible.

The parity minimum and weight-ten gap are classical binary Reed–Muller facts (minimum and second minimum weights of RM(m-3,m) are 8 and 12 where applicable; see Kasami–Tokura and later work on the Reed–Muller weight spectrum). Here they are proved from first principles for arbitrary coordinate types, and applied to the mixed heavy-support problem. No claim of priority for that application.

## Falsifier of the support-only route

`SupportWitness.lean` certifies a 40-row binary multiset with eight distinct singles and sixteen distinct doubled supports, disjoint from the singles. There are twenty rows of weight three and twenty of weight four, every column has count 14, every distinct pair has count 4, and all 9,880 triples of distinct row positions have a singleton-heavy coordinate.

This is **not** a ternary code: the two light symbols still need to be assigned so all triples have a rainbow. It demonstrates that these moment and binary singleton conditions alone cannot eliminate the 16-double profile. The next flip is the simultaneous ternary-lift problem, incorporating the affine constraints of PR #91.

## Verification

Core Lean 4.36.0. Both source files locally compiled with warnings fatal, exit 0, and only standard axioms in the 15 printed endpoint reports. Source Git blobs:
- SingletonParity.lean: d60693ccbb0f70d30f85c0c6c1cb412c71f0a896
- SupportWitness.lean: 0a85df61dbc91d655fafd77412c0a294f6fee81a

The committed GitHub blobs match the locally tested files. Run `bash novel/399-mixed-support/check.sh` to reproduce. The dedicated exact-head workflow independently checks the two files; CI status must be read before claiming CI success. No merge or registry action.
