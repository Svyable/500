# Seven-spoke C9 local tariff checkpoint

**Status:** written mathematics and independent exact JavaScript checks. This note
is not an end-to-end Lean exclusion. `CycleNineOuterCharge.lean` supplies actual
short-walk slot classification; `CycleNineArcTight.lean` is a candidate Lean
formalization of the two small finite arc lemmas. The actual global transport
and final endpoint still require their separate kernel gates.

## Set-up and parity

Assume an actual cubic 32-vertex, 48-edge graph of girth at least six, no far
edge pair, with a 9-cycle and seven distinct spoke vertices (two double spokes,
five single). Let t be the number of spoke-spoke edges. An outside vertex has
q(z) distinct spoke neighbors, l(z) raw cycle-label count (one or two labels per
spoke), p(z) count of raw labels accessible via a direct-spoke edge, and outer
degree d(z)=3-q(z). The 16 outside vertices span E=18+t edges. Put
M(z)=sum_{w outer neighbor of z} l(w).

Actual short-walk classification charges every cycle-edge demand of an outer
edge uv by direct labels (four slots per label), third neighbors (two), or
spoke-path labels (two). Excluding the edge's opposite endpoint from each
third-neighbor sum gives the exact aggregate vertex-price inequality

    5 <= l(u)+M(u)+p(u)+l(v)+M(v)+p(v).

The numerator was an even integer at least nine, hence at least ten. The
raw label mass R=sum l satisfies R<=14-2t; more generally seven may be replaced
by m and R<=2m-2t. Each remaining direct-spoke edge contributes at most two
to total p (source label multiplicity times target remaining outside degree,
summed both ways), so sum p<=2t. The total charge bounds

    10 E <= 16 R + 8t <= 224-24t,

imply t<=1 (and exclude m<=6 by the corresponding universal identity
390+34t<=62m). For later cuts retain the explicit loss:

    total direct+third = 16 R
      - 8 sum_z (q(z)-1)_+ l(z)
      - 2 sum_{uv outer edge} (q(u)l(v)+q(v)l(u)).

Here l(z)=0 when q(z)=0, so positive part is harmless. This identity is obtained
by expanding the exact third-neighbor sum; it is not an extra graph premise.
The remaining difference between 10E and actual charge is nonnegative local
slack, charged separately from the two displayed losses.

## Case t=1 (all seven-spoke frames)

R<=12, E=19, the available slack is at most ten. A double spoke in the sole
spoke edge reduces R by an additional one, costing sixteen, so the edge joins
two single spokes. Any q>=2 costs at least sixteen in the first loss; hence
all children have q=1. There are 10 labeled outside vertices L and six blanks
Z. Exactly two L have weight two (the double spokes), eight weight one; the
two ordinary children of the directly joined single spokes are the only
vertices with p=1, called special. All L have outer degree two, blanks three.

If e is the number of LL edges, ZZ=e-1 and 1<=e<=2 by the degree sum and LL
loss >=4 per edge. For an L-Z edge the vertex-price inequality is

    w_L + M_Z + s_L + p_L >= 5,

where s_L is the weight of L's other LL neighbor, or zero if that neighbor is
blank. A Z with three weight-one neighbors thus requires three marked singles
(s_L+p_L>=1); a Z with two weight-one neighbors needs both s_L+p_L>=2.
A marked single has at most two Z incidences; ordinary marked means incident
to LL.

* e=1: no ZZ edges. An isolated LL edge of two singles needs a special
  endpoint (otherwise charge eight). Marked incidence capacity <=4; at least
  two of the six blanks have no double neighbors (only four available double
  incidences), requiring six marks. If the LL edge includes a double, there
  are at most three double incidences to Z and at most five marked single
  incidences, while at least three all-single blanks require nine.
* e=2: no double LL endpoint, since loss >=6 on that edge plus >=4 on the
  other exhausts ten, and the double edge itself has charge >=12, extra slack
  at least two. If LL edges disjoint, each needs a special endpoint, leaving
  four marked incidences; at least two blanks lack double neighbors and
  cannot both be the ZZ endpoints (M=2+2<5), demanding >=5.
  If LL is a two-edge path, at most six marked incidences (two path endpoints
  plus both special vertices outside the path). A two-single degree-two
  blank requires both special path endpoints (s+p>=2), exhausting them and
  leaving insufficient marks for another no-double blank. Thus both ZZ
  endpoints have double neighbors. The at least two other all-single blanks
  demand six marks, exhausting capacity, so exactly four double incidences
  reach the other four blanks, one each. ZZ endpoints have M=3, and their
  remaining single edges require further marked incidences, contradiction.

## Case t=0, two q=2 vertices (all seven-spoke frames)

Any q>=3 costs >=48, exceeding slack44. With two q=2 vertices the first loss
is >=32. If either has weight>=3, loss>=40, eLL<=1. If eLL=0, weighted
L-to-Z mass <=23; each of six blanks has three L-neighbors and needs M>=4
(no marked singles), impossible. If eLL=1, LL loss must be exactly four, two
ordinary single endpoints; an isolated such edge has charge eight, impossible.

Hence both q=2 have weight two. There are 10 L, six Z, L and Z degree sums
both18; eLL=eZZ=e<=3. Weighted L incident degree mass is24.

* e=0: each blank has exactly one weight-two and two weight-one neighbors
  (M>=4, total24). Both single edges are tight (charge10). The exact paired
  arc lemma below forces the weight-two label pair to have separation2. But
  the two actual double-spoke children have q=1 and label separation4, so
  they cannot meet any blank, contradiction.
* e=1: the isolated LL edge must include weight two. Thus sum M<=21. Four
  degree-three blanks need M>=4 (three marked single incidences impossible
  from one LL edge), two degree-two blanks need M>=3 (two single neighbors
  would both need a weight-two LL partner, impossible with only one marked
  single endpoint), requiring >=22.
* e=2: disjoint LL edges each include weight two, loss>=12 plus extra local
  slack>=4. In a two-edge LL path, any weight-two endpoint or center gives
  loss>=10 plus local slack>=4 (one edge charge>=14), contradiction. Only a
  weight-one path remains: M_total=20, exactly two marked single incidences.
  A ZZ path would have a blank with only one L neighbor, and its L edge
  violates w+M+s>=5 (w2 has no LL, w1 has s<=1). Thus ZZ disjoint. Two
  degree-three blanks M>=4, four degree-two blanks M>=3, equality total20;
  each degree-two blank has one high and one single neighbor, hence needs
  a marked single, demanding four > two.
* e=3: loss>=12 exhausts slack, every LL endpoint q=1,w=1, each LL edge
  exactly charge10. It has exactly one further LL edge meeting it, so LL
  components are two-edge paths. Three edges cannot be partitioned thus.

## Case t=0, one q=2 vertex: three explicit residual profiles

The separate optimized all-outer tariff enumeration leaves exactly these
three canonical profiles (arrays P are nine-bit cycle-label masks of the
seven distinct spokes; Y lists spoke groups incident to each nonblank outer
vertex; append five empty lists).

1. P=[33,2,132,8,16,64,256],
   Y=[[4,6],[0],[1],[1],[2],[3],[3],[4],[5],[5],[6]]
2. P=[33,2,132,8,16,64,256],
   Y=[[3,6],[0],[1],[1],[2],[3],[4],[4],[5],[5],[6]]
3. P=[33,2,68,8,16,128,256],
   Y=[[3,6],[0],[1],[1],[2],[3],[4],[4],[5],[5],[6]]

For all three the q=2 child has two raw singleton-spoke labels (weight2).
Both double-spoke children also have weight2. All three weight-two label
pairs have cyclic separation4. The weight-one alphabet admits no triple whose three tight partners can
all themselves be weight-one labels. In profiles 1 and 2 there is no equally
spaced triple; profile 3 does contain {1,4,7}, but label 1 would require its
partner to have label 5 or 6, both absent from its weight-one alphabet. These
literal facts are checked in the companion script and are the precise
profile hypotheses used here.

The labeled vertices have sum of outer degrees21, blank vertices count5
and degree sum15. Thus e=#LL=3+#ZZ. Let H count weight-two LL incidences.
The weighted L incident degree mass is26, hence

    sum_Z M_Z = 26 - 2e - H.

For a blank z let h be its ZZ degree. It cannot have h=3: then M=0 and each
blank neighbor has M<=4, contradicting their ZZ edge. Baseline M>=4-h,
except for h=0,M=3 (a blank with three single neighbors), or h=1,M=2 (a
blank with two single neighbors). Call their counts a,b respectively.
If h=2, its sole L neighbor must be weight2 and incident to a further LL
edge, since 2w+s>=5. Thus there is at least one high LL incidence per such
blank, giving h2<=H. Summing baseline yields 26-2e; consequently H<=a+b
(with equality only when all other blanks have exactly their baseline M).

Call a single L to blank edge marked when L has an LL neighbor, strongly
marked when that LL neighbor is weight2. For each low h=0 blank all three
single edges must be marked. If all three other LL neighbors are single,
all three charges are exactly ten, contrary to the exact profile-specific
triple-and-partner exclusion above. Thus at least one
strong mark. Each low h=1 blank needs two strong marks (s>=2 on each).
Distinct strong marked incidences consume distinct high LL incidences;
hence H>=a+2b. Therefore b=0, H=a, all baseline inequalities are equalities.

For each ordinary h=0 blank (M=4), there is one weight-two and two singles.
If both singles unmarked their charges are tight, and the paired arc lemma
forces the high pair separation2, contrary to separation4 in these profiles.
Thus at least one marked single. Call the number of these blanks c.
Each h=1 blank now has M=3 and one high plus one single; its single must
be marked. Each h=2 blank consumes a distinct high LL incidence, so h2<=H=a.
The marked demand is at least 3a+c+h1. One LL edge can pay at most one
marked single: two marked single endpoints would both have LL degree one,
an isolated ordinary edge of charge eight. Thus

    3a+c+h1 <= e = 3+(h1+2h2)/2,
    a+c+h1+h2=5, h2<=a.

Combining gives 5a+c-3h2<=1, hence 2a+c<=1. So a=0, H=h2=0, c<=1.
The ZZ degree sum h1=5-c is even, forcing c=1,h1=4,e=5. Marked demand is
then exactly five, equal to e. Every LL edge has exactly one marked single
endpoint. All LL endpoints weight1 (H=0), hence q=1 and LL degree <=2;
each edge has exactly one endpoint of LL degree one. Consequently LL
components are two-edge paths, impossible for odd e=5. This is the final
written local contradiction for the three r=1 profiles.

## Two exact arc cuts

Define S4(k)={k-2,k-1,k,k+1}, S2(k)={k-1,k}, all modulo9.
T(a,b,c,d) means S4(a) union S2(b) union S2(c) union S2(d) is all nine
cycle-edge indices (total10 slots). Rotation normalizes a=0.

* Triple: if T(a,b,c,x), T(b,a,c,y), T(c,a,b,z) for some partners x,y,z,
  then {a,b,c}={a,a+3,a+6}. Normalized (b,c)=(3,6) or (6,3), and the
  corresponding allowed partners are the two-element sets {4,5},{7,8},
  {1,2} in the first ordering.
* Paired: if T(a,b,d,e) and T(b,a,d,e), then min((d-e) mod9,(e-d) mod9)=2.
  Ordered normalized (b,d,e) are (3,5,7),(3,7,5),(6,2,4),(6,4,2).

These are finite arc statements, not claims of graph automorphisms.

## Independent local CSP

Companion `check_m7_local_profiles.py` is a portable Python mirror of an
independent JavaScript exact neighborhood-CSP check. It uses only reciprocal
adjacency, degree, necessary short-cycle exclusions and actual C9-edge
coverage, not general NoFar checks or the existing outer DFS. JS receipts
(nodes, prunes, maxdepth) are (2959,2270,8), (2893,2221,8),
(6752,5226,7). The Python mirror should be replayed normally and with -O;
its expected counts are explicit exceptions. Root symmetry quotient only
permutes vertices with identical given child labels, fixing the core and
degree; all other domains are enumerated. A compatible assignment is only
a necessary local model, so UNSAT excludes actual graphs. This is independent
written/exact computation, separate from Lean certification.

