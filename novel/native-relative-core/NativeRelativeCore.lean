import NativeForestOrientation

/-! Native relative-core pruning for canonical integer edge supports.
A pivot in the supplied core is removed to leave a native acyclic graph;
the remaining core is connected on all its original core vertices.
Native unique paths and two-leaf theorem force every nonempty off-core
remainder to contain an actual leaf outside the core.
No general cycle extraction or arbitrary-rank assertion. -/

open Finset MarginalShadow PairedGapOrientation CycleRankOrientation NativeForestOrientation
namespace NativeRelativeCore

def LeafAt {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∃ w,G.Adj v w ∧ ∀ z,G.Adj v z→z=w

/-- Both leaves lie in the same nontrivial component of a native forest. -/
theorem finite_two_leaves {V : Type*} [Finite V] (G : SimpleGraph V)
    (hA : G.IsAcyclic) (hE : ∃ u v,G.Adj u v) :
    ∃ a b,a≠b ∧ G.Reachable a b ∧ LeafAt G a ∧ LeafAt G b := by
  classical
  obtain ⟨u,v,huv⟩ := hE
  let c := G.connectedComponentMk u
  have hu : u∈c.supp := rfl
  have hv : v∈c.supp := (c.mem_supp_congr_adj huv).mp hu
  let u' : c := ⟨u,hu⟩
  let v' : c := ⟨v,hv⟩
  have : Nontrivial c := ⟨⟨u',v',fun he=>huv.ne (congrArg Subtype.val he)⟩⟩
  let : Fintype c := Fintype.ofFinite c
  let : DecidableRel c.toSimpleGraph.Adj := Classical.decRel _
  obtain ⟨a,b,hab,ha,hb⟩ := (hA.isTree_connectedComponent c).exists_ne_and_degree_eq_one
  have hreach : G.Reachable (a:V) (b:V) :=
    SimpleGraph.ConnectedComponent.eq.mp (((c.mem_supp_iff _).mp a.property).trans ((c.mem_supp_iff _).mp b.property).symm)
  have hleaf (v : c) (hv : c.toSimpleGraph.degree v=1) : LeafAt G (v:V) := by
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj] at hv
    obtain ⟨w,hw,huniq⟩ := hv
    refine ⟨w,hw,?_⟩
    intro z hz
    have hz' : z∈c.supp := (c.mem_supp_congr_adj hz).mp v.property
    have he : c.toSimpleGraph.Adj v ⟨z,hz'⟩ := hz
    exact congrArg Subtype.val (huniq ⟨z,hz'⟩ he)
  exact ⟨a,b,fun h=>hab (Subtype.ext h),hreach,hleaf a ha,hleaf b hb⟩

/-- Lift those two leaves and their connecting walk from the finite endpoint
subtype to the actual integer support graph. -/
theorem support_two_leaves (S : Finset Edge) (ho : ordered S)
    (hA : (supportGraph S).IsAcyclic) (hS : S.Nonempty) :
    ∃ a b : ℤ,a≠b ∧ (supportGraph S).Reachable a b ∧
      LeafAt (supportGraph S) a ∧ LeafAt (supportGraph S) b := by
  classical
  obtain ⟨e,he⟩ := hS
  let V := {v : ℤ // v∈vertices S}
  let J : SimpleGraph V := (supportGraph S).induce (vertices S:Set ℤ)
  let u : V := ⟨e.1,mem_union_left _ (mem_image_of_mem Prod.fst he)⟩
  let w : V := ⟨e.2,mem_union_right _ (mem_image_of_mem Prod.snd he)⟩
  have hE : J.Adj u w := (adj_iff S e.1 e.2).mpr ⟨(ho e he).ne,Or.inl he⟩
  obtain ⟨a,b,hab,hr,ha,hb⟩ := finite_two_leaves J (hA.induce _) ⟨u,w,hE⟩
  let ι : J→g supportGraph S := ⟨Subtype.val,fun h=>h⟩
  have liftLeaf (v : V) (hv : LeafAt J v) : LeafAt (supportGraph S) (v:ℤ) := by
    obtain ⟨z,hvz,huniq⟩ := hv
    refine ⟨z,hvz,?_⟩
    intro q hq
    let q' : V := ⟨q,(adj_vertices hq).2⟩
    have hq' : J.Adj v q' := hq
    exact congrArg Subtype.val (huniq q' hq')
  exact ⟨a,b,fun h=>hab (Subtype.ext h),hr.map ι,liftLeaf a ha,liftLeaf b hb⟩

/-- Canonical ordered disjoint supports have disjoint native unordered
edge sets. The strict orientation premise excludes reversed duplicates. -/
theorem native_edges_disjoint (A B : Finset Edge) (hoA : ordered A) (hoB : ordered B)
    (h : Disjoint A B) : Disjoint (supportGraph A).edgeSet (supportGraph B).edgeSet := by
  rw [Set.disjoint_left]
  intro e
  refine e.ind ?_
  intro u v ha hb
  rw [SimpleGraph.mem_edgeSet] at ha hb
  rcases ((adj_iff A u v).mp ha).2 with ha|ha <;>
    rcases ((adj_iff B u v).mp hb).2 with hb|hb
  · exact Finset.disjoint_left.mp h ha hb
  · have h1 := hoA _ ha
    have h2 := hoB _ hb
    omega
  · have h1 := hoA _ ha
    have h2 := hoB _ hb
    omega
  · exact Finset.disjoint_left.mp h ha hb

/-- In an acyclic native graph, edge-disjoint subgraphs cannot both
connect the same two distinct vertices. Native path uniqueness is the
load-bearing lemma; this does not assume special cycle geometry. -/
theorem disjoint_paths_impossible (A B T : Finset Edge) (hoA : ordered A) (hoB : ordered B)
    (hA : A⊆T) (hB : B⊆T) (hD : Disjoint A B)
    (hT : (supportGraph T).IsAcyclic) {u v : ℤ} (hne : u≠v)
    (ha : (supportGraph A).Reachable u v) (hb : (supportGraph B).Reachable u v) :
    False := by
  classical
  obtain ⟨p,hp⟩ := ha.exists_isPath
  obtain ⟨q,hq⟩ := hb.exists_isPath
  let P : (supportGraph T).Path u v := ⟨p.mapLe (supportGraph_mono hA),hp.mapLe _⟩
  let Q : (supportGraph T).Path u v := ⟨q.mapLe (supportGraph_mono hB),hq.mapLe _⟩
  have hPQ := hT.path_unique P Q
  have heq : p.edges=q.edges := by
    have hh := congrArg (fun w : (supportGraph T).Path u v => w.val.edges) hPQ
    simpa only [P,Q,SimpleGraph.Walk.edges_mapLe_eq_edges] using hh
  have hpne : p.edges≠[] := fun h=>hne (hp.nil_iff_eq.mp (SimpleGraph.Walk.edges_eq_nil.mp h))
  obtain ⟨e,he⟩ := p.edges.exists_mem_of_ne_nil hpne
  have heA := p.edges_subset_edgeSet he
  have heB := q.edges_subset_edgeSet (heq ▸ he)
  exact Set.disjoint_left.mp (native_edges_disjoint A B hoA hoB hD) heA heB

/-- A vertex outside the core has the same neighbors in the full support
as in the residual support, because no core edge touches that vertex. -/
theorem outside_adj_iff (S C : Finset Edge) {v w : ℤ}
    (hv : v∉vertices C) :
    (supportGraph S).Adj v w ↔ (supportGraph (S\C)).Adj v w := by
  rw [adj_iff,adj_iff]
  constructor
  · rintro ⟨hne,h|h⟩
    · exact ⟨hne,Or.inl (mem_sdiff.mpr ⟨h,fun hc=>hv
        (mem_union_left _ (mem_image_of_mem Prod.fst hc))⟩)⟩
    · exact ⟨hne,Or.inr (mem_sdiff.mpr ⟨h,fun hc=>hv
        (mem_union_right _ (mem_image_of_mem Prod.snd hc))⟩)⟩
  · rintro ⟨hne,h|h⟩
    · exact ⟨hne,Or.inl (mem_sdiff.mp h).1⟩
    · exact ⟨hne,Or.inr (mem_sdiff.mp h).1⟩

/-- Convert a native leaf at a specified vertex to its actual canonical
integer edge. Unlike choosing an arbitrary leaf, this preserves the
outside-core vertex required in the relative peeling proof. -/
theorem leaf_at_edge (S : Finset Edge) (ho : ordered S) {v : ℤ}
    (h : LeafAt (supportGraph S) v) :
    ∃ e∈S,(e.1=v∨e.2=v)∧∀ d∈S,d≠e→d.1≠v∧d.2≠v := by
  obtain ⟨z,hvz,huniq⟩ := h
  rcases ((adj_iff S v z).mp hvz).2 with hj|hj
  · refine ⟨(v,z),hj,Or.inl rfl,?_⟩
    intro d hd hn
    have hdo := ho d hd
    constructor
    · intro h
      have hq := (adj_iff S v d.2).mpr ⟨by omega,
        Or.inl (by rw [show (v,d.2)=d from Prod.ext h.symm rfl]; exact hd)⟩
      exact hn (Prod.ext h (huniq _ hq))
    · intro h
      have hq := (adj_iff S v d.1).mpr ⟨by omega,
        Or.inr (by rw [show (d.1,v)=d from Prod.ext rfl h.symm]; exact hd)⟩
      have heq := huniq _ hq
      have hjo := ho _ hj
      omega
  · refine ⟨(z,v),hj,Or.inr rfl,?_⟩
    intro d hd hn
    have hdo := ho d hd
    constructor
    · intro h
      have hq := (adj_iff S v d.2).mpr ⟨by omega,
        Or.inl (by rw [show (v,d.2)=d from Prod.ext h.symm rfl]; exact hd)⟩
      have heq := huniq _ hq
      have hjo := ho _ hj
      omega
    · intro h
      have hq := (adj_iff S v d.1).mpr ⟨by omega,
        Or.inr (by rw [show (d.1,v)=d from Prod.ext rfl h.symm]; exact hd)⟩
      exact hn (Prod.ext (huniq _ hq) h)

#print axioms finite_two_leaves
#print axioms support_two_leaves
#print axioms native_edges_disjoint
#print axioms disjoint_paths_impossible
#print axioms outside_adj_iff
#print axioms leaf_at_edge
end NativeRelativeCore

namespace NativeRelativeCore

/-- Relative leaf: if deleting the pivot leaves a native forest, and the
core minus pivot still connects every core vertex, every nonempty off-core
remainder contains an actual leaf outside the core. -/
theorem relative_leaf (S C : Finset Edge) (ho : ordered S) (hC : C⊆S)
    {pivot : Edge} (hp : pivot∈C)
    (hT : (supportGraph (S.erase pivot)).IsAcyclic)
    (hP : ∀ u∈vertices C,∀ v∈vertices C,(supportGraph (C.erase pivot)).Reachable u v)
    (hn : (S\C).Nonempty) :
    ∃ e∈S\C,∃ v : ℤ,(e.1=v∨e.2=v) ∧ v∉vertices C ∧
      ∀ d∈S,d≠e→d.1≠v∧d.2≠v := by
  classical
  let F := S\C
  let P := C.erase pivot
  let T := S.erase pivot
  have hFsub : F⊆T := by
    intro e he
    have he' := mem_sdiff.mp he
    exact mem_erase.mpr ⟨fun h=>he'.2 (h.symm ▸ hp),he'.1⟩
  have hPsub : P⊆T := by
    intro e he
    exact mem_erase.mpr ⟨(mem_erase.mp he).1,hC (mem_erase.mp he).2⟩
  have hoF : ordered F := fun e he=>ho e (mem_sdiff.mp he).1
  have hoP : ordered P := fun e he=>ho e (hC (mem_erase.mp he).2)
  have hD : Disjoint F P := Finset.disjoint_left.mpr (fun e he hP=>
    (mem_sdiff.mp he).2 (mem_erase.mp hP).2)
  have hAcyc : (supportGraph F).IsAcyclic := hT.anti (supportGraph_mono hFsub)
  obtain ⟨a,b,hab,hreach,ha,hb⟩ := support_two_leaves F hoF hAcyc hn
  have hOutside : ∃ v : ℤ,v∉vertices C∧LeafAt (supportGraph F) v := by
    by_cases haa : a∈vertices C
    · by_cases hbb : b∈vertices C
      · exact (disjoint_paths_impossible F P T hoF hoP hFsub hPsub hD hT
          hab hreach (hP a haa b hbb)).elim
      · exact ⟨b,hbb,hb⟩
    · exact ⟨a,haa,ha⟩
  obtain ⟨v,hv,hleaf⟩ := hOutside
  have hleaf' : LeafAt (supportGraph S) v := by
    obtain ⟨w,hw,huniq⟩ := hleaf
    refine ⟨w,(outside_adj_iff S C hv).mpr hw,?_⟩
    intro z hz
    exact huniq z ((outside_adj_iff S C hv).mp hz)
  obtain ⟨e,he,hinc,hu⟩ := leaf_at_edge S ho hleaf'
  have heC : e∉C := by
    intro he'
    rcases hinc with h|h
    · exact hv (h ▸ mem_union_left _ (mem_image_of_mem Prod.fst he'))
    · exact hv (h ▸ mem_union_right _ (mem_image_of_mem Prod.snd he'))
  exact ⟨e,mem_sdiff.mpr ⟨he,heC⟩,v,hinc,hv,hu⟩

/-- The actual native one-cycle relative-core decomposition. Its core and
pivot are explicit inputs; there is no hidden combinatorial-rank axiom. -/
theorem native_peels_to_core (S C : Finset Edge) (ho : ordered S) (hC : C⊆S)
    {pivot : Edge} (hp : pivot∈C)
    (hT : (supportGraph (S.erase pivot)).IsAcyclic)
    (hP : ∀ u∈vertices C,∀ v∈vertices C,(supportGraph (C.erase pivot)).Reachable u v) :
    PeelsTo C S := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hEq : S=C
    · subst S
      exact PeelsTo.base
    · have hn : (S\C).Nonempty := by
        by_contra! h
        have he : S\C=∅ := Finset.not_nonempty_iff_eq_empty.mp h
        exact hEq (Subset.antisymm (sdiff_eq_empty_iff_subset.mp he) hC)
      obtain ⟨e,he,v,hv,_,hi⟩ := relative_leaf S C ho hC hp hT hP hn
      have heS := (mem_sdiff.mp he).1
      have heC := (mem_sdiff.mp he).2
      have hsub : S.erase e⊆S := erase_subset _ _
      have hC' : C⊆S.erase e := fun d hd=>mem_erase.mpr ⟨fun h=>heC (h ▸ hd),hC hd⟩
      have hsub' : (S.erase e).erase pivot⊆S.erase pivot := by
        intro d hd
        exact mem_erase.mpr ⟨(mem_erase.mp hd).1,hsub (mem_erase.mp hd).2⟩
      have hT' := hT.anti (supportGraph_mono hsub')
      have ho' : ordered (S.erase e) := fun d hd=>ho d (hsub hd)
      have hPeel := ih (S.erase e) (erase_ssubset heS) ho' hC' hT'
      have hLeaf (d : Edge) (hd : d∈S.erase e) : d.1≠v∧d.2≠v :=
        hi d (mem_erase.mp hd).2 (mem_erase.mp hd).1
      have hh := PeelsTo.attach hPeel e v (by simp) hv hLeaf
      rwa [insert_erase heS] at hh

/-- Actual graph criterion with the native relative-core hypotheses, using
#561 without requiring the caller to construct a leaf-removal certificate. -/
theorem native_one_cycle_iff (S C : Finset Edge) {σ : Edge→Bool}
    (ho : ordered S) (hC : C⊆S) {pivot : Edge} (hp : pivot∈C)
    (hT : (supportGraph (S.erase pivot)).IsAcyclic)
    (hP : ∀ u∈vertices C,∀ v∈vertices C,(supportGraph (C.erase pivot)).Reachable u v)
    (hc : CycleCore C σ) (r s : ℤ→ℕ) (x : Edge→ℚ) (hb : bounded S x)
    (hd : ∀ v,outInc S x v=r v∧inInc S x v=s v) (hg : PairLaw S x)
    (hfrac : ∃ e∈S,¬(x e=0∨x e=1)) :
    Actual S r s ↔ ¬SameGap C σ :=
  unicyclic_feasible_iff (native_peels_to_core S C ho hC hp hT hP) hc ho r s x hb hd hg hfrac

#print axioms relative_leaf
#print axioms native_peels_to_core
#print axioms native_one_cycle_iff
end NativeRelativeCore
