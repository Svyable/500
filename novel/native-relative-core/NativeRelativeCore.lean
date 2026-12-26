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
  have hPQ := (hT.subsingleton_path u v).elim P Q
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
        exact hEq (Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) hC)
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

namespace NativeRelativeCore

/-- Deleting one edge of a supplied directed-cycle core still connects
all of its native original vertices. The only possible transition between
components would be at the pivot; following successors back to the pivot
rules that transition out. -/
theorem cycle_minus_pivot_connected (C : Finset Edge) {σ : Edge→Bool}
    (ho : ordered C) (hc : CycleCore C σ) {pivot : Edge} (hp : pivot∈C) :
    ∀ u∈vertices C,∀ v∈vertices C,(supportGraph (C.erase pivot)).Reachable u v := by
  classical
  let P := supportGraph (C.erase pivot)
  let mark (e : Edge) := P.connectedComponentMk (tail σ e)
  have hadj (e : Edge) (he : e∈C) (hne : e≠pivot) :
      P.Adj (tail σ e) (tip σ e) := by
    have he' : e∈C.erase pivot := mem_erase.mpr ⟨hne,he⟩
    have hlt := ho e he
    cases h : σ e
    · exact (adj_iff _ _ _).mpr (by simpa [tail,tip,signedEdge,h] using
        (show e.2≠e.1∧((e.2,e.1)∈C.erase pivot∨(e.1,e.2)∈C.erase pivot) from
          ⟨hlt.ne',Or.inr (by simpa using he')⟩))
    · exact (adj_iff _ _ _).mpr (by simpa [tail,tip,signedEdge,h] using
        (show e.1≠e.2∧((e.1,e.2)∈C.erase pivot∨(e.2,e.1)∈C.erase pivot) from
          ⟨hlt.ne,Or.inl (by simpa using he')⟩))
  have hstep {e f : Edge} (h : follows C σ e f) (hne : e≠pivot) : mark e=mark f := by
    change P.connectedComponentMk (tail σ e)=P.connectedComponentMk (tail σ f)
    rw [← h.2.2]
    exact SimpleGraph.ConnectedComponent.sound (hadj e h.1 hne).reachable
  have hpivot : P.connectedComponentMk (tip σ pivot)=mark pivot := by
    by_contra hne
    obtain ⟨a,ha,f,hf,heq,hfq,huA,huF⟩ :=
      hc.local_pair (tip σ pivot) ⟨pivot,hp,Or.inr rfl⟩
    have hstart : mark f≠mark pivot := by
      change P.connectedComponentMk (tail σ f)≠mark pivot
      rwa [hfq]
    have hwalk (g : Edge) (p : Relation.ReflTransGen (follows C σ) f g) :
        mark g≠mark pivot := by
      induction p with
      | refl => exact hstart
      | @tail a b p hab ih =>
        have han : a≠pivot := fun h=>ih (congrArg mark h)
        rw [← hstep hab han]
        exact ih
    exact (hwalk pivot (hc.connected f hf pivot hp)) rfl
  have hstep' {e f : Edge} (h : follows C σ e f) : mark e=mark f := by
    by_cases hne : e=pivot
    · subst e
      change mark pivot=P.connectedComponentMk (tail σ f)
      rw [← h.2.2]
      exact hpivot.symm
    · exact hstep h hne
  have hmarks (e : Edge) (he : e∈C) : mark e=mark pivot := by
    have hwalk (g : Edge) (p : Relation.ReflTransGen (follows C σ) pivot g) :
        mark g=mark pivot := by
      induction p with
      | refl => rfl
      | @tail a b p hab ih => exact (hstep' hab).symm.trans ih
    exact hwalk e (hc.connected pivot hp e he)
  have htips (e : Edge) (he : e∈C) : P.connectedComponentMk (tip σ e)=mark pivot := by
    by_cases hne : e=pivot
    · simpa [hne] using hpivot
    · have h := SimpleGraph.ConnectedComponent.sound (hadj e he hne).reachable
      exact h.symm.trans (hmarks e he)
  have hvert (v : ℤ) (hv : v∈vertices C) : P.connectedComponentMk v=mark pivot := by
    rcases mem_union.mp hv with hv|hv
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hv
      cases h : σ e
      · simpa [tip,signedEdge,h] using htips e he
      · simpa [mark,tail,signedEdge,h] using hmarks e he
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hv
      cases h : σ e
      · simpa [mark,tail,signedEdge,h] using hmarks e he
      · simpa [tip,signedEdge,h] using htips e he
  intro u hu v hv
  exact SimpleGraph.ConnectedComponent.eq.mp ((hvert u hu).trans (hvert v hv).symm)

/-- A supplied actual directed cycle and native acyclic pivot deletion now
suffice: no caller path-connectivity or leaf-peeling hypothesis. -/
theorem native_cycle_decomposition (S C : Finset Edge) {σ : Edge→Bool}
    (ho : ordered S) (hC : C⊆S) {pivot : Edge} (hp : pivot∈C)
    (hT : (supportGraph (S.erase pivot)).IsAcyclic) (hc : CycleCore C σ) :
    PeelsTo C S :=
  native_peels_to_core S C ho hC hp hT
    (cycle_minus_pivot_connected C (fun e he=>ho e (hC he)) hc hp)

theorem native_cycle_actual_iff (S C : Finset Edge) {σ : Edge→Bool}
    (ho : ordered S) (hC : C⊆S) {pivot : Edge} (hp : pivot∈C)
    (hT : (supportGraph (S.erase pivot)).IsAcyclic)
    (hc : CycleCore C σ) (r s : ℤ→ℕ) (x : Edge→ℚ) (hb : bounded S x)
    (hd : ∀ v,outInc S x v=r v∧inInc S x v=s v) (hg : PairLaw S x)
    (hfrac : ∃ e∈S,¬(x e=0∨x e=1)) :
    Actual S r s ↔ ¬SameGap C σ :=
  unicyclic_feasible_iff (native_cycle_decomposition S C ho hC hp hT hc)
    hc ho r s x hb hd hg hfrac

#print axioms cycle_minus_pivot_connected
#print axioms native_cycle_decomposition
#print axioms native_cycle_actual_iff
end NativeRelativeCore

namespace NativeRelativeCore

/-- The attached example's pivot-deleted support is a path: swap integer
labels 3 and 5 and map to native acyclic unit edges. This is a true native
acyclicity proof, not the previously supplied PeelsTo certificate. -/
theorem attached_pivot_acyclic :
    (supportGraph (attachedTriangle.erase (0,2))).IsAcyclic := by
  let U : Finset Edge := {(0,1),(1,2),(2,3)}
  have hU : (supportGraph U).IsAcyclic := by
    apply unit_support_acyclic
    intro e he
    simp [U] at he
    rcases he with rfl|rfl|rfl <;> decide
  let f : ℤ≃ℤ := Equiv.swap 3 5
  have hmap (e : Edge) (he : e∈attachedTriangle.erase (0,2)) : (f e.1,f e.2)∈U := by
    have he1 := (mem_erase.mp he).1
    have he2 := (mem_erase.mp he).2
    simp [attachedTriangle,triangle] at he2
    rcases he2 with rfl|rfl|rfl|rfl <;> first | exact (he1 rfl).elim | decide
  let F : supportGraph (attachedTriangle.erase (0,2))→g supportGraph U :=
    ⟨f,fun h=>by
      rw [adj_iff] at h ⊢
      exact ⟨fun he=>h.1 (f.injective he),h.2.imp (fun h'=>hmap _ h') (fun h'=>hmap _ h')⟩⟩
  exact hU.comap F f.injective

theorem triangle_path_reachable :
    ∀ u∈vertices triangle,∀ v∈vertices triangle,
      (supportGraph (triangle.erase (0,2))).Reachable u v :=
  cycle_minus_pivot_connected triangle triangle_ordered triangle_core
    (pivot:=(0,2)) (by decide)

theorem attached_native_peel : PeelsTo triangle attachedTriangle :=
  native_cycle_decomposition attachedTriangle triangle attached_ordered
    (fun _ h=>mem_insert_of_mem h) (pivot:=(0,2)) (by decide)
    attached_pivot_acyclic triangle_core

/-- The leaf-attached parity obstruction now follows through the native
pivot-deletion graph hypothesis and no provided leaf-removal certificate. -/
theorem attached_native_no_integer : ¬Actual attachedTriangle attachedOut attachedIn := by
  intro h
  obtain ⟨hb,hd,hg⟩ := attached_half_feasible
  have hfrac : ∃ e∈attachedTriangle,¬(attachedX e=0∨attachedX e=1) :=
    ⟨(0,1),by decide,by norm_num [attachedX]⟩
  exact ((native_cycle_actual_iff attachedTriangle triangle attached_ordered
    (fun _ h=>mem_insert_of_mem h) (pivot:=(0,2)) (by decide)
    attached_pivot_acyclic triangle_core
    attachedOut attachedIn attachedX hb hd hg hfrac).mp h) triangle_same_gap

#print axioms attached_pivot_acyclic
#print axioms triangle_path_reachable
#print axioms attached_native_peel
#print axioms attached_native_no_integer
end NativeRelativeCore
