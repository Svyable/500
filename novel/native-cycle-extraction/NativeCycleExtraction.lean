import NativeRelativeCore

/-! Extract the directed core from a native simple cycle obtained by restoring
one deleted canonical edge. The finite cyclic index is only an enumeration;
the core and all orientation equations remain on the actual integer edges. -/

open scoped Sym2
open Finset MarginalShadow PairedGapOrientation CycleRankOrientation NativeForestOrientation NativeRelativeCore
namespace NativeCycleExtraction

def next {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val+1<n then i.val+1 else 0, by split <;> omega⟩

theorem next_inj {n : ℕ} : Function.Injective (@next n) := by
  intro i j h
  have h' := congrArg Fin.val h
  simp only [next] at h'
  split at h' <;> split at h' <;> apply Fin.ext <;> omega

theorem next_surj {n : ℕ} : Function.Surjective (@next n) := by
  intro i
  by_cases h : i.val=0
  · refine ⟨⟨n-1,by omega⟩,?_⟩
    apply Fin.ext
    simp only [next]
    split <;> omega
  · refine ⟨⟨i.val-1,by omega⟩,?_⟩
    apply Fin.ext
    simp only [next]
    split <;> omega

theorem next_no_short {n : ℕ} (hn : 3≤n) (i : Fin n) :
    next i≠i ∧ next (next i)≠i := by
  constructor
  · intro h
    have h' := congrArg Fin.val h
    simp only [next] at h'
    split at h' <;> omega
  · intro h
    have h' := congrArg Fin.val h
    simp only [next] at h'
    split at h' <;> split at h' <;> omega

theorem cyclic_forward {n : ℕ} {R : Fin n→Fin n→Prop}
    (h : ∀ i,R i (next i)) (i j : Fin n) :
    Relation.ReflTransGen R i j := by
  have increasing (a b : Fin n) (hab : a.val≤b.val) :
      Relation.ReflTransGen R a b := by
    have aux (k : ℕ) (c : Fin n) (hc : c.val=a.val+k) :
        Relation.ReflTransGen R a c := by
      induction k generalizing c with
      | zero =>
        have he : c=a := Fin.ext (by omega)
        subst c
        exact Relation.ReflTransGen.refl
      | succ k ih =>
        let d : Fin n := ⟨a.val+k,by omega⟩
        have hd : next d=c := by
          apply Fin.ext
          simp only [next,d]
          split <;> omega
        exact (ih d rfl).tail (hd ▸ h d)
    exact aux (b.val-a.val) b (by omega)
  by_cases hij : i.val≤j.val
  · exact increasing i j hij
  · let last : Fin n := ⟨n-1,by omega⟩
    let zero : Fin n := ⟨0,by omega⟩
    have hz : next last=zero := by
      apply Fin.ext
      simp only [next,last,zero]
      split <;> omega
    exact ((increasing i last (by dsimp [last]; omega)).tail (hz ▸ h last)).trans
      (increasing zero j (by simp [zero]))

/-- A cyclic enumeration by distinct native vertices yields the exact
canonical support and a coherent actual directed-cycle certificate. -/
theorem indexed_core (S : Finset Edge) (ho : ordered S) {n : ℕ}
    (hn : 3≤n) (v : Fin n→ℤ) (hv : Function.Injective v)
    (ha : ∀ i,(supportGraph S).Adj (v i) (v (next i))) :
    ∃ C⊆S,∃ σ : Edge→Bool,CycleCore C σ ∧
      ∀ i,canonical (v i,v (next i))∈C := by
  classical
  let e (i : Fin n) := canonical (v i,v (next i))
  let C := univ.image e
  have he (i : Fin n) : e i∈S := by
    obtain ⟨hne,h|h⟩ := (adj_iff S _ _).mp (ha i)
    · have hlt := ho _ h
      simpa [e,canonical,hlt.le] using h
    · have hlt := ho _ h
      simpa [e,canonical,not_le.mpr hlt] using h
  have heI : Function.Injective e := by
    intro i j hij
    have hcases : (v i=v j ∧ v (next i)=v (next j)) ∨
        (v i=v (next j) ∧ v (next i)=v j) := by
      dsimp [e,canonical] at hij
      split at hij <;> split at hij <;> simp at hij <;> tauto
    rcases hcases with h|h
    · exact hv h.1
    · have h1 := hv h.1
      have h2 := hv h.2
      exact ((next_no_short hn j).2 (by rw [← h1,h2])).elim
  let σ (d : Edge) : Bool := decide (∃ i, e i=d ∧ v i<v (next i))
  have hor (i : Fin n) : signedEdge σ (e i)=(v i,v (next i)) := by
    by_cases h : v i<v (next i)
    · have hσ : σ (e i)=true := by simp [σ,show ∃ j,e j=e i ∧ v j<v (next j) from ⟨i,rfl,h⟩]
      unfold signedEdge
      rw [hσ]
      simp [e,canonical,h.le]
    · have h' : v (next i)<v i := lt_of_le_of_ne (le_of_not_gt h)
        (fun heq=> (next_no_short hn i).1 (hv heq))
      have hσ : σ (e i)=false := by
        simp only [σ,decide_eq_false_iff_not]
        rintro ⟨j,hj,hj'⟩
        exact h ((heI hj) ▸ hj')
      unfold signedEdge
      rw [hσ]
      simp [e,canonical,not_le.mpr h']
  have htail (i : Fin n) : tail σ (e i)=v i := congrArg Prod.fst (hor i)
  have htip (i : Fin n) : tip σ (e i)=v (next i) := congrArg Prod.snd (hor i)
  have hmem (i : Fin n) : e i∈C := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have hsub : C⊆S := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact he i
  refine ⟨C,hsub,σ,?_,hmem⟩
  constructor
  · intro w hw
    obtain ⟨d,hd,hw⟩ := hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    have hvertex : ∃ j,v j=w := by
      rcases hw with hh|hh
      · exact ⟨i,(htail i).symm.trans hh⟩
      · exact ⟨next i,(htip i).symm.trans hh⟩
    obtain ⟨j,hj⟩ := hvertex
    obtain ⟨k,hk⟩ := next_surj j
    refine ⟨e k,hmem k,e j,hmem j,by rw [htip,hk,hj],
      by rw [htail,hj],?_,?_⟩
    · intro d hd h
      obtain ⟨l,_,rfl⟩ := mem_image.mp hd
      have hl : next l=next k := hv (by rw [← htip,h,hk,hj])
      exact congrArg e (next_inj hl)
    · intro d hd h
      obtain ⟨l,_,rfl⟩ := mem_image.mp hd
      exact congrArg e (hv ((htail l).symm.trans (h.trans hj.symm)))
  · intro d hd f hf
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    obtain ⟨j,_,rfl⟩ := mem_image.mp hf
    have hh := cyclic_forward (R:=fun a b=>follows C σ (e a) (e b))
      (fun a=>⟨hmem a,hmem (next a),by rw [htip,htail]⟩) i j
    induction hh with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih => exact (ih (mem_univ _) (hmem _)).tail h

theorem cycle_walk_core (S : Finset Edge) (ho : ordered S) {u : ℤ}
    (p : (supportGraph S).Walk u u) (hp : p.IsCycle) :
    ∃ C⊆S,∃ σ : Edge→Bool,CycleCore C σ ∧
      ∀ i : Fin p.length,canonical (p.getVert i.val,p.getVert (next i).val)∈C := by
  have hn := hp.three_le_length
  let v (i : Fin p.length) := p.getVert i.val
  have hi : Function.Injective v := by
    intro a b h
    apply Fin.ext
    exact hp.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) h
  have ha (i : Fin p.length) : (supportGraph S).Adj (v i) (v (next i)) := by
    have h := p.adj_getVert_succ i.isLt
    dsimp [v,next]
    split
    · exact h
    · have hlen : i.val+1=p.length := by omega
      rw [hlen,p.getVert_length] at h
      simpa only [p.getVert_zero] using h
  exact indexed_core S ho hn v hi ha

/-- Reachable endpoints of an actual deleted pivot restore a simple cycle
in the original support. Neither a directed core nor a peeling order is supplied. -/
theorem pivot_core (S : Finset Edge) (ho : ordered S) {pivot : Edge} (hp : pivot∈S)
    (hr : (supportGraph (S.erase pivot)).Reachable pivot.2 pivot.1) :
    ∃ C⊆S, pivot∈C ∧ ∃ σ : Edge→Bool,CycleCore C σ := by
  classical
  obtain ⟨q,hq⟩ := hr.exists_isPath
  let r := q.mapLe (supportGraph_mono (erase_subset pivot S))
  have hrpath : r.IsPath := hq.mapLe _
  have hadj : (supportGraph S).Adj pivot.1 pivot.2 :=
    (adj_iff S _ _).mpr ⟨(ho pivot hp).ne,Or.inl (by simpa using hp)⟩
  have hnmem : s(pivot.1,pivot.2)∉r.edges := by
    intro h
    have hqmem : s(pivot.1,pivot.2)∈q.edges := by
      simpa only [r,SimpleGraph.Walk.edges_mapLe_eq_edges] using h
    have hh := q.edges_subset_edgeSet hqmem
    rw [SimpleGraph.mem_edgeSet] at hh
    rcases ((adj_iff _ _ _).mp hh).2 with hh|hh
    · exact (mem_erase.mp hh).1 (by simp)
    · have h1 := ho _ (mem_erase.mp hh).2
      have h2 := ho pivot hp
      omega
  let p := SimpleGraph.Walk.cons hadj r
  have hc : p.IsCycle := (SimpleGraph.Walk.cons_isCycle_iff r hadj).mpr ⟨hrpath,hnmem⟩
  obtain ⟨C,hC,σ,hcore,hmem⟩ := cycle_walk_core S ho p hc
  have hlen := hc.three_le_length
  let i : Fin p.length := ⟨0,by omega⟩
  have h := hmem i
  have hi : (next i).val=1 := by simp [next,i,show 1<p.length by omega]
  have he : canonical (p.getVert i.val,p.getVert (next i).val)=pivot := by
    rw [hi]
    dsimp [i,p]
    simpa using canonical_eq_of_lt (ho pivot hp)
  exact ⟨C,hC,he ▸ h,σ,hcore⟩

theorem support_insert_pivot (S : Finset Edge) (ho : ordered S) {pivot : Edge}
    (hp : pivot∈S) :
    supportGraph S=supportGraph (S.erase pivot) ⊔ SimpleGraph.edge pivot.1 pivot.2 := by
  ext u v
  rw [SimpleGraph.sup_adj,SimpleGraph.edge_adj,adj_iff,adj_iff]
  have _hlt := ho pivot hp
  constructor
  · rintro ⟨hne,h|h⟩
    · by_cases he : (u,v)=pivot
      · right
        exact ⟨Or.inl ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩,hne⟩
      · exact Or.inl ⟨hne,Or.inl (mem_erase.mpr ⟨he,h⟩)⟩
    · by_cases he : (v,u)=pivot
      · right
        exact ⟨Or.inr ⟨congrArg Prod.snd he,congrArg Prod.fst he⟩,hne⟩
      · exact Or.inl ⟨hne,Or.inr (mem_erase.mpr ⟨he,h⟩)⟩
  · rintro (⟨hne,h|h⟩|h)
    · exact ⟨hne,Or.inl (mem_erase.mp h).2⟩
    · exact ⟨hne,Or.inr (mem_erase.mp h).2⟩
    · rcases h.1 with h'|h'
      · have he : (u,v)=pivot := Prod.ext h'.1 h'.2
        exact ⟨h.2,Or.inl (he.symm ▸ hp)⟩
      · have he : (v,u)=pivot := Prod.ext h'.2 h'.1
        exact ⟨h.2,Or.inr (he.symm ▸ hp)⟩

theorem native_pivot_dichotomy (S : Finset Edge) (ho : ordered S) {pivot : Edge}
    (hp : pivot∈S) (hT : (supportGraph (S.erase pivot)).IsAcyclic) :
    PeelsTo ∅ S ∨ ∃ C⊆S,pivot∈C ∧ ∃ σ : Edge→Bool,CycleCore C σ ∧ PeelsTo C S := by
  by_cases hr : (supportGraph (S.erase pivot)).Reachable pivot.2 pivot.1
  · obtain ⟨C,hC,hpC,σ,hc⟩ := pivot_core S ho hp hr
    exact Or.inr ⟨C,hC,hpC,σ,hc,native_cycle_decomposition S C ho hC hpC hT hc⟩
  · left
    apply acyclic_peels_empty S ho
    rw [support_insert_pivot S ho hp]
    exact hT.sup_edge_of_not_reachable (fun h=>hr h.symm)

theorem native_pivot_actual (S : Finset Edge) (ho : ordered S) {pivot : Edge}
    (hp : pivot∈S) (hT : (supportGraph (S.erase pivot)).IsAcyclic)
    (r s : ℤ→ℕ) (x : Edge→ℚ) (hb : bounded S x)
    (hd : ∀ v,outInc S x v=r v∧inInc S x v=s v) (hg : PairLaw S x)
    (hfrac : ∃ e∈S,¬(x e=0∨x e=1)) :
    ∃ C⊆S,pivot∈C ∧ ∃ σ : Edge→Bool,CycleCore C σ ∧ PeelsTo C S ∧
      (Actual S r s ↔ ¬SameGap C σ) := by
  rcases native_pivot_dichotomy S ho hp hT with hF|⟨C,hC,hpC,σ,hc,hpeel⟩
  · have hI : degreeIntegral S x := fun v=>⟨r v,by simpa using (hd v).1⟩
    obtain ⟨e,he,hne⟩ := hfrac
    exact (hne ((integral_iff_binary (hb e he).1 (hb e he).2).mp
      ((peel_integral hF ho x hI).2 e he (by simp)))).elim
  · exact ⟨C,hC,hpC,σ,hc,hpeel,unicyclic_feasible_iff hpeel hc ho r s x hb hd hg hfrac⟩

/-- The native leaf-attached triangle supplies the automatic extraction
with a concrete path, not an assumed pre-labelled directed core. -/
theorem attached_auto_core :
    ∃ C⊆attachedTriangle,(0,2)∈C ∧ ∃ σ : Edge→Bool,
      CycleCore C σ ∧ PeelsTo C attachedTriangle ∧ SameGap C σ := by
  obtain ⟨hb,hd,hg⟩ := attached_half_feasible
  have hfrac : ∃ e∈attachedTriangle,¬(attachedX e=0∨attachedX e=1) :=
    ⟨(0,1),by decide,by norm_num [attachedX]⟩
  obtain ⟨C,hC,hp,σ,hc,hpeel,heq⟩ := native_pivot_actual attachedTriangle attached_ordered
    (pivot:=(0,2)) (by decide) attached_pivot_acyclic attachedOut attachedIn attachedX hb hd hg hfrac
  have hs : SameGap C σ := by
    by_contra hn
    exact attached_native_no_integer (heq.mpr hn)
  exact ⟨C,hC,hp,σ,hc,hpeel,hs⟩

#print axioms attached_auto_core
#print axioms next_inj
#print axioms next_surj
#print axioms next_no_short
#print axioms cyclic_forward
#print axioms indexed_core
#print axioms cycle_walk_core
#print axioms pivot_core
#print axioms support_insert_pivot
#print axioms native_pivot_dichotomy
#print axioms native_pivot_actual
end NativeCycleExtraction
