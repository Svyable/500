/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Native collision cap in any cubic 32-vertex graph with no far edge pair.
No girth assumption is needed for this necessary condition. -/
import AdjacentRoot
import C9Collision
import C9CollisionPermImport
namespace Erdos934Subcubic
open Finset SimpleGraph C9Collision
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

variable (H : SimpleGraph (Fin 32)) [DecidableRel H.Adj]

def nativeAdj (u v : Nat) : Bool :=
  if hu : u<32 then if hv : v<32 then decide (H.Adj ⟨u,hu⟩ ⟨v,hv⟩)
    else false else false

theorem nativeAdj_range {u v : Nat} (h : nativeAdj H u v=true) : u<32∧v<32 := by
  by_cases hu : u<32
  · by_cases hv : v<32
    · exact ⟨hu,hv⟩
    · simp [nativeAdj,hu,hv] at h
  · simp [nativeAdj,hu] at h

theorem nativeAdj_iff (u v : Fin 32) :
    nativeAdj H u.val v.val=true ↔ H.Adj u v := by
  simp [nativeAdj,u.isLt,v.isLt]

theorem native_nexts_le (hd : ∀ v,(H.neighborFinset v).card=3)
    {u v : Nat} (h : nativeAdj H u v=true) :
    (nexts (nativeAdj H) u v).length≤2 := by
  obtain ⟨hu,hv⟩ := nativeAdj_range H h
  let U : Fin 32 := ⟨u,hu⟩
  let V : Fin 32 := ⟨v,hv⟩
  have had : H.Adj U V := (nativeAdj_iff H U V).mp h
  have hU : U∈H.neighborFinset V := (H.mem_neighborFinset _ _).mpr had.symm
  let N := ((H.neighborFinset V).erase U).image Fin.val
  let ns := nexts (nativeAdj H) u v
  have hnodup : ns.Nodup := (List.nodup_range).filter _
  have hsubset : ns.toFinset⊆N := by
    intro w hw
    have hm : w∈(List.range 32).filter (fun w=>nativeAdj H v w && w != u) :=
      List.mem_toFinset.mp hw
    obtain ⟨hr,hp⟩ := List.mem_filter.mp hm
    have hwlt := List.mem_range.mp hr
    let W : Fin 32 := ⟨w,hwlt⟩
    simp only [Bool.and_eq_true] at hp
    have hd' : H.Adj V W := (nativeAdj_iff H V W).mp hp.1
    have hne : w≠u := by simpa using hp.2
    have hWU : W≠U := fun hWU=>hne (congrArg Fin.val hWU)
    exact mem_image.mpr ⟨W,mem_erase.mpr ⟨hWU,(H.mem_neighborFinset _ _).mpr hd'⟩,rfl⟩
  have hc := card_le_card hsubset
  rw [List.toFinset_card_of_nodup hnodup] at hc
  have hN : N.card≤2 := by
    unfold N
    exact card_image_le.trans (by rw [card_erase_of_mem hU,hd])
  exact hc.trans hN

theorem native_walk_cover {x z : Fin 32} (p : H.Walk x z) (hp : p.length<4)
    (y w : Fin 32) (hzw : H.Adj z w) :
    canonEdge z.val w.val∈rootedEnds (nativeAdj H) (x.val,y.val) := by
  have hb : ∀ u v,nativeAdj H u v=true→u<32∧v<32 :=
    fun _ _ h=>nativeAdj_range H h
  have hzw' := (nativeAdj_iff H z w).mpr hzw
  cases p with
  | nil =>
    exact cover0 (nativeAdj H) hb _ _ _ hzw'
  | @cons _ t _ e p =>
    simp only [Walk.length_cons] at hp
    have e' := (nativeAdj_iff H x t).mpr e
    cases p with
    | nil =>
      exact cover1 (nativeAdj H) hb _ _ _ _ e' hzw'
    | @cons _ r _ f p =>
      simp only [Walk.length_cons] at hp
      have f' := (nativeAdj_iff H t r).mpr f
      cases p with
      | nil =>
        exact cover2 (nativeAdj H) hb _ _ _ _ _ e' f' hzw'
      | @cons _ q _ j p =>
        simp only [Walk.length_cons] at hp
        have j' := (nativeAdj_iff H r q).mpr j
        cases p with
        | nil =>
          exact cover3 (nativeAdj H) hb _ _ _ _ _ _ e' f' j' hzw'
        | cons j2 p =>
          simp only [Walk.length_cons] at hp
          omega

theorem native_edge_cover (hf : ¬HasFarEdges H 4) {u v w x : Fin 32}
    (huv : H.Adj u v) (hwx : H.Adj w x) :
    canonEdge w.val x.val∈rootedEnds (nativeAdj H) (u.val,v.val) := by
  obtain ⟨a,ha,b,hb,p,hp⟩ := near_edges H hf huv hwx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  rcases ha with ha|ha
  · subst a
    rcases hb with hb|hb
    · subst b
      exact native_walk_cover H p hp v x hwx
    · subst b
      rw [canonEdge_comm w.val x.val]
      exact native_walk_cover H p hp v w hwx.symm
  · subst a
    rcases hb with hb|hb
    · subst b
      exact (rooted_swap (nativeAdj H) u.val v.val _).mpr
        (native_walk_cover H p hp u x hwx)
    · subst b
      rw [canonEdge_comm w.val x.val]
      exact (rooted_swap (nativeAdj H) u.val v.val _).mpr
        (native_walk_cover H p hp u w hwx.symm)

def modFin32 (n : Nat) : Fin 32 := ⟨n%32,Nat.mod_lt n (by decide)⟩

def labelSym (e : C9Loss4.Edge) : Sym2 (Fin 32) :=
  s(modFin32 e.1,modFin32 e.2)

theorem labelSym_canon (u v : Fin 32) :
    labelSym (canonEdge u.val v.val)=s(u,v) := by
  have hu : modFin32 u.val=u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
  have hv : modFin32 v.val=v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
  by_cases h : u.val≤v.val
  · simp [labelSym,canonEdge,min_eq_left h,max_eq_right h,hu,hv]
  · have h' : v.val≤u.val := by omega
    simp only [labelSym,canonEdge,min_eq_right h',max_eq_left h',hu,hv]
    exact Sym2.eq_swap

theorem native_distinct_cover (hd : ∀ v,(H.neighborFinset v).card=3)
    (hf : ¬HasFarEdges H 4) {u v : Fin 32} (huv : H.Adj u v) :
    48≤(distinctEnds (rootedEnds (nativeAdj H) (u.val,v.val))).length := by
  classical
  let L := distinctEnds (rootedEnds (nativeAdj H) (u.val,v.val))
  have hn : H.edgeFinset⊆L.toFinset.image labelSym := by
    intro e
    refine Sym2.inductionOn e ?_
    intro w x he
    have hwx := (H.mem_edgeSet).mp ((H.mem_edgeFinset).mp he)
    have hk := native_edge_cover H hf huv hwx
    have hm : canonEdge w.val x.val∈L :=
      (mem_distinctEnds _ _).mpr hk
    exact mem_image.mpr ⟨_,List.mem_toFinset.mpr hm,labelSym_canon w x⟩
  have h := card_le_card hn
  have hec : H.edgeFinset.card=48 := by
    have hs := H.sum_degrees_eq_twice_card_edges
    have he : ∀ v,H.degree v=3 := hd
    simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    omega
  rw [hec] at h
  exact h.trans (card_image_le.trans (List.toFinset_card_le L))

theorem native_collision_cap (hd : ∀ v,(H.neighborFinset v).card=3)
    (hf : ¬HasFarEdges H 4) (g : C9Loss4.Graph)
    (hsub : ∀ u v,adjacency g u v=true→nativeAdj H u v=true)
    {u v : Fin 32} (huv : H.Adj u v) :
    edgeCollision g (u.val,v.val)=false :=
  collision_cap _ hsub
    (rootedEnds_length_le _ (fun _ _ h=>native_nexts_le H hd h) _
      ((nativeAdj_iff H u v).mpr huv) ((nativeAdj_iff H v u).mpr huv.symm))
    (native_distinct_cover H hd hf huv)

/-- An injective partial coordinate chart already suffices. Extend it
to a permutation, rather than imposing fictitious blank coordinates. -/
theorem native_collision_of_partial (hd : ∀ v,(H.neighborFinset v).card=3)
    (hf : ¬HasFarEdges H 4) (g : C9Loss4.Graph) (n : Nat) (hn : n≤32)
    (lab : Nat→Fin 32)
    (hinj : ∀ a<n,∀ b<n,lab a=lab b→a=b)
    (hrows : ∀ a b,adjacency g a b=true→a<n∧b<n∧H.Adj (lab a) (lab b))
    {a b : Nat} (hab : adjacency g a b=true) :
    edgeCollision g (a,b)=false := by
  classical
  let f : Fin n→Fin 32 := fun i=>⟨i.val,lt_of_lt_of_le i.isLt hn⟩
  let k : Fin n→Fin 32 := fun i=>lab i.val
  have hfI : Function.Injective f := fun i j h=>Fin.ext (congrArg (fun q : Fin 32=>q.val) h)
  have hkI : Function.Injective k :=
    fun i j h=>Fin.ext (hinj i.val i.isLt j.val j.isLt h)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f k hfI hkI
  let J := H.comap σ
  let _ : DecidableRel J.Adj := Classical.decRel _
  let iso : J ≃g H := SimpleGraph.Iso.comap σ _
  have hJfar : ¬HasFarEdges J 4 := by
    rintro ⟨u,v,w,x,huv,hwx,hfar⟩
    apply hf
    refine ⟨iso u,iso v,iso w,iso x,iso.map_adj_iff.mpr huv,iso.map_adj_iff.mpr hwx,?_⟩
    intro a ha b hb
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · rw [iso.edist_eq]; exact hfar u (by simp) w (by simp)
    · rw [iso.edist_eq]; exact hfar u (by simp) x (by simp)
    · rw [iso.edist_eq]; exact hfar v (by simp) w (by simp)
    · rw [iso.edist_eq]; exact hfar v (by simp) x (by simp)
  have hJdeg : ∀ v,(J.neighborFinset v).card=3 := by
    intro v
    change J.degree v=3
    have hc := Fintype.card_congr (iso.mapNeighborSet v)
    rw [J.card_neighborSet_eq_degree,H.card_neighborSet_eq_degree] at hc
    rw [hc]
    exact hd (σ v)
  have hsub : ∀ u v,adjacency g u v=true→nativeAdj J u v=true := by
    intro u v h
    obtain ⟨hu,hv,he⟩ := hrows u v h
    let U := f ⟨u,hu⟩
    let V := f ⟨v,hv⟩
    have hU : σ U=lab u := hσ ⟨u,hu⟩
    have hV : σ V=lab v := hσ ⟨v,hv⟩
    have hh : J.Adj U V := by
      change H.Adj (σ U) (σ V)
      rwa [hU,hV]
    exact (nativeAdj_iff J U V).mpr hh
  obtain ⟨ha,hb,he⟩ := hrows a b hab
  let A := f ⟨a,ha⟩
  let B := f ⟨b,hb⟩
  have hAB : J.Adj A B := by
    change H.Adj (σ A) (σ B)
    have hA : σ A=lab a := hσ ⟨a,ha⟩
    have hB : σ B=lab b := hσ ⟨b,hb⟩
    rwa [hA,hB]
  exact native_collision_cap J hJdeg hJfar g hsub hAB

#print axioms nativeAdj_range
#print axioms nativeAdj_iff
#print axioms native_nexts_le
#print axioms native_walk_cover
#print axioms native_edge_cover
#print axioms labelSym_canon
#print axioms native_distinct_cover
#print axioms native_collision_cap
#print axioms native_collision_of_partial
end Erdos934Subcubic
