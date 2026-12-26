import PacketMatching
import Mathlib.Combinatorics.Hall.Finite

/-! Permutation-averaged full-hole matching on the two-omission clique.
Only this family is symmetric; no Hall claim for arbitrary EMC families. -/
open Finset TwoSpares Rainbow FarEMC
namespace PacketMatchingEMC
variable {α : Type*} [DecidableEq α]

def liftPerm (U : Finset α) (σ : Equiv.Perm ↥U) : Equiv.Perm α :=
  Equiv.subtypeCongr σ (Equiv.refl {x : α // x∉U})

theorem lift_inside (U : Finset α) (σ : Equiv.Perm ↥U) (x : ↥U) :
    liftPerm U σ x.val=(σ x).val := by
  simp [liftPerm,Equiv.subtypeCongr,Equiv.sumCompl,x.property]

theorem lift_outside (U : Finset α) (σ : Equiv.Perm ↥U) {x : α} (hx:x∉U) :
    liftPerm U σ x=x := by
  simp [liftPerm,Equiv.subtypeCongr,Equiv.sumCompl,hx]

theorem lift_map_container {U A : Finset α} (h : U⊆A) (σ : Equiv.Perm ↥U) :
    A.map (liftPerm U σ).toEmbedding=A := by
  apply eq_of_subset_of_card_le ?_ (by simp)
  intro y hy
  obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
  change liftPerm U σ x∈A
  by_cases hxU:x∈U
  · rw [show liftPerm U σ x=(σ ⟨x,hxU⟩).val from lift_inside U σ ⟨x,hxU⟩]
    exact h (σ ⟨x,hxU⟩).property
  · rwa [lift_outside U σ hxU]

/-- The symmetry is an actual permutation fixing each named omitted
point and each named centre, not an independent phase shift. -/
theorem lift_fixes_centres_omissions (S P C : Finset α)
    (σ : Equiv.Perm ↥((S\P)\C)) {x : α} (hx:x∈C∪P) :
    liftPerm ((S\P)\C) σ x=x := by
  apply lift_outside
  intro h
  rcases mem_union.mp hx with hc|hp
  · exact (mem_sdiff.mp h).2 hc
  · exact (mem_sdiff.mp (mem_sdiff.mp h).1).2 hp

omit [DecidableEq α] in
theorem map_subset_fixed (τ : Equiv.Perm α) (T A : Finset α)
    (ha : A.map τ.toEmbedding=A) : T.map τ.toEmbedding⊆A ↔ T⊆A := by
  constructor
  · intro h x hx
    have hm:=h (mem_map.mpr ⟨x,hx,rfl⟩)
    rw [←ha] at hm
    obtain ⟨y,hy,e⟩:=mem_map.mp hm
    exact τ.injective e ▸ hy
  · intro h x hx
    obtain ⟨y,hy,rfl⟩:=mem_map.mp hx
    rw [←ha]
    exact mem_map.mpr ⟨y,h hy,rfl⟩

/-- Every permutation fixes the omitted and centre classes pointwise,
not just their cardinalities; the whole hole family is invariant. -/
theorem lift_preserves_holes (S P C : Finset α) (r : ℕ)
    (σ : Equiv.Perm ↥((S\P)\C)) {h : Finset α} (hh:h∈holes S P C r) :
    h.map (liftPerm ((S\P)\C) σ).toEmbedding∈holes S P C r := by
  let U:=(S\P)\C
  let τ:=liftPerm U σ
  have hS : S.map τ.toEmbedding=S := lift_map_container
    (sdiff_subset.trans sdiff_subset : U⊆S) σ
  have hSC : (S\C).map τ.toEmbedding=S\C := lift_map_container (fun x hx=>
    mem_sdiff.mpr ⟨(sdiff_subset.trans sdiff_subset : U⊆S) hx,(mem_sdiff.mp hx).2⟩) σ
  have hSP : (S\P).map τ.toEmbedding=S\P := lift_map_container (sdiff_subset : U⊆S\P) σ
  obtain ⟨hstar,hno⟩:=mem_sdiff.mp hh
  obtain ⟨hmem,hnoC⟩:=mem_sdiff.mp hstar
  obtain ⟨hsub,hcard⟩:=mem_powersetCard.mp hmem
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr
    ⟨(map_subset_fixed τ h S hS).mpr hsub,by rw [card_map,hcard]⟩,?_⟩,?_⟩
  · intro h'
    exact hnoC (mem_powersetCard.mpr ⟨(map_subset_fixed τ h (S\C) hSC).mp
      (mem_powersetCard.mp h').1,hcard⟩)
  · intro h'
    exact hno (mem_powersetCard.mpr ⟨(map_subset_fixed τ h (S\P) hSP).mp
      (mem_powersetCard.mp h').1,hcard⟩)

theorem lift_commutes (U : Finset α) (σ : Equiv.Perm ↥U) (X : Finset ↥U) :
    (X.map σ.toEmbedding).map (Function.Embedding.subtype (·∈U))=
      (X.map (Function.Embedding.subtype (·∈U))).map (liftPerm U σ).toEmbedding := by
  rw [map_map,map_map]
  congr 1
  ext x
  exact (lift_inside U σ x).symm

omit [DecidableEq α] in
theorem univ_subtype_map (U : Finset α) :
    (univ : Finset ↥U).map (Function.Embedding.subtype (·∈U))=U := by
  ext x
  constructor
  · intro h
    obtain ⟨y,_,rfl⟩:=mem_map.mp h
    exact y.property
  · intro h
    exact mem_map.mpr ⟨⟨x,h⟩,mem_univ _,rfl⟩

theorem escape_map {S P C : Finset α} (r : ℕ) :
    (TwoSpares.layer ↥((S\P)\C) r).map
      (Finset.mapEmbedding (Function.Embedding.subtype (·∈(S\P)\C))).toEmbedding =
      escapes S P C r := by
  symm
  rw [escapes_eq]
  calc
    _= ((univ : Finset ↥((S\P)\C)).map (Function.Embedding.subtype (·∈(S\P)\C))).powersetCard r := by
      rw [univ_subtype_map]
    _=_ := powersetCard_map _ _ _


/-- Every individual full hole has an actual disjoint escape. -/
theorem hole_has_escape {S P C : Finset α} {k : ℕ}
    (hp:P⊆S) (cp:P.card=2) (hc:C⊆S\P) (cc:C.card=3) (hn:S.card=4*k+13)
    {h : Finset α} (hh:h∈holes S P C (k+3)) :
    ∃ X : Finset ↥((S\P)\C), X.card=k+3 ∧
      Disjoint (X.map (Function.Embedding.subtype (·∈(S\P)\C))) h := by
  let U:=(S\P)\C
  have hU:U.card=4*k+8:=by unfold U; rw [card_sdiff_of_subset hc,card_sdiff_of_subset hp,cc,cp,hn]; omega
  have hcard:h.card=k+3:=(mem_powersetCard.mp (mem_sdiff.mp (mem_sdiff.mp hh).1).1).2
  have hroom:k+3≤(U\h).card:=by
    have hsum:=card_sdiff_add_card_inter U h
    have hle: (U∩h).card≤h.card:=card_le_card inter_subset_right
    omega
  obtain ⟨e,he,hec⟩:=exists_subset_card_eq hroom
  have heU:e∈U.powersetCard (k+3):=mem_powersetCard.mpr ⟨he.trans sdiff_subset,hec⟩
  rw [←univ_subtype_map U,powersetCard_map] at heU
  obtain ⟨X,hX,rfl⟩:=mem_map.mp heU
  exact ⟨X,(mem_powersetCard.mp hX).2,disjoint_left.mpr (fun x hx hh' => (mem_sdiff.mp (he hx)).2 hh')⟩

/-- Uniform permutations of the non-centre clique points certify the
Hall inequality for any subset of actual escapes. Every hole contributes
once in each permutation, and mapped holes never collide. -/
theorem full_hole_matching {S P C : Finset α} {k : ℕ}
    (hp:P⊆S) (cp:P.card=2) (hc:C⊆S\P) (cc:C.card=3) (hn:S.card=4*k+13) :
    ∃ f : ↥(escapes S P C (k+3))→Finset α, Function.Injective f ∧
      ∀ e, f e∈holes S P C (k+3) ∧ Disjoint e.val (f e) := by
  classical
  let U:=(S\P)\C
  let b:=Function.Embedding.subtype (·∈U)
  let r:=k+3
  let L:=TwoSpares.layer ↥U r
  let H:=holes S P C r
  let E:=escapes S P C r
  let t:=fun e : ↥L=>H.filter (fun h=>Disjoint (e.val.map b) h)
  have hU:U.card=4*k+8:=by unfold U; rw [card_sdiff_of_subset hc,card_sdiff_of_subset hp,cc,cp,hn]; omega
  have hEL : L.map (Finset.mapEmbedding b).toEmbedding=E:=escape_map (S:=S) (P:=P) (C:=C) r
  have hLE : L.card=E.card:=by rw [←hEL,card_map]
  have hH : E.card≤H.card := by
    have heq : H.card+(clique S P r).card=E.card+(star S C r).card:=by
      unfold H E holes escapes
      rw [card_sdiff_add_card,card_sdiff_add_card,union_comm]
    have hm:=star_dominates hp cp hc cc hn
    change (clique S P r).card<(star S C r).card at hm
    omega
  have data : ∀ h∈H,∃ X : Finset ↥U,X.card=r ∧ Disjoint (X.map b) h :=
    fun h hh=>hole_has_escape hp cp hc cc hn hh
  choose! f hf using data
  obtain ⟨g,hg,hgt⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp (by
    intro A
    let B:=A.image Subtype.val
    let V:=A.biUnion t
    let w:=fun X : Finset ↥U=> if X∈B then 1 else 0
    have hB : B⊆L := by
      intro x hx
      obtain ⟨e,_,rfl⟩:=mem_image.mp hx
      exact e.property
    have hBA : B.card=A.card:=card_image_of_injective _ Subtype.val_injective
    have hsw : (∑ X∈L,w X)=A.card := by
      unfold w
      rw [←sum_filter]
      have he : L.filter (fun X=>X∈B)=B := by
        ext X
        exact ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨hB h,h⟩⟩
      rw [he]
      simp [hBA]
    have each : ∀ σ : Equiv.Perm ↥U, (∑ h∈H,w ((f h).map σ.toEmbedding))≤V.card := by
      intro σ
      let R:=H.filter (fun h=>(f h).map σ.toEmbedding∈B)
      have hR : (∑ h∈H,w ((f h).map σ.toEmbedding))=R.card:=by
        unfold w
        rw [←sum_filter]
        simp [R]
      rw [hR]
      apply card_le_card_of_injOn (fun h=>h.map (liftPerm U σ).toEmbedding)
      · intro h hh
        obtain ⟨hhH,hB⟩:=mem_filter.mp hh
        obtain ⟨e,he,hEq⟩:=mem_image.mp hB
        refine mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨lift_preserves_holes S P C r σ hhH,?_⟩⟩
        rw [hEq,lift_commutes]
        exact (disjoint_map _).mpr (hf h hhH).2
      · exact (map_injective (liftPerm U σ).toEmbedding).injOn
    have hsum:=sum_le_sum (s:=univ) (fun σ _=>each σ)
    rw [sum_comm,sum_const,nsmul_eq_mul,Nat.cast_id] at hsum
    let M := Fintype.card (Equiv.Perm ↥U)
    let K := (Fintype.card ↥U).choose r
    have hK:K=L.card:=by simp [K,L,TwoSpares.layer]
    have h := Nat.mul_le_mul_left K hsum
    rw [mul_sum] at h
    have av : ∀ h∈H,K*(∑ σ : Equiv.Perm ↥U,w ((f h).map σ.toEmbedding))=M*A.card:=by
      intro h hh
      have ha:=TwoSpares.average w (hf h hh).1
      change K*(∑ σ : Equiv.Perm ↥U,w ((f h).map σ.toEmbedding))=
        M*∑ X∈L,w X at ha
      rw [hsw] at ha
      exact ha
    rw [sum_congr rfl av,sum_const,nsmul_eq_mul,Nat.cast_id] at h
    change H.card*(M*A.card)≤K*(M*V.card) at h
    have h' : M*(A.card*H.card)≤M*(K*V.card):=by
      calc
        _=H.card*(M*A.card):=by ring
        _≤K*(M*V.card):=h
        _=_:=by ring
    have h'' := Nat.le_of_mul_le_mul_left h' (show 0<M from Fintype.card_pos)
    rw [hK,hLE] at h''
    have h1:=Nat.mul_le_mul_left A.card hH
    have h2:A.card*E.card≤E.card*V.card := h1.trans h''
    have h3:E.card*A.card≤E.card*V.card:=by simpa [Nat.mul_comm] using h2
    have hpos:0<E.card:=by rw [←hLE,←hK]; unfold K; rw [Fintype.card_coe,hU]; exact Nat.choose_pos (by omega)
    exact Nat.le_of_mul_le_mul_left h3 hpos)
  have repr : ∀ e : ↥E,∃ X : ↥L,X.val.map b=e.val := by
    intro e
    have he : e.val∈L.map (Finset.mapEmbedding b).toEmbedding := by
      rw [hEL]
      exact e.property
    obtain ⟨X,hX,heq⟩:=mem_map.mp he
    exact ⟨⟨X,hX⟩,heq⟩
  choose read hr using repr
  have hinj : Function.Injective read := by
    intro e e' he
    apply Subtype.ext
    rw [←hr e,←hr e',he]
  refine ⟨g∘read,hg.comp hinj,?_⟩
  intro e
  obtain ⟨hh,hd⟩:=mem_filter.mp (hgt (read e))
  change g (read e)∈H ∧ Disjoint e.val (g (read e))
  exact ⟨hh,hr e ▸ hd⟩

#print axioms lift_inside
#print axioms lift_outside
#print axioms lift_fixes_centres_omissions
#print axioms lift_preserves_holes
#print axioms hole_has_escape
#print axioms full_hole_matching
end PacketMatchingEMC
