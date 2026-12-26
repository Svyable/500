import BookDepth

/-! # Deficit-robust two-layer book proof

The full singleton-centre hypothesis can be replaced by a strict finite
hole budget. A retained lower row of marked depth j, disjoint from j
exterior rows, forces at least choose((m-j)t,t) distinct singleton holes
on the actual ground set. This is the sharp residual-pool price, rather
than a Boolean star-saturation premise. -/

open Finset TwoSpares Rainbow BookEMC BookDepth
open scoped BigOperators

namespace BookDeficit

variable {β : Type*} [DecidableEq β]

/-- The ordinary singleton-centre holes on the real exterior pool. -/
def holeTail (F : Finset (Finset β)) (W : Finset β) (t : ℕ) (c : β) :=
  (W.powersetCard t).filter fun X => insert c X∉F

/-- The precise global singleton hole budget. -/
def holes (F : Finset (Finset β)) (C W : Finset β) (t : ℕ) : ℕ :=
  ∑ c∈C,(holeTail F W t c).card

/-- The residual reservation tariff transfers into the global singleton
hole ledger, even for a non-full star. -/
theorem reserve_holes (F G : Finset (Finset β)) (C W C' P : Finset β) (d t : ℕ)
    (hC' : C'⊆C) (hP : P⊆W)
    (lim : MatchingBound F (C'.card+d)) (hG : G⊆F)
    (hpair : ∀ a∈G,∀ b∈G,a≠b→Disjoint a b)
    (hout : ∀ a∈G,Disjoint a C') (hpool : Disjoint C' P)
    (haway : ∀ a∈G,Disjoint a P) (room : C'.card*t≤P.card) :
    P.card.choose t*(G.card-d)≤holes F C W t := by
  classical
  let b : P ↪ β := Function.Embedding.subtype (·∈P)
  have h := Rainbow.forced_partial (b:=b) lim hG hpair hout
    (fun x hx => disjoint_left.mp hpool hx x.property)
    (fun a ha x hx => disjoint_left.mp (haway a ha) hx x.property) t
  have hprice := Rainbow.lower h (by simpa using room)
  have hc := Rainbow.cost_loss (I:=C') (k:=t) (D:=Rainbow.missing F b t) (fun _ _=>filter_subset _ _)
  rw [Fintype.card_coe,hc] at hprice
  have hmap (c : β) :
      (Rainbow.missing F b t c).card≤(holeTail F W t c).card := by
    apply card_le_card_of_injOn (fun X : Finset P=>X.map b)
    · intro X hx
      obtain ⟨hX,hmiss⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,by rw [card_map,(mem_powersetCard.mp hX).2]⟩,hmiss⟩
      intro x hx'
      obtain ⟨y,_,rfl⟩ := mem_map.mp hx'
      exact hP y.property
    · intro X _ Y _ he
      exact map_injective b he
  exact hprice.trans ((sum_le_sum fun c _=>hmap c).trans
    (sum_le_sum_of_subset_of_nonneg hC' (fun _ _ _=>Nat.zero_le _)))

theorem depth_charge (F : Finset (Finset β)) (C W : Finset β) (z : β)
    (t j : ℕ)
    (hW : W.card=(C.card+1)*t) (hsep : Disjoint C W) (hzC : z∉C) (hzW : z∉W)
    (lim : MatchingBound F C.card)
    (J : Finset β) (hJ : J∈C.powersetCard j)
    (T : Finset W) (hT : T∈badDepth (exterior F W t) t j)
    (hlow : J∪liftExt W T∈lowerLayer F C W z t) :
    ((C.card-j)*t).choose t≤holes F C W t := by
  classical
  obtain ⟨hJs,hJc⟩ := mem_powersetCard.mp hJ
  obtain ⟨hT',hjt,M,hM,hMc,hPair,hAway⟩ := mem_filter.mp hT
  let U := liftExt W T
  let G := M.map (liftExt W)
  let Q := G.biUnion id
  let e := insert z (J∪U)
  let P := W\(Q∪U)
  let C' := C\J
  have hU : U⊆W := liftExt_inside W T
  have hUc : U.card=t-j := by rw [liftExt_card,(mem_powersetCard.mp hT').2]
  have hGc : G.card=j := by rw [card_map,hMc]
  have hGs (X : Finset β) (hx : X∈G) : X⊆W ∧ X∈F ∧ X.card=t+1 := by
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    have ha' := hM ha
    exact ⟨liftExt_inside W a,(mem_filter.mp ha').2,
      by rw [liftExt_card,(mem_powersetCard.mp (mem_filter.mp ha').1).2]⟩
  have hGpair : ∀ a∈G,∀ b∈G,a≠b→Disjoint a b := by
    intro a ha b hb hne
    obtain ⟨a',ha',rfl⟩ := mem_map.mp ha
    obtain ⟨b',hb',rfl⟩ := mem_map.mp hb
    exact (disjoint_map _).mpr (hPair _ ha' _ hb' (fun h=>hne (congrArg _ h)))
  have hGU (a : Finset β) (ha : a∈G) : Disjoint a U := by
    obtain ⟨a',ha',rfl⟩ := mem_map.mp ha
    exact (disjoint_map _).mpr (hAway a' ha')
  have hQ : Q⊆W := by
    intro x hx
    obtain ⟨a,ha,hxa⟩ := mem_biUnion.mp hx
    exact (hGs a ha).1 hxa
  have hQc : Q.card≤j*(t+1) := by
    rw [←hGc]
    exact card_biUnion_le_card_mul G id _ (fun a ha => (hGs a ha).2.2.le)
  have hP : P⊆W := sdiff_subset
  have hCc : C'.card+j=C.card := by
    dsimp [C']
    rw [card_sdiff_of_subset hJs,hJc]
    have hh := card_le_card hJs
    omega
  have hroom : C'.card*t≤P.card := by
    dsimp [P]
    rw [card_sdiff_of_subset (union_subset hQ hU),hW]
    have hcap := card_union_le Q U
    have hbound : (C.card+1)*t=C'.card*t+j*t+t := by rw [←hCc]; ring
    have hmul : j*(t+1)=j*t+j := by ring
    omega
  have heG (a : Finset β) (ha : a∈G) : Disjoint e a := by
    refine disjoint_insert_left.mpr ⟨fun h=>hzW ((hGs a ha).1 h),disjoint_union_left.mpr ⟨?_,(hGU a ha).symm⟩⟩
    exact hsep.mono hJs (hGs a ha).1
  have hne : e∉G := fun he=>hzW ((hGs e he).1 (mem_insert_self _ _))
  have hresSub : insert e G⊆F := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact (mem_filter.mp hlow).2
    · exact (hGs _ ha).2.1
  have hresPair : ∀ a∈insert e G,∀ b∈insert e G,a≠b→Disjoint a b := by
    intro a ha b hb hne'
    rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
    · exact (hne' rfl).elim
    · exact heG b hb
    · exact (heG a ha).symm
    · exact hGpair a ha b hb hne'
  have hresCard : (insert e G).card=j+1 := by rw [card_insert_of_notMem hne,hGc]
  have hout : ∀ a∈insert e G,Disjoint a C' := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · refine disjoint_insert_left.mpr ⟨fun h=>hzC (mem_sdiff.mp h).1,
        disjoint_union_left.mpr ⟨?_,hsep.symm.mono hU sdiff_subset⟩⟩
      exact disjoint_left.mpr fun x hx hy=>(mem_sdiff.mp hy).2 hx
    · exact hsep.symm.mono (hGs a ha).1 sdiff_subset
  have hawayG (a : Finset β) (ha : a∈G) : Disjoint a P :=
    disjoint_left.mpr fun x hx hy=>(mem_sdiff.mp hy).2 (mem_union_left _ (mem_biUnion.mpr ⟨a,ha,hx⟩))
  have haway : ∀ a∈insert e G,Disjoint a P := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · refine disjoint_insert_left.mpr ⟨fun h=>hzW (hP h),disjoint_union_left.mpr
        ⟨hsep.mono hJs hP,disjoint_left.mpr fun x hx hy=>(mem_sdiff.mp hy).2 (mem_union_right _ hx)⟩⟩
    · exact hawayG a ha
  have hl : MatchingBound F (C'.card+j) := hCc.symm ▸ lim
  have hh := reserve_holes F (insert e G) C W C' P j t sdiff_subset hP
    hl hresSub hresPair hout (hsep.mono sdiff_subset hP) haway hroom
  rw [hresCard,show j+1-j=1 by omega,mul_one] at hh
  have hc' : C'.card=C.card-j := by dsimp [C']; rw [card_sdiff_of_subset hJs,hJc]
  rw [hc'] at hroom
  exact (Nat.choose_le_choose t hroom).trans hh


/-- Uniform small-hole budget rules out every offending depth at most q. -/
theorem depth_missing_small (F : Finset (Finset β)) (C W : Finset β) (z : β)
    (t j q : ℕ) (hjq : j≤q)
    (hW : W.card=(C.card+1)*t) (hsep : Disjoint C W) (hzC : z∉C) (hzW : z∉W)
    (lim : MatchingBound F C.card) (hbudget : holes F C W t<((C.card-q)*t).choose t)
    (J : Finset β) (hJ : J∈C.powersetCard j)
    (T : Finset W) (hT : T∈badDepth (exterior F W t) t j) :
    J∪liftExt W T∉lowerLayer F C W z t := by
  intro h
  have hc := depth_charge F C W z t j hW hsep hzC hzW lim J hJ T hT h
  have hle : (C.card-q)*t≤(C.card-j)*t :=
    Nat.mul_le_mul_right t (Nat.sub_le_sub_left hjq _)
  exact (not_le_of_gt hbudget) ((Nat.choose_le_choose t hle).trans hc)

/-- Native exterior subset lifting is onto its full finite layer. -/
omit [DecidableEq β] in
theorem lift_layer_eq (W : Finset β) (t : ℕ) :
    (layer W t).map (liftExt W)=W.powersetCard t := by
  apply eq_of_subset_of_card_le
  · intro X hx
    obtain ⟨Y,hy,rfl⟩ := mem_map.mp hx
    exact mem_powersetCard.mpr ⟨liftExt_inside W Y,by rw [liftExt_card,(mem_powersetCard.mp hy).2]⟩
  · rw [card_map,card_powersetCard,card_powersetCard,card_univ,Fintype.card_coe]

/-- The zero-mark case is included in the same tariff, rather than
being silently assumed absent. -/
theorem lower_hits_small (F : Finset (Finset β)) (C W : Finset β) (z : β)
    (t q : ℕ) (hW : W.card=(C.card+1)*t) (hsep : Disjoint C W)
    (hzC : z∉C) (hzW : z∉W) (lim : MatchingBound F C.card)
    (hbudget : holes F C W t<((C.card-q)*t).choose t)
    (Y : Finset β) (hY : Y∈lowerLayer F C W z t) : ¬Y⊆W := by
  classical
  intro hsub
  have hY' : Y∈W.powersetCard t :=
    mem_powersetCard.mpr ⟨hsub,(mem_powersetCard.mp (mem_filter.mp hY).1).2⟩
  rw [←lift_layer_eq] at hY'
  obtain ⟨T,hT,rfl⟩ := mem_map.mp hY'
  have hb : T∈badDepth (exterior F W t) t 0 := by
    refine mem_filter.mpr ⟨by simpa using hT,Nat.zero_le _,∅,empty_subset _,rfl,by simp,by simp⟩
  have h := depth_missing_small F C W z t 0 q (Nat.zero_le q) hW hsep hzC hzW lim hbudget
    ∅ (by simp) T hb
  apply h
  simpa using hY

theorem all_depth_deficit_small (F : Finset (Finset β)) (C W : Finset β) (z : β)
    (t q : ℕ) (hW : W.card=(C.card+1)*t)
    (hsep : Disjoint C W) (hzC : z∉C) (hzW : z∉W) (lim : MatchingBound F C.card)
    (hbudget : holes F C W t<((C.card-q)*t).choose t) :
    (∑ i∈range q,C.card.choose (i+1)*(badDepth (exterior F W t) t (i+1)).card)+
      (lowerLayer F C W z t).card≤(C.card+W.card).choose t-W.card.choose t := by
  classical
  let L := (C∪W).powersetCard t\W.powersetCard t
  let H := lowerLayer F C W z t
  let f (i : ℕ) := badRows F C W t (i+1)
  have hH : H⊆L := by
    intro Y hy
    refine mem_sdiff.mpr ⟨(mem_filter.mp hy).1,?_⟩
    intro hY
    exact lower_hits_small F C W z t q hW hsep hzC hzW lim hbudget Y hy
      (mem_powersetCard.mp hY).1
  have hs : (range q).biUnion f⊆L\H := by
    intro Y hY
    obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hY
    obtain ⟨⟨J,T⟩,hJT,rfl⟩ := mem_image.mp hy
    obtain ⟨hJ,hT⟩ := mem_product.mp hJT
    obtain ⟨hJs,hJc⟩ := mem_powersetCard.mp hJ
    have htj := (mem_filter.mp hT).2.1
    have hU := liftExt_inside W T
    have hdis := hsep.mono hJs hU
    have hUc : (liftExt W T).card=t-(i+1) := by rw [liftExt_card,(mem_powersetCard.mp (mem_filter.mp hT).1).2]
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset (hJs.trans subset_union_left) (hU.trans subset_union_right),?_⟩,?_⟩,?_⟩
    · rw [card_union_of_disjoint hdis,hJc,hUc]; omega
    · intro hY
      have hJW : J⊆W := subset_union_left.trans (mem_powersetCard.mp hY).1
      have hJE : J=∅ := disjoint_self.mp (hsep.mono hJs hJW)
      rw [hJE,card_empty] at hJc
      omega
    · exact depth_missing_small F C W z t (i+1) q (by have := mem_range.mp hi; omega) hW hsep hzC hzW lim hbudget J hJ T hT
  have hd : (↑(range q) : Set ℕ).PairwiseDisjoint f := by
    intro i _ j _ hne
    apply disjoint_left.mpr
    intro Y hi hj
    have h₁ := badRows_marks F C W t (i+1) hsep Y hi
    have h₂ := badRows_marks F C W t (j+1) hsep Y hj
    omega
  have h := card_le_card hs
  rw [card_biUnion hd,card_sdiff_of_subset hH] at h
  have hcount : (∑ i∈range q,(f i).card)=
      ∑ i∈range q,C.card.choose (i+1)*(badDepth (exterior F W t) t (i+1)).card :=
    sum_congr rfl fun i _=>badRows_card F C W t (i+1) hsep
  rw [hcount] at h
  have hL : L.card=(C.card+W.card).choose t-W.card.choose t := by
    dsimp [L]
    rw [card_sdiff_of_subset (powersetCard_mono subset_union_right),card_powersetCard,
      card_powersetCard,card_union_of_disjoint hsep]
  rw [hL] at h
  have hh := card_le_card hH
  rw [hL] at hh
  change _+H.card≤_
  omega


/-- Singleton holes and exterior holes are distinct actual ordinary
upper rows. Hence their tariffs add, without double charging. -/
theorem upper_deficit_add_holes (F : Finset (Finset β)) (C W : Finset β) (t : ℕ)
    (hsep : Disjoint C W) :
    W.card.choose (t+1)-(exterior F W t).card+holes F C W t ≤
      (C.card+W.card).choose (t+1)-(upperLayer F C W t).card := by
  classical
  let X := W.powersetCard (t+1)
  let Y := (C∪W).powersetCard (t+1)
  let A := X.filter fun a=>a∈F
  let B := upperLayer F C W t
  let R (c : β) := (holeTail F W t c).image (insert c)
  let Z := C.biUnion R
  have hA : A⊆X := filter_subset _ _
  have hB : B⊆Y := filter_subset _ _
  have hX : X\A⊆Y\B := by
    intro x hx
    obtain ⟨hX,hnA⟩ := mem_sdiff.mp hx
    have hY : x∈Y := powersetCard_mono subset_union_right hX
    exact mem_sdiff.mpr ⟨hY,fun hb=>hnA (mem_filter.mpr ⟨hX,(mem_filter.mp hb).2⟩)⟩
  have htail (c T) (hc : c∈C) (hT : T∈holeTail F W t c) :
      c∉T := fun ha=>disjoint_left.mp hsep hc ((mem_powersetCard.mp (mem_filter.mp hT).1).1 ha)
  have hR (c : β) (hc : c∈C) : (R c).card=(holeTail F W t c).card := by
    apply card_image_of_injOn
    intro a ha b hb he
    have h := congrArg (fun S : Finset β => S.erase c) he
    simpa [htail c a hc ha,htail c b hc hb] using h
  have hmarks (c : β) (hc : c∈C) (U : Finset β) (hU : U∈R c) : U∩C={c} := by
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hU
    ext x
    simp only [mem_inter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨rfl|hx,hxC⟩
      · rfl
      · exact (disjoint_left.mp hsep hxC ((mem_powersetCard.mp (mem_filter.mp hT).1).1 hx)).elim
    · rintro rfl
      exact ⟨Or.inl rfl,hc⟩
  have hsepR : (↑C : Set β).PairwiseDisjoint R := by
    intro c hc d hd hne
    apply disjoint_left.mpr
    intro U hu hv
    have hh := (hmarks c hc U hu).symm.trans (hmarks d hd U hv)
    exact hne (singleton_inj.mp hh)
  have hZc : Z.card=holes F C W t := by
    dsimp [Z,holes]
    rw [card_biUnion hsepR]
    exact sum_congr rfl hR
  have hZ : Z⊆Y\B := by
    intro U hu
    obtain ⟨c,hc,h⟩ := mem_biUnion.mp hu
    obtain ⟨T,hT,rfl⟩ := mem_image.mp h
    obtain ⟨hT',hnF⟩ := mem_filter.mp hT
    obtain ⟨hTs,hTc⟩ := mem_powersetCard.mp hT'
    have hY : insert c T∈Y := mem_powersetCard.mpr
      ⟨insert_subset (mem_union_left _ hc) (hTs.trans subset_union_right),
        by rw [card_insert_of_notMem (htail c T hc hT),hTc]⟩
    exact mem_sdiff.mpr ⟨hY,fun h=>hnF (mem_filter.mp h).2⟩
  have hd : Disjoint (X\A) Z := by
    apply disjoint_left.mpr
    intro U hu hv
    obtain ⟨c,hc,hR'⟩ := mem_biUnion.mp hv
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hR'
    have hU := (mem_powersetCard.mp (mem_sdiff.mp hu).1).1
    exact disjoint_left.mp hsep hc (hU (mem_insert_self _ _))
  have h := card_le_card (union_subset hX hZ)
  rw [card_union_of_disjoint hd,card_sdiff_of_subset hA,card_sdiff_of_subset hB,hZc] at h
  have hXc : X.card=W.card.choose (t+1) := card_powersetCard _ _
  have hYc : Y.card=(C.card+W.card).choose (t+1) := by
    dsimp [Y]; rw [card_powersetCard,card_union_of_disjoint hsep]
  rw [hXc,hYc,←exterior_card F W t] at h
  exact h

/-- Same actual two-layer chord with a quantitative strict margin:
every missing singleton upper row is now charged on top of the
exterior deficit. The former fullness premise is replaced by an
explicit strict hole allowance. -/
theorem two_layer_deficit_book (F : Finset (Finset β)) (C W : Finset β) (z : β)
    (t q : ℕ) (hm : 3≤C.card) (ht : 1≤t) (hq : 1≤q) (_hqm : q<C.card)
    (hW : W.card=(C.card+1)*t) (room : (q+1)*(t+1)+(t-1)≤W.card)
    (hsep : Disjoint C W) (hzC : z∉C) (hzW : z∉W)
    (lim : MatchingBound F C.card)
    (hbudget : holes F C W t<((C.card-q)*t).choose t)
    (hcap : MatchingBound (exterior F W t) q) :
    W.card.choose (t+1)*(lowerLayer F C W z t).card+
      ((C.card+W.card).choose t-W.card.choose t)*holes F C W t ≤
    ((C.card+W.card).choose t-W.card.choose t)*
      ((C.card+W.card).choose (t+1)-(upperLayer F C W t).card) := by
  let S := (C.card+W.card).choose t-W.card.choose t
  let A := (exterior F W t).card
  let M := ∑ i∈range q,C.card.choose (i+1)*(badDepth (exterior F W t) t (i+1)).card
  let H := (lowerLayer F C W z t).card
  let D := W.card.choose (t+1)
  have hd := sampled_depth_tariff (exterior F W t) C.card t q (by omega) ht hq
    (by simpa using hW) (by simpa using room) (filter_subset _ _) hcap
  rw [Fintype.card_coe] at hd
  have hmss : M+H≤S := all_depth_deficit_small F C W z t q hW hsep hzC hzW lim hbudget
  have hu : D-A+holes F C W t≤(C.card+W.card).choose (t+1)-(upperLayer F C W t).card :=
    upper_deficit_add_holes F C W t hsep
  have hpay : S*A≤D*(S-H) := hd.trans (Nat.mul_le_mul_left _ (by omega))
  have hAc : A≤D := by
    dsimp [A,D]
    have h := card_le_card (show exterior F W t⊆layer W (t+1) from filter_subset _ _)
    rw [card_powersetCard,card_univ,Fintype.card_coe] at h
    exact h
  have hp : D*H≤S*(D-A) := by
    rw [Nat.mul_sub_left_distrib] at hpay ⊢
    have hDH := Nat.mul_le_mul_left D (show H≤S by omega)
    have hSA := Nat.mul_le_mul_left S hAc
    have hdS : D*S=S*D := Nat.mul_comm _ _
    omega
  change D*H+S*holes F C W t≤_
  calc
    _ ≤ S*(D-A)+S*holes F C W t := Nat.add_le_add_right hp _
    _ = S*(D-A+holes F C W t) := by ring
    _ ≤ _ := Nat.mul_le_mul_left S hu


/-- Shifted rank-two extremity check: k=4, r=2, one exterior retained
row, one lower row, and exactly two missing singleton-centre upper rows
at the unused largest centre. -/
def controlC : Finset (Fin 8) := {0,1,2}
def controlW : Finset (Fin 8) := {3,4,5,6}
def controlF : Finset (Finset (Fin 8)) :=
  {{0,1},{0,2},{1,2},{0,3},{0,4},{0,5},{0,6},{1,3},{1,4},{1,5},{1,6},
   {2,3},{2,4},{3,4},{0,7}}

/-- A forbidden four-matching would cover all eight vertices.
The distinguished edge uses 0; the edges covering 5 and 6 then
both require 1, contradicting disjointness. The finite controls
only enumerate individual rows, not matchings. -/
set_option maxRecDepth 10000 in
theorem control_matching : MatchingBound controlF 3 := by
  have hsize : ∀ e∈controlF,e.card=2 := by decide
  have h7 : ∀ e∈controlF,(7 : Fin 8)∈e→e={0,7} := by decide
  have h5 : ∀ e∈controlF,(5 : Fin 8)∈e→((0 : Fin 8)∈e∨(1 : Fin 8)∈e)∧(6 : Fin 8)∉e := by decide
  have h6 : ∀ e∈controlF,(6 : Fin 8)∈e→((0 : Fin 8)∈e∨(1 : Fin 8)∈e) := by decide
  intro M hM hp
  by_contra! h
  have hdis : (↑M : Set (Finset (Fin 8))).PairwiseDisjoint id :=
    fun a ha b hb hn => hp a ha b hb hn
  have hc : (M.biUnion id).card=2*M.card := by
    rw [card_biUnion hdis]
    simp only [id_eq]
    rw [sum_congr rfl (fun a ha=>hsize a (hM ha)),sum_const,nsmul_eq_mul,Nat.cast_id]
    ring
  have hall : M.biUnion id=(univ : Finset (Fin 8)) := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [hc,card_univ]
    change 8≤2*M.card
    omega
  obtain ⟨e7,he7,hmem7⟩ := mem_biUnion.mp (show (7 : Fin 8)∈M.biUnion id by rw [hall]; simp)
  obtain ⟨e5,he5,hmem5⟩ := mem_biUnion.mp (show (5 : Fin 8)∈M.biUnion id by rw [hall]; simp)
  obtain ⟨e6,he6,hmem6⟩ := mem_biUnion.mp (show (6 : Fin 8)∈M.biUnion id by rw [hall]; simp)
  have he7' := h7 e7 (hM he7) hmem7
  have hne57 : e5≠e7 := by intro he; rw [he,he7'] at hmem5; exact (show (5 : Fin 8)∉({0,7}:Finset _) by decide) hmem5
  have hne67 : e6≠e7 := by intro he; rw [he,he7'] at hmem6; exact (show (6 : Fin 8)∉({0,7}:Finset _) by decide) hmem6
  have hzero5 : (0 : Fin 8)∉e5 := fun hx =>
    disjoint_left.mp (hp e5 he5 e7 he7 hne57) hx (by rw [he7']; decide)
  have hzero6 : (0 : Fin 8)∉e6 := fun hx =>
    disjoint_left.mp (hp e6 he6 e7 he7 hne67) hx (by rw [he7']; decide)
  have hone5 := ((h5 e5 (hM he5) hmem5).1).resolve_left hzero5
  have hone6 := (h6 e6 (hM he6) hmem6).resolve_left hzero6
  have hne56 : e5≠e6 := fun he=>(h5 e5 (hM he5) hmem5).2 (he.symm ▸ hmem6)
  exact disjoint_left.mp (hp e5 he5 e6 he6 hne56) hone5 hone6

set_option maxRecDepth 10000 in
/-- The equality boundary is a real shifted family, not an arbitrary
abstract incidence pattern. The lower singleton {0} is retained and
its exterior tail avoids the retained row {3,4}. -/
theorem equality_budget_control :
    holes controlF controlC controlW 1=((controlC.card-1)*1).choose 1 ∧
    holes controlF controlC controlW 1=2 ∧
    MatchingBound controlF 3 ∧
    (∀ e∈controlF,∀ i j : Fin 8,i<j→j∈e→i∉e→insert i (e.erase j)∈controlF) ∧
    MatchingBound (exterior controlF controlW 1) 1 ∧
    ({0} : Finset (Fin 8))∈lowerLayer controlF controlC controlW 7 1 ∧
    (∅ : Finset controlW)∈badDepth (exterior controlF controlW 1) 1 1 := by
  refine ⟨by decide,by decide,control_matching,by decide,?_,by decide,?_⟩
  · intro M hM _
    have he : (exterior controlF controlW 1).card=1 := by decide
    exact (card_le_card hM).trans he.le
  · let e : Finset controlW := {⟨3,by decide⟩,⟨4,by decide⟩}
    have he : e∈exterior controlF controlW 1 := by decide
    classical
    exact mem_filter.mpr ⟨by simp,by decide,{e},singleton_subset_iff.mpr he,
      by simp,by simp,by simp⟩


end BookDeficit

#print axioms BookDeficit.reserve_holes
#print axioms BookDeficit.depth_charge
#print axioms BookDeficit.depth_missing_small
#print axioms BookDeficit.lift_layer_eq
#print axioms BookDeficit.lower_hits_small
#print axioms BookDeficit.all_depth_deficit_small
#print axioms BookDeficit.upper_deficit_add_holes
#print axioms BookDeficit.two_layer_deficit_book

#print axioms BookDeficit.control_matching
#print axioms BookDeficit.equality_budget_control
