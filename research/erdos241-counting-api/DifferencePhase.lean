import GreenLemma16

open Finset
namespace B3DifferencePhase

/-- The positive support of Green's exact difference histogram. -/
def positiveDiff (A : Finset ℤ) : Finset ℤ :=
  ((A ×ˢ A).image fun p => p.1-p.2).filter fun x => 0<x

theorem mem_positiveDiff {A : Finset ℤ} {d : ℤ} :
    d ∈ positiveDiff A ↔ 0<d ∧ ∃ x∈A, ∃ y∈A, x-y=d := by
  constructor
  · intro h
    rw [positiveDiff, mem_filter, mem_image] at h
    obtain ⟨⟨⟨x,y⟩,hxy,he⟩,hp⟩ := h
    rw [mem_product] at hxy
    exact ⟨hp,x,hxy.1,y,hxy.2,he⟩
  · rintro ⟨hp,x,hx,y,hy,he⟩
    rw [positiveDiff, mem_filter,mem_image]
    exact ⟨⟨(x,y),mem_product.mpr ⟨hx,hy⟩,he⟩,hp⟩

theorem positiveDiff_histogram {A : Finset ℤ} {d : ℤ} :
    d∈positiveDiff A ↔ 0<d ∧ 0<GreenB3.diffCount A d := by
  rw [mem_positiveDiff,GreenB3.diffCount,Finset.card_pos]
  constructor
  · rintro ⟨hp,x,hx,y,hy,he⟩
    exact ⟨hp,⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,he⟩⟩⟩
  · rintro ⟨hp,⟨⟨x,y⟩,hxy⟩⟩
    simp only [mem_filter,mem_product] at hxy
    exact ⟨hp,x,hxy.1.1,y,hxy.1.2,hxy.2⟩

/-- Nonempty endpoint-normalized set; D=0 allows exactly the singleton. -/
def Normalized (D : ℤ) (A : Finset ℤ) : Prop :=
  0∈A ∧ D∈A ∧ ∀ a∈A, 0≤a ∧ a≤D

def interior (D : ℤ) (A : Finset ℤ) : Finset ℤ :=
  A.filter fun a => 0<a ∧ a<D

def reflect (D : ℤ) (A : Finset ℤ) : Finset ℤ :=
  A.image fun a => D-a

/-- Candidate phases obtained from the two endpoint distances alone. -/
def candidate (D : ℤ) (P : Finset ℤ) : Finset ℤ :=
  P.filter fun d => 0<d ∧ d<D ∧ D-d∈P

/-- The actual decoder, with no searching over independent mirror choices. -/
def decode (D : ℤ) (P : Finset ℤ) (s : ℤ) : Finset ℤ :=
  {0,D} ∪ (candidate D P).filter (fun d => d=s ∨ |d-s|∈P)

theorem mem_interior {A : Finset ℤ} {D a : ℤ} :
    a∈interior D A ↔ a∈A ∧ 0<a ∧ a<D := by simp [interior]

theorem mem_reflect {A : Finset ℤ} {D a : ℤ} :
    a∈reflect D A ↔ D-a∈A := by
  rw [reflect,mem_image]
  constructor
  · rintro ⟨x,hx,he⟩
    have : D-a=x := by omega
    rwa [this]
  · intro h
    exact ⟨D-a,h,by omega⟩

theorem reflect_normalized {A : Finset ℤ} {D : ℤ} (hN:Normalized D A) :
    Normalized D (reflect D A) := by
  refine ⟨?_,?_,?_⟩
  · rw [mem_reflect]; simpa using hN.2.1
  · rw [mem_reflect]; simpa using hN.1
  · intro x hx
    rw [mem_reflect] at hx
    have h := hN.2.2 _ hx
    omega

theorem reflect_b3 {A : Finset ℤ} {D : ℤ} (hB:GreenB3.IsB3 A) :
    GreenB3.IsB3 (reflect D A) := by
  apply (GreenB3.isB3_iff_isB3Perm _).mpr
  intro a ha b hb c hc d hd e he f hf hsum
  simp only [mem_reflect] at ha hb hc hd he hf
  have h := hB.perm ha hb hc hd he hf (by omega)
  rcases h with h|h|h|h|h|h
  · exact Or.inl ⟨by omega,by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega⟩))))

theorem reflect_positiveDiff (A : Finset ℤ) (D : ℤ) :
    positiveDiff (reflect D A)=positiveDiff A := by
  ext d
  simp only [mem_positiveDiff,mem_reflect]
  constructor
  · rintro ⟨hp,x,hx,y,hy,he⟩
    exact ⟨hp,D-y,hy,D-x,hx,by omega⟩
  · rintro ⟨hp,x,hx,y,hy,he⟩
    refine ⟨hp,D-y,?_,D-x,?_,by omega⟩
    · rw [show D-(D-y)=y by omega]; exact hy
    · rw [show D-(D-x)=x by omega]; exact hx

/-- All internal marks between the actual ordered endpoints b<a. -/
def intervalInterior (A:Finset ℤ) (b a:ℤ) : Finset ℤ :=
  A.filter fun c=> b<c ∧ c<a

/-- Every sum of two positive difference labels landing at an actual
    positive difference is an actual internal endpoint chain. -/
theorem interval_candidate_iff {A:Finset ℤ} {a b d:ℤ}
    (hB:GreenB3.IsB3 A) (ha:a∈A) (hb:b∈A) :
    d∈candidate (a-b) (positiveDiff A) ↔
      d+b∈intervalInterior A b a ∨ a-d∈intervalInterior A b a := by
  constructor
  · intro hd
    simp only [candidate,mem_filter,mem_positiveDiff] at hd
    obtain ⟨⟨_,x,hx,y,hy,he⟩,hp,hq,_,u,hu,v,hv,hf⟩ := hd
    have hperm := hB.perm hx hu hb hy hv ha (by omega)
    have hab : b<a := by omega
    rcases hperm with h|h|h|h|h|h
    · omega
    · omega
    · omega
    · left
      rw [intervalInterior,mem_filter]
      have he : d+b=x := by omega
      exact ⟨by simpa [he] using hx,by omega,by omega⟩
    · right
      rw [intervalInterior,mem_filter]
      have he : a-d=u := by omega
      exact ⟨by simpa [he] using hu,by omega,by omega⟩
    · omega
  · intro hd
    simp only [intervalInterior,mem_filter] at hd
    simp only [candidate,mem_filter,mem_positiveDiff]
    rcases hd with ⟨hd,hp,hq⟩ | ⟨hd,hp,hq⟩
    · exact ⟨⟨by omega,d+b,hd,b,hb,by omega⟩,by omega,by omega,
        by omega,a,ha,d+b,hd,by omega⟩
    · exact ⟨⟨by omega,a,ha,a-d,hd,by omega⟩,by omega,by omega,
        by omega,a-d,hd,b,hb,by omega⟩

/-- Endpoint complement pairing is the actual-interval theorem at 0,D. -/
theorem candidate_iff {A : Finset ℤ} {D d : ℤ}
    (hN:Normalized D A) (hB:GreenB3.IsB3 A) :
    d∈candidate D (positiveDiff A) ↔
      d∈interior D A ∨ D-d∈interior D A := by
  simpa [intervalInterior,interior] using
    (interval_candidate_iff (d:=d) hB hN.2.1 hN.1)

theorem interval_candidate_images {A:Finset ℤ} {a b:ℤ}
    (hB:GreenB3.IsB3 A) (ha:a∈A) (hb:b∈A) :
    candidate (a-b) (positiveDiff A)=
      (intervalInterior A b a).image (fun c=>c-b) ∪
      (intervalInterior A b a).image (fun c=>a-c) := by
  ext d
  rw [interval_candidate_iff hB ha hb,mem_union,mem_image,mem_image]
  constructor
  · rintro (h|h)
    · exact Or.inl ⟨d+b,h,by omega⟩
    · exact Or.inr ⟨a-d,h,by omega⟩
  · rintro (⟨c,hc,he⟩|⟨c,hc,he⟩)
    · left
      have h : d+b=c := by omega
      rwa [h]
    · right
      have h : a-d=c := by omega
      rwa [h]

/-- The two reflected phase blocks are disjoint: even a midpoint
    would give a forbidden B₂ equality, padded by the seed b. -/
theorem interval_images_disjoint {A:Finset ℤ} {a b:ℤ}
    (hB:GreenB3.IsB3 A) (ha:a∈A) (hb:b∈A) :
    Disjoint ((intervalInterior A b a).image (fun c=>c-b))
      ((intervalInterior A b a).image (fun c=>a-c)) := by
  rw [Finset.disjoint_left]
  intro d hd he
  rw [mem_image] at hd he
  obtain ⟨x,hx,heq⟩ := hd
  obtain ⟨y,hy,heq'⟩ := he
  simp only [intervalInterior,mem_filter] at hx hy
  have h := hB.perm hx.1 hy.1 hb ha hb hb (by omega)
  rcases h with h|h|h|h|h|h <;> omega

/-- Recover the exact rank gap of every actual difference from the
    unlabeled positive histogram. -/
theorem interval_rank_recovery {A:Finset ℤ} {a b:ℤ}
    (hB:GreenB3.IsB3 A) (ha:a∈A) (hb:b∈A) :
    (candidate (a-b) (positiveDiff A)).card=2*(intervalInterior A b a).card := by
  rw [interval_candidate_images hB ha hb,card_union_of_disjoint (interval_images_disjoint hB ha hb),
    card_image_of_injective _ (fun x y h=>by omega),
    card_image_of_injective _ (fun x y h=>by omega)]
  omega

/-- Actual ordered endpoints of a positive difference. -/
def positivePairs (A:Finset ℤ) : Finset (ℤ×ℤ) :=
  (A×ˢA).filter fun p=>p.2<p.1

theorem positiveDiff_image (A:Finset ℤ) :
    positiveDiff A=(positivePairs A).image (fun p=>p.1-p.2) := by
  ext d
  rw [mem_positiveDiff,mem_image]
  constructor
  · rintro ⟨hp,x,hx,y,hy,he⟩
    refine ⟨(x,y),?_ ,he⟩
    simp [positivePairs,hx,hy,show y<x by omega]
  · rintro ⟨⟨x,y⟩,h,he⟩
    simp only [positivePairs,mem_filter,mem_product] at h
    exact ⟨by omega,x,h.1.1,y,h.1.2,he⟩

theorem positivePairs_inj {A:Finset ℤ} (hB:GreenB3.IsB3 A) :
    Set.InjOn (fun p:ℤ×ℤ=>p.1-p.2) ↑(positivePairs A) := by
  intro p hp q hq he
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [mem_coe,positivePairs,mem_filter,mem_product] at hp hq
  change x-y=u-v at he
  have h := hB.perm hp.1.1 hq.1.2 hp.1.1 hq.1.1 hp.1.2 hp.1.1 (by omega)
  have hx : x=u := by rcases h with h|h|h|h|h|h <;> omega
  have hy : y=v := by omega
  exact Prod.ext hx hy

/-- Increasing triples, recorded as endpoints and a middle mark. -/
def rankTriples (A:Finset ℤ) : Finset ((ℤ×ℤ)×ℤ) :=
  ((A×ˢA)×ˢA).filter fun p=>p.1.2<p.2 ∧ p.2<p.1.1

theorem rankTriples_fibers (A:Finset ℤ) :
    (rankTriples A).card=
      ∑ p∈positivePairs A,(intervalInterior A p.2 p.1).card := by
  have hmaps : Set.MapsTo (fun p: (ℤ×ℤ)×ℤ=>p.1) ↑(rankTriples A) ↑(positivePairs A) := by
    intro p hp
    simp only [mem_coe,rankTriples,positivePairs,mem_filter,mem_product] at hp ⊢
    exact ⟨hp.1.1,by omega⟩
  rw [card_eq_sum_card_fiberwise hmaps]
  apply sum_congr rfl
  intro p hp
  rcases p with ⟨a,b⟩
  simp only [positivePairs,mem_filter,mem_product] at hp
  refine card_nbij' (fun q=>q.2) (fun c=>((a,b),c)) ?_ ?_ ?_ ?_
  · intro q hq
    rcases q with ⟨⟨x,y⟩,c⟩
    simp only [mem_coe,rankTriples,intervalInterior,mem_filter,mem_product,Prod.mk.injEq] at hq ⊢
    obtain ⟨⟨⟨⟨hx,hy⟩,hc⟩,h1,h2⟩,rfl,rfl⟩ := hq
    exact ⟨hc,h1,h2⟩
  · intro c hc
    simp only [mem_coe,rankTriples,intervalInterior,mem_filter,mem_product] at hc ⊢
    exact ⟨⟨⟨hp.1,hc.1⟩,hc.2⟩,trivial⟩
  · intro q hq
    rcases q with ⟨⟨x,y⟩,c⟩
    simp only [mem_coe,rankTriples,mem_filter,mem_product,Prod.mk.injEq] at hq
    obtain ⟨_,rfl,rfl⟩ := hq
    rfl
  · intro c _
    rfl

/-- Each increasing triple is exactly one three-element subset. -/
theorem rankTriples_choose (A:Finset ℤ) :
    (rankTriples A).card=A.card.choose 3 := by
  let g : (ℤ×ℤ)×ℤ → Finset ℤ := fun p=>{p.1.2,p.2,p.1.1}
  have hinj : Set.InjOn g ↑(rankTriples A) := by
    intro p hp q hq he
    rcases p with ⟨⟨a,b⟩,c⟩
    rcases q with ⟨⟨x,y⟩,z⟩
    simp only [mem_coe,rankTriples,mem_filter,mem_product] at hp hq
    change ({b,c,a}:Finset ℤ)={y,z,x} at he
    have hb : b∈({y,z,x}:Finset ℤ) := by rw [←he]; simp
    have ha : a∈({y,z,x}:Finset ℤ) := by rw [←he]; simp
    have hc : c∈({y,z,x}:Finset ℤ) := by rw [←he]; simp
    have hy : y∈({b,c,a}:Finset ℤ) := by rw [he]; simp
    have hx : x∈({b,c,a}:Finset ℤ) := by rw [he]; simp
    simp only [mem_insert,mem_singleton] at hb ha hc hy hx
    have hab : a=x := by omega
    have hbb : b=y := by omega
    have hcc : c=z := by omega
    exact Prod.ext (Prod.ext hab hbb) hcc
  have himage : (rankTriples A).image g=A.powersetCard 3 := by
    ext S
    rw [mem_image,mem_powersetCard]
    constructor
    · rintro ⟨⟨⟨a,b⟩,c⟩,hp,rfl⟩
      simp only [rankTriples,mem_filter,mem_product] at hp
      refine ⟨?_,?_⟩
      · intro x hx
        simp only [g,mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl|rfl
        · exact hp.1.1.2
        · exact hp.1.2
        · exact hp.1.1.1
      · change ({b,c,a}:Finset ℤ).card=3
        apply card_eq_three.mpr
        exact ⟨b,c,a,by omega,by omega,by omega,rfl⟩
    · rintro ⟨hsub,hcard⟩
      obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hcard
      have hx : x∈A := hsub (by simp)
      have hy : y∈A := hsub (by simp)
      have hz : z∈A := hsub (by simp)
      have mk (l m u:ℤ) (hl:l∈A) (hm:m∈A) (hu:u∈A) (h1:l<m) (h2:m<u)
          (he:({l,m,u}:Finset ℤ)={x,y,z}) :
          ∃ p∈rankTriples A, g p={x,y,z} := by
        exact ⟨((u,l),m),mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hu,hl⟩,hm⟩,h1,h2⟩,he⟩
      by_cases hxy':x<y
      · by_cases hyz':y<z
        · exact mk x y z hx hy hz (by omega) (by omega) rfl
        · by_cases hxz':x<z
          · apply mk x z y hx hz hy (by omega) (by omega)
            ext t; simp only [mem_insert,mem_singleton]; tauto
          · apply mk z x y hz hx hy (by omega) (by omega)
            ext t; simp only [mem_insert,mem_singleton]; tauto
      · by_cases hxz':x<z
        · apply mk y x z hy hx hz (by omega) (by omega)
          ext t; simp only [mem_insert,mem_singleton]; tauto
        · by_cases hyz':y<z
          · apply mk y z x hy hz hx (by omega) (by omega)
            ext t; simp only [mem_insert,mem_singleton]; tauto
          · apply mk z y x hz hy hx (by omega) (by omega)
            ext t; simp only [mem_insert,mem_singleton]; tauto
  rw [←card_powersetCard,←himage,card_image_of_injOn hinj]

/-- Summed exact ordered additive-triple count of the positive support.
    This is a zero-shift identity; it is not an asymptotic energy estimate. -/
theorem positiveDiff_ordered_triples {A:Finset ℤ} (hB:GreenB3.IsB3 A) :
    (∑ d∈positiveDiff A,(candidate d (positiveDiff A)).card)=2*A.card.choose 3 := by
  -- Regroup by the unique actual endpoint pair; then by its internal rank.
  rw [positiveDiff_image,Finset.sum_image (positivePairs_inj hB)]
  calc
    _ = ∑ p∈positivePairs A, 2*(intervalInterior A p.2 p.1).card := by
      apply sum_congr rfl
      intro p hp
      simp only [positivePairs,mem_filter,mem_product] at hp
      rw [← positiveDiff_image]
      exact interval_rank_recovery hB hp.1.1 hp.1.2
    _ = 2*(rankTriples A).card := by rw [← mul_sum,rankTriples_fibers]
    _ = _ := by rw [rankTriples_choose]

/-- A mark and a reflected interior mark cannot coexist, even as a
    difference shadow. This excludes the mixed-phase glide. -/
theorem cross_no_signed {A : Finset ℤ} {D a b : ℤ}
    (hN:Normalized D A) (hB:GreenB3.IsB3 A)
    (ha:a∈interior D A) (hb:b∈interior D A) :
    ¬ ∃ x∈A, ∃ y∈A, x-y=a+b-D := by
  intro H
  obtain ⟨x,hx,y,hy,he⟩ := H
  rw [mem_interior] at ha hb
  have h := hB.perm ha.1 hb.1 hy hN.2.1 hx hN.1 (by omega)
  rcases h with h|h|h|h|h|h <;> omega

theorem cross_forbidden {A : Finset ℤ} {D a b : ℤ}
    (hN:Normalized D A) (hB:GreenB3.IsB3 A)
    (ha:a∈interior D A) (hb:b∈interior D A) :
    a≠D-b ∧ |(D-b)-a|∉positiveDiff A := by
  have h := cross_no_signed hN hB ha hb
  constructor
  · intro he
    exact h ⟨0,hN.1,0,hN.1,by omega⟩
  · intro hd
    rw [mem_positiveDiff] at hd
    obtain ⟨_,x,hx,y,hy,he⟩ := hd
    by_cases q : 0≤(D-b)-a
    · rw [abs_of_nonneg q] at he
      exact h ⟨y,hy,x,hx,by omega⟩
    · rw [abs_of_neg (lt_of_not_ge q)] at he
      exact h ⟨x,hx,y,hy,by omega⟩

theorem same_side {A : Finset ℤ} {a b : ℤ} (ha:a∈A) (hb:b∈A) (hne:a≠b) :
    |a-b|∈positiveDiff A := by
  rw [mem_positiveDiff]
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · rw [abs_of_neg (by omega)]
    exact ⟨by omega,b,hb,a,ha,by omega⟩
  · rw [abs_of_pos (by omega)]
    exact ⟨by omega,a,ha,b,hb,rfl⟩

/-- A single interior seed recovers its actual orientation from the
    exact histogram support, without independent phase choices. -/
theorem decode_eq {A : Finset ℤ} {D s : ℤ}
    (hN:Normalized D A) (hB:GreenB3.IsB3 A) (hs:s∈interior D A) :
    decode D (positiveDiff A) s=A := by
  ext d
  simp only [decode,mem_union,mem_insert,mem_singleton,mem_filter]
  constructor
  · rintro (h|⟨hd,hcompat⟩)
    · rcases h with rfl|rfl
      · exact hN.1
      · exact hN.2.1
    · rcases (candidate_iff hN hB).mp hd with ha|hb
      · exact (mem_interior.mp ha).1
      · have hh := cross_forbidden hN hB hs hb
        have hh' : D-(D-d)=d := by omega
        rw [hh'] at hh
        rcases hcompat with he|he
        · exact False.elim (hh.1 he.symm)
        · exact False.elim (hh.2 he)
  · intro hd
    by_cases hzero:d=0
    · exact Or.inl (Or.inl hzero)
    by_cases hD:d=D
    · exact Or.inl (Or.inr hD)
    have hbnd := hN.2.2 d hd
    have hdi : d∈interior D A := mem_interior.mpr ⟨hd,by omega,by omega⟩
    refine Or.inr ⟨(candidate_iff hN hB).mpr (Or.inl hdi),?_⟩
    by_cases h : d=s
    · exact Or.inl h
    · exact Or.inr (same_side hd (mem_interior.mp hs).1 h)

theorem decode_any {A : Finset ℤ} {D s : ℤ}
    (hN:Normalized D A) (hB:GreenB3.IsB3 A) (hs:s∈candidate D (positiveDiff A)) :
    decode D (positiveDiff A) s=A ∨ decode D (positiveDiff A) s=reflect D A := by
  rcases (candidate_iff hN hB).mp hs with hs|hs
  · exact Or.inl (decode_eq hN hB hs)
  · right
    have hr : s∈interior D (reflect D A) := by
      rw [mem_interior,mem_reflect]
      rw [mem_interior] at hs
      exact ⟨hs.1,by omega,by omega⟩
    have h := decode_eq (reflect_normalized hN) (reflect_b3 hB) hr
    rwa [reflect_positiveDiff] at h

theorem normalized_no_interior {A : Finset ℤ} {D : ℤ}
    (hN:Normalized D A) (hI:¬(interior D A).Nonempty) :
    A={0,D} := by
  ext x
  simp only [mem_insert,mem_singleton]
  constructor
  · intro hx
    have hb := hN.2.2 x hx
    by_contra h
    apply hI
    refine ⟨x,mem_interior.mpr ⟨hx,?_,?_⟩⟩ <;> omega
  · rintro (rfl|rfl)
    · exact hN.1
    · exact hN.2.1

/-- Exact phase uniqueness includes the two-endpoint and singleton cases. -/
theorem normalized_unique {A B : Finset ℤ} {D : ℤ}
    (hA:Normalized D A) (hB:Normalized D B)
    (ha:GreenB3.IsB3 A) (hb:GreenB3.IsB3 B)
    (hP:positiveDiff A=positiveDiff B) :
    B=A ∨ B=reflect D A := by
  by_cases hI:(interior D B).Nonempty
  · obtain ⟨s,hs⟩ := hI
    have hc : s∈candidate D (positiveDiff A) := by
      rw [hP]
      exact (candidate_iff hB hb).mpr (Or.inl hs)
    have hd := decode_any hA ha hc
    rw [hP,decode_eq hB hb hs] at hd
    exact hd
  · have hBend := normalized_no_interior hB hI
    have hAI : ¬(interior D A).Nonempty := by
      rintro ⟨s,hs⟩
      have hc := (candidate_iff hA ha).mpr (Or.inl hs)
      rw [hP] at hc
      rcases (candidate_iff hB hb).mp hc with h|h
      · exact hI ⟨s,h⟩
      · exact hI ⟨D-s,h⟩
    exact Or.inl (hBend.trans (normalized_no_interior hA hAI).symm)

/-- The diameter itself is determined by the nonempty positive shadow. -/
theorem normalized_support_diameter {A B : Finset ℤ} {D E : ℤ}
    (hA:Normalized D A) (hB:Normalized E B)
    (hP:positiveDiff A=positiveDiff B) : D=E := by
  have hD := (hA.2.2 D hA.2.1).1
  have hE := (hB.2.2 E hB.2.1).1
  have bound {C:Finset ℤ} {K t:ℤ} (hN:Normalized K C) (ht:t∈positiveDiff C) :
      t≤K := by
    obtain ⟨_,x,hx,y,hy,he⟩ := mem_positiveDiff.mp ht
    have hx' := hN.2.2 x hx
    have hy' := hN.2.2 y hy
    omega
  apply le_antisymm
  · by_cases hh:0<D
    · have ht : D∈positiveDiff A := mem_positiveDiff.mpr ⟨hh,D,hA.2.1,0,hA.1,by omega⟩
      rw [hP] at ht
      exact bound hB ht
    · omega
  · by_cases hh:0<E
    · have ht : E∈positiveDiff B := mem_positiveDiff.mpr ⟨hh,E,hB.2.1,0,hB.1,by omega⟩
      rw [←hP] at ht
      exact bound hA ht
    · omega

/-- Full exact-histogram consumer, allowing unequal claimed diameters. -/
theorem histogram_unique {A B : Finset ℤ} {D E : ℤ}
    (hA:Normalized D A) (hB:Normalized E B)
    (ha:GreenB3.IsB3 A) (hb:GreenB3.IsB3 B)
    (hHist:∀ d:ℤ, 0<d → (0<GreenB3.diffCount A d ↔ 0<GreenB3.diffCount B d)) :
    D=E ∧ (B=A ∨ B=reflect D A) := by
  have hP : positiveDiff A=positiveDiff B := by
    ext d
    simp only [positiveDiff_histogram]
    constructor
    · rintro ⟨hp,h⟩
      exact ⟨hp,(hHist d hp).mp h⟩
    · rintro ⟨hp,h⟩
      exact ⟨hp,(hHist d hp).mpr h⟩
  have he := normalized_support_diameter hA hB hP
  subst E
  exact ⟨rfl,normalized_unique hA hB ha hb hP⟩

/-- Exact recognizer for a proposed positive histogram with a seed.
    All candidate seeds succeed when a B₃ realization exists. -/
def Realizes (D:ℤ) (P A:Finset ℤ) : Prop :=
  Normalized D A ∧ GreenB3.IsB3 A ∧ positiveDiff A=P

theorem decoder_realizability {D s:ℤ} {P:Finset ℤ} (hs:s∈candidate D P) :
    (∃ A, Realizes D P A) ↔ Realizes D P (decode D P s) := by
  constructor
  · rintro ⟨A,hN,hB,hP⟩
    have hs' : s∈candidate D (positiveDiff A) := by rwa [hP]
    have hd := decode_any hN hB hs'
    rw [hP] at hd
    rcases hd with he|he
    · rw [he]
      exact ⟨hN,hB,hP⟩
    · rw [he]
      exact ⟨reflect_normalized hN,reflect_b3 hB,(reflect_positiveDiff A D).trans hP⟩
  · intro h
    exact ⟨_,h⟩

theorem empty_candidate_realizability {D:ℤ} {P:Finset ℤ}
    (hC:candidate D P=∅) :
    (∃ A, Realizes D P A) ↔ Realizes D P {0,D} := by
  constructor
  · rintro ⟨A,hN,hB,hP⟩
    have hI : ¬(interior D A).Nonempty := by
      rintro ⟨s,hs⟩
      have h := (candidate_iff hN hB).mpr (Or.inl hs)
      rw [hP,hC] at h
      simp at h
    have he := normalized_no_interior hN hI
    rw [← he]
    exact ⟨hN,hB,hP⟩
  · intro h
    exact ⟨_,h⟩

/-- Common translation preserves the positive difference histogram support. -/
def translate (t:ℤ) (A:Finset ℤ) : Finset ℤ := A.image fun a=>a+t

theorem mem_translate {A:Finset ℤ} {t a:ℤ} :
    a∈translate t A ↔ a-t∈A := by
  rw [translate,mem_image]
  constructor
  · rintro ⟨x,hx,he⟩
    have : a-t=x := by omega
    rwa [this]
  · intro h
    exact ⟨a-t,h,by omega⟩

theorem translate_positiveDiff (A:Finset ℤ) (t:ℤ) :
    positiveDiff (translate t A)=positiveDiff A := by
  ext d
  simp only [mem_positiveDiff,mem_translate]
  constructor
  · rintro ⟨hp,x,hx,y,hy,he⟩
    exact ⟨hp,x-t,hx,y-t,hy,by omega⟩
  · rintro ⟨hp,x,hx,y,hy,he⟩
    refine ⟨hp,x+t,?_,y+t,?_,by omega⟩
    · rw [show x+t-t=x by omega]; exact hx
    · rw [show y+t-t=y by omega]; exact hy

theorem translate_b3 {A:Finset ℤ} (t:ℤ) (hB:GreenB3.IsB3 A) :
    GreenB3.IsB3 (translate t A) := by
  apply (GreenB3.isB3_iff_isB3Perm _).mpr
  intro a ha b hb c hc d hd e he f hf hsum
  simp only [mem_translate] at ha hb hc hd he hf
  have h := hB.perm ha hb hc hd he hf (by omega)
  rcases h with h|h|h|h|h|h
  · exact Or.inl ⟨by omega,by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega⟩))))

/-- Use actual min/max to remove a common translation; no external
    origin or diameter label remains. -/
def normalize (A:Finset ℤ) (hA:A.Nonempty) : Finset ℤ :=
  translate (-(A.min' hA)) A

def span (A:Finset ℤ) (hA:A.Nonempty) : ℤ := A.max' hA-A.min' hA

theorem normalize_normalized (A:Finset ℤ) (hA:A.Nonempty) :
    Normalized (span A hA) (normalize A hA) := by
  unfold Normalized normalize span
  refine ⟨?_,?_,?_⟩
  · rw [mem_translate]
    have hm := min'_mem A hA
    convert hm using 1; ring
  · rw [mem_translate]
    have hm := max'_mem A hA
    convert hm using 1; ring
  · intro x hx
    rw [mem_translate] at hx
    have hmin := min'_le A _ hx
    have hmax := le_max' A _ hx
    omega

/-- The full exact positive-histogram quotient is precisely common
    translation and global reflection for nonempty B₃ sets. -/
theorem translation_reflection_unique {A B:Finset ℤ}
    (hA:A.Nonempty) (hB:B.Nonempty)
    (ha:GreenB3.IsB3 A) (hb:GreenB3.IsB3 B)
    (hP:positiveDiff A=positiveDiff B) :
    (∃ t, B=translate t A) ∨ (∃ t, B=reflect t A) := by
  let a := A.min' hA
  let b := B.min' hB
  let D := span A hA
  have hnA := normalize_normalized A hA
  have hnB := normalize_normalized B hB
  have hba : GreenB3.IsB3 (normalize A hA) := translate_b3 _ ha
  have hbb : GreenB3.IsB3 (normalize B hB) := translate_b3 _ hb
  have hpn : positiveDiff (normalize A hA)=positiveDiff (normalize B hB) := by
    unfold normalize
    rw [translate_positiveDiff,translate_positiveDiff,hP]
  have hD := normalized_support_diameter hnA hnB hpn
  rw [← hD] at hnB
  have hd := normalized_unique hnA hnB hba hbb hpn
  have memA (x:ℤ) : x∈normalize A hA ↔ x+a∈A := by
    unfold normalize a
    rw [mem_translate,show x-(-A.min' hA)=x+A.min' hA by omega]
  have memB (x:ℤ) : x∈normalize B hB ↔ x+b∈B := by
    unfold normalize b
    rw [mem_translate,show x-(-B.min' hB)=x+B.min' hB by omega]
  rcases hd with hd|hd
  · left
    refine ⟨b-a,?_⟩
    ext x
    have hx := memB (x-b)
    rw [hd,memA,show x-b+b=x by omega] at hx
    rw [mem_translate,show x-(b-a)=x-b+a by ring]
    exact hx.symm
  · right
    refine ⟨a+b+D,?_⟩
    ext x
    have hx := memB (x-b)
    rw [hd,mem_reflect,memA,show x-b+b=x by omega] at hx
    rw [mem_reflect,show a+b+D-x=span A hA-(x-b)+a by unfold D; ring]
    exact hx.symm

/-- The claimed quotient directions really preserve the histogram. -/
theorem orbit_histogram_iff {A B:Finset ℤ}
    (hA:A.Nonempty) (hB:B.Nonempty)
    (ha:GreenB3.IsB3 A) (hb:GreenB3.IsB3 B) :
    positiveDiff A=positiveDiff B ↔
    (∃ t, B=translate t A) ∨ (∃ t, B=reflect t A) := by
  constructor
  · exact translation_reflection_unique hA hB ha hb
  · rintro (⟨t,rfl⟩|⟨t,rfl⟩)
    · exact (translate_positiveDiff A t).symm
    · exact (reflect_positiveDiff A t).symm

/-- The empty support alone cannot distinguish an empty set from a
    singleton. The normalized theorem explicitly requires endpoints. -/
theorem empty_singleton_control :
    positiveDiff (∅:Finset ℤ)=positiveDiff ({0}:Finset ℤ) ∧
    (∅:Finset ℤ)≠{0} := by decide +kernel

theorem singleton_boundary {A:Finset ℤ} (hN:Normalized 0 A) : A={0} := by
  have hI : ¬(interior 0 A).Nonempty := by
    rintro ⟨a,ha⟩
    rw [mem_interior] at ha
    omega
  simpa using normalized_no_interior hN hI

/-- Bloom's classical six-mark homometric Golomb-ruler counterexample
    to Piccard's claim. The B₃ hypothesis is not replaceable by B₂. -/
def bloomA : Finset ℤ := {0,1,4,10,12,17}
def bloomB : Finset ℤ := {0,1,8,11,13,17}

theorem bloom_same_support :
    positiveDiff bloomA=positiveDiff bloomB ∧
    bloomA≠bloomB ∧ bloomA≠reflect 17 bloomB := by decide +kernel

theorem bloom_unique_positive_differences :
    (positiveDiff bloomA).filter (fun d=>GreenB3.diffCount bloomA d≠1)=∅ ∧
    (positiveDiff bloomB).filter (fun d=>GreenB3.diffCount bloomB d≠1)=∅ := by decide +kernel

theorem bloom_not_b3 : ¬GreenB3.IsB3 bloomA ∧ ¬GreenB3.IsB3 bloomB := by
  constructor
  · intro h
    have hp := h.perm (show (0:ℤ)∈bloomA by decide) (show (0:ℤ)∈bloomA by decide)
      (show (12:ℤ)∈bloomA by decide) (show (1:ℤ)∈bloomA by decide)
      (show (1:ℤ)∈bloomA by decide) (show (10:ℤ)∈bloomA by decide) (by norm_num)
    omega
  · intro h
    have hp := h.perm (show (0:ℤ)∈bloomB by decide) (show (0:ℤ)∈bloomB by decide)
      (show (13:ℤ)∈bloomB by decide) (show (1:ℤ)∈bloomB by decide)
      (show (1:ℤ)∈bloomB by decide) (show (11:ℤ)∈bloomB by decide) (by norm_num)
    omega

end B3DifferencePhase

#print axioms B3DifferencePhase.positiveDiff_histogram
#print axioms B3DifferencePhase.interval_candidate_iff
#print axioms B3DifferencePhase.interval_candidate_images
#print axioms B3DifferencePhase.interval_images_disjoint
#print axioms B3DifferencePhase.interval_rank_recovery
#print axioms B3DifferencePhase.positivePairs_inj
#print axioms B3DifferencePhase.rankTriples_fibers
#print axioms B3DifferencePhase.rankTriples_choose
#print axioms B3DifferencePhase.positiveDiff_ordered_triples
#print axioms B3DifferencePhase.candidate_iff
#print axioms B3DifferencePhase.cross_no_signed
#print axioms B3DifferencePhase.cross_forbidden
#print axioms B3DifferencePhase.decode_eq
#print axioms B3DifferencePhase.decode_any
#print axioms B3DifferencePhase.normalized_unique
#print axioms B3DifferencePhase.normalized_support_diameter
#print axioms B3DifferencePhase.histogram_unique
#print axioms B3DifferencePhase.decoder_realizability
#print axioms B3DifferencePhase.empty_candidate_realizability
#print axioms B3DifferencePhase.translate_positiveDiff
#print axioms B3DifferencePhase.translate_b3
#print axioms B3DifferencePhase.normalize_normalized
#print axioms B3DifferencePhase.translation_reflection_unique
#print axioms B3DifferencePhase.orbit_histogram_iff
#print axioms B3DifferencePhase.empty_singleton_control
#print axioms B3DifferencePhase.singleton_boundary
#print axioms B3DifferencePhase.bloom_same_support
#print axioms B3DifferencePhase.bloom_unique_positive_differences
#print axioms B3DifferencePhase.bloom_not_b3
