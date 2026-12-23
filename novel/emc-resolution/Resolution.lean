import Spares
import EMC

/-!
Transport wispiANt's all-rank matching theorem (lean-proofs, 028de0c3,
erdos-matching-three/EMC.lean) to the actual finite ground sets of TwoSpares.
The imported proof supplies the extremal inequality and classification.
-/

open Finset
namespace TwoSpares
variable {α : Type*} [DecidableEq α]

/-- A full two-star, with centres in the given ground set. -/
def IsTwoStar (S : Finset α) (r : ℕ) (F : Finset (Finset α)) : Prop :=
  ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ F = (S.powersetCard r).filter (fun X => p ∈ X ∨ q ∈ X)

/-- Exact size and all equality cases, including the change of extremizer at 3r. -/
theorem classification (S : Finset α) (F : Finset (Finset α)) {r : ℕ}
    (hr : 1 ≤ r) (hu : F ⊆ S.powersetCard r) (hf : NoThree F) :
    F.card ≤ EMC.extremalSize S.card r ∧
    (F.card = EMC.extremalSize S.card r ↔
      if S.card < 3*r then F = S.powersetCard r
      else if S.card = 3*r then ∃ p ∈ S, F = (S.powersetCard r).filter (fun X => p ∉ X)
      else IsTwoStar S r F) := by
  let e := Fintype.equivFinOfCardEq (α := ↥S) (Fintype.card_coe S)
  let f := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  let L := (univ : Finset (Fin S.card)).powersetCard r
  let H := L.filter (fun X => X.map f ∈ F)
  have inside (i : Fin S.card) : f i ∈ S := (e.symm i).property
  have onto (p : α) (hp : p ∈ S) : ∃ i, f i = p :=
    ⟨e ⟨p,hp⟩,congrArg Subtype.val (e.symm_apply_apply ⟨p,hp⟩)⟩
  have image : L.image (fun X => X.map f) = S.powersetCard r := by
    apply eq_of_subset_of_card_le
    · intro Y hy
      obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
      refine mem_powersetCard.mpr ⟨?_,by rw [card_map,(mem_powersetCard.mp hx).2]⟩
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_map.mp hz
      exact inside i
    · rw [card_image_of_injective _ (map_injective f)]
      simp [L]
  have full : H.image (fun X => X.map f) = F := by
    ext Y
    constructor
    · intro hy
      obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
    · intro hy
      have hz := hu hy
      rw [← image] at hz
      obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨X,mem_filter.mpr ⟨hx,hy⟩,rfl⟩
  have size : H.card = F.card := by
    rw [← full,card_image_of_injective _ (map_injective f)]
  have free : EMC.NoThree H := by
    rintro ⟨X,hx,Y,hy,Z,hz,a,b,c⟩
    exact hf _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 _ (mem_filter.mp hz).2
      ((disjoint_map f).mpr a) ((disjoint_map f).mpr b) ((disjoint_map f).mpr c)
  have test (P : Finset α → Prop) [DecidablePred P] :
      H = L.filter (fun X => P (X.map f)) ↔ F = (S.powersetCard r).filter P := by
    constructor
    · intro h
      rw [← full,h,← image]
      ext Y
      simp only [mem_image,mem_filter]
      constructor
      · rintro ⟨X,⟨hx,hp⟩,rfl⟩
        exact ⟨⟨X,hx,rfl⟩,hp⟩
      · rintro ⟨⟨X,hx,rfl⟩,hp⟩
        exact ⟨X,⟨hx,hp⟩,rfl⟩
    · intro h
      ext X
      simp only [H,mem_filter,h]
      exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,by rw [← image]; exact mem_image_of_mem _ a.1,a.2⟩⟩
  have one (i) : H = L.filter (fun X => i ∉ X) ↔
      F = (S.powersetCard r).filter (fun X => f i ∉ X) := by
    simpa only [mem_map'] using test (fun X => f i ∉ X)
  have two (i j) : H = L.filter (fun X => i ∈ X ∨ j ∈ X) ↔
      F = (S.powersetCard r).filter (fun X => f i ∈ X ∨ f j ∈ X) := by
    simpa only [mem_map'] using test (fun X => f i ∈ X ∨ f j ∈ X)
  have res := EMC.sharp hr (fun _ hx => (mem_powersetCard.mp (mem_filter.mp hx).1).2) free
  rw [size] at res
  refine ⟨res.1,res.2.trans ?_⟩
  unfold EMC.ExtremalForm
  split_ifs
  · simpa only [filter_true] using test (fun _ => True)
  · constructor
    · rintro ⟨i,h⟩
      exact ⟨f i,inside i,(one i).mp h⟩
    · rintro ⟨p,hp,h⟩
      obtain ⟨i,rfl⟩ := onto p hp
      exact ⟨i,(one i).mpr h⟩
  · constructor
    · rintro ⟨i,j,hij,h⟩
      exact ⟨f i,inside i,f j,inside j,f.injective.ne hij,(two i j).mp h⟩
    · rintro ⟨p,hp,q,hq,hpq,h⟩
      obtain ⟨i,rfl⟩ := onto p hp
      obtain ⟨j,rfl⟩ := onto q hq
      exact ⟨i,j,fun he => hpq (congrArg f he),(two i j).mpr h⟩

theorem above (S : Finset α) (F : Finset (Finset α)) {r : ℕ}
    (hr : 1 ≤ r) (hn : 3*r+1 ≤ S.card) (hu : F ⊆ S.powersetCard r) (hf : NoThree F) :
    F.card ≤ S.card.choose r - (S.card-2).choose r ∧
    (F.card = S.card.choose r - (S.card-2).choose r ↔ IsTwoStar S r F) := by
  simpa only [EMC.extremalSize,ite_eq_right (show ¬ S.card < 3*r by omega),
    ite_eq_right (show S.card ≠ 3*r by omega)] using classification S F hr hu hf

/-- The original critical layer, with no conditions on exchanges or centres. -/
theorem unrestricted (S : Finset α) (F : Finset (Finset α)) {r : ℕ}
    (hr : 1 ≤ r) (hn : S.card = 3*r+1) (hu : F ⊆ S.powersetCard r) (hf : NoThree F) :
    F.card ≤ (3*r+1).choose r - (3*r-1).choose r ∧
    (F.card = (3*r+1).choose r - (3*r-1).choose r ↔ IsTwoStar S r F) := by
  have h := above S F hr hn.ge hu hf
  rwa [hn,show 3*r+1-2 = 3*r-1 by omega] at h

/-- All missing star edges pay for all outside edges, for every fixed pair.
Equality allows a different pair of centres. -/
theorem full_recovery (V : Finset α) (p q : α) (F : Finset (Finset α)) {k : ℕ}
    (hk : 0 < k) (hn : 3*k+2 ≤ V.card) (hp : p ∉ V) (hq : q ∉ V) (ne : p ≠ q)
    (hu : F ⊆ (insert p (insert q V)).powersetCard (k+1)) (hf : NoThree F) :
    (F \ stars V p q k).card ≤ (stars V p q k \ F).card ∧
    ((F \ stars V p q k).card = (stars V p q k \ F).card ↔
      IsTwoStar (insert p (insert q V)) (k+1) F) := by
  let S := insert p (insert q V)
  have cs : S.card = V.card + 2 := by
    unfold S
    rw [card_insert_of_notMem (by simp [ne,hp]),card_insert_of_notMem hq]
  have h := above S F (r := k+1) (by omega) (by omega) hu hf
  have sub : V.powersetCard (k+1) ⊆ S.powersetCard (k+1) := by
    intro e he
    obtain ⟨a,b⟩ := mem_powersetCard.mp he
    exact mem_powersetCard.mpr ⟨a.trans ((subset_insert _ _).trans (subset_insert _ _)),b⟩
  have eq : (stars V p q k).card = S.card.choose (k+1) - (S.card-2).choose (k+1) := by
    rw [stars,card_sdiff_of_subset sub,card_powersetCard,card_powersetCard,
      show S.card - 2 = V.card by omega]
  rw [← eq] at h
  have a := card_sdiff_add_card F (stars V p q k)
  have b := card_sdiff_add_card (stars V p q k) F
  rw [union_comm] at b
  refine ⟨by omega,?_⟩
  change _ ↔ IsTwoStar S (k+1) F
  rw [← h.2]
  omega

theorem exact25 (S : Finset α) (F : Finset (Finset α)) (hn : S.card = 25)
    (hu : F ⊆ S.powersetCard 8) (hf : NoThree F) :
    F.card ≤ 591261 ∧ (F.card = 591261 ↔ IsTwoStar S 8 F) := by
  exact unrestricted S F (r := 8) (by decide) hn hu hf


/-- Attainment and optimality on every finite ground set, even below 3r. -/
theorem greatest (S : Finset α) (r : ℕ) (hr : 1 ≤ r) :
    IsGreatest {m : ℕ | ∃ F : Finset (Finset α), F ⊆ S.powersetCard r ∧
      NoThree F ∧ F.card = m} (EMC.extremalSize S.card r) := by
  constructor
  · let e := Fintype.equivFinOfCardEq (α := ↥S) (Fintype.card_coe S)
    let f := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
    obtain ⟨H,hu,hf,he⟩ := EMC.attained S.card r hr
    refine ⟨H.image (fun X => X.map f),?_,?_,by rw [card_image_of_injective _ (map_injective f),he]⟩
    · intro Y hy
      obtain ⟨X,hx,rfl⟩ := mem_image.mp hy
      refine mem_powersetCard.mpr ⟨?_,by rw [card_map,hu X hx]⟩
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_map.mp hz
      exact (e.symm i).property
    · intro X hx Y hy Z hz a b c
      obtain ⟨U,u,rfl⟩ := mem_image.mp hx
      obtain ⟨V,v,rfl⟩ := mem_image.mp hy
      obtain ⟨W,w,rfl⟩ := mem_image.mp hz
      exact hf ⟨U,u,V,v,W,w,(disjoint_map f).mp a,(disjoint_map f).mp b,(disjoint_map f).mp c⟩
  · rintro m ⟨F,hu,hf,rfl⟩
    exact (classification S F hr hu hf).1

theorem maximum25 (S : Finset α) (hn : S.card = 25) :
    IsGreatest {m : ℕ | ∃ F : Finset (Finset α), F ⊆ S.powersetCard 8 ∧
      NoThree F ∧ F.card = m} 591261 := by
  have h := greatest S 8 (by decide)
  rw [hn] at h
  exact h
end TwoSpares

#print axioms EMC.sharp
#print axioms TwoSpares.classification
#print axioms TwoSpares.above
#print axioms TwoSpares.unrestricted
#print axioms TwoSpares.full_recovery
#print axioms TwoSpares.exact25

#print axioms TwoSpares.greatest
#print axioms TwoSpares.maximum25
