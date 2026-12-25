import Mixed12RankCoverReplay

namespace Tyler650.Mixed12
open Finset

theorem holesOf_mem (h : Holes) (a : Cell) :
    a∈holesOf h ↔ ∃ i : Fin 4, h i=a := by
  constructor
  · intro ha
    simp only [holesOf,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with h0|h1|h2|h3
    · exact ⟨0,h0.symm⟩
    · exact ⟨1,h1.symm⟩
    · exact ⟨2,h2.symm⟩
    · exact ⟨3,h3.symm⟩
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [holesOf]

theorem groupHoles_mem (h : Holes) (q : GroupCode) (i : Fin 4) (a : Cell) :
    a∈groupHoles h q i ↔ ∃ j : Fin 4, q j=i ∧ h j=a := by
  simp [groupHoles,ranks]

/-- Exact pattern extraction. The difference fibres may join at most one
occupied cell to each hole class. This statement has no phase/origin
restriction and includes all labelled orientations. -/
theorem extract_pattern {E : Finset Cell} (D : Cell→ℝ)
    (hEcard : E.card=12) (hEInj : Set.InjOn D E)
    (hcomp : ∀ a b, D a=D b → comparable a b=true) :
    ∃ (h : Holes) (q : GroupCode) (p : Partners),
      StrictMono h ∧ (∀ i, q i ≤ i ∧ q (q i)=q i) ∧ groupOK h q=true ∧
      (∀ i, p i∈choices h q i) ∧ partnerOK p=true ∧
      (∀ a, a∈occupied (makePattern h q p) ↔ a∈E) ∧
      (∀ a b, same (makePattern h q p) a b=true ↔ D a=D b) := by
  classical
  let H : Finset Cell := univ\E
  have hH : H.card=4 := by
    have h := card_sdiff_add_card_eq_card (subset_univ E)
    change H.card+E.card=(univ : Finset Cell).card at h
    simp only [card_univ,Fintype.card_fin] at h
    omega
  let h := H.orderEmbOfFin hH
  have hmem (i : Fin 4) : h i∈H := H.orderEmbOfFin_mem hH i
  have hsurj (a : Cell) (ha : a∈H) : ∃ i : Fin 4, h i=a := by
    rw [←Finset.image_orderEmbOfFin_univ H hH] at ha
    obtain ⟨i,_,hi⟩ := mem_image.mp ha
    exact ⟨i,hi⟩
  have hholes (a : Cell) : a∈holesOf h ↔ a∈H := by
    rw [holesOf_mem]
    constructor
    · rintro ⟨i,rfl⟩
      exact hmem i
    · exact hsurj a
  let Q (i : Fin 4) : Finset (Fin 4) := univ.filter fun j => D (h j)=D (h i)
  have hQnon (i : Fin 4) : (Q i).Nonempty := ⟨i,by simp [Q]⟩
  let q : GroupCode := fun i => (Q i).min' (hQnon i)
  have hqMem (i : Fin 4) : q i∈Q i := min'_mem _ _
  have hqD (i : Fin 4) : D (h (q i))=D (h i) := (mem_filter.mp (hqMem i)).2
  have hqLe (i : Fin 4) : q i ≤ i := min'_le _ _ (by simp [Q])
  have hqEq (i j : Fin 4) : q i=q j ↔ D (h i)=D (h j) := by
    constructor
    · intro he
      rw [←hqD i,←hqD j,he]
    · intro he
      apply le_antisymm
      · exact min'_le _ _ (mem_filter.mpr ⟨mem_univ _,(hqD j).trans he.symm⟩)
      · exact min'_le _ _ (mem_filter.mpr ⟨mem_univ _,(hqD i).trans he⟩)
  have hqId (i : Fin 4) : q (q i)=q i := (hqEq (q i) i).mpr (hqD i)
  let P (i : Fin 4) : Finset Cell := E.filter fun a => D a=D (h i)
  let p : Partners := fun i => if hi : q i=i ∧ (P i).Nonempty then some ((P i).min' hi.2) else none
  have hpSome (i : Fin 4) (a : Cell) : p i=some a ↔ q i=i ∧ a∈E ∧ D a=D (h i) := by
    unfold p
    split
    · rename_i hi
      have hm := mem_filter.mp (min'_mem (P i) hi.2)
      constructor
      · intro he
        have h' := Option.some.inj he
        rw [←h']
        exact ⟨hi.1,hm.1,hm.2⟩
      · intro ha
        congr 1
        exact hEInj hm.1 ha.2.1 (hm.2.trans ha.2.2.symm)
    · rename_i hn
      constructor
      · simp
      · intro ha
        exact False.elim (hn ⟨ha.1,⟨a,mem_filter.mpr ⟨ha.2.1,ha.2.2⟩⟩⟩)
  have groupD (i : Fin 4) (a : Cell) (ha : a∈groupHoles h q i) :
      D a=D (h i) := by
    obtain ⟨j,hj,rfl⟩ := (groupHoles_mem h q i a).mp ha
    rw [←hqD j,hj]
  have class_mem (i : Fin 4) (hi : q i=i) (a : Cell) :
      a∈groupHoles h q i++(p i).toList ↔ D a=D (h i) := by
    constructor
    · intro ha
      rcases List.mem_append.mp ha with ha|ha
      · exact groupD i a ha
      · have hp' : p i=some a := by
          cases he : p i with
          | none => simp [he] at ha
          | some z =>
            have hz : a=z := by simpa [he] using ha
            simp [he,hz]
        exact ((hpSome i a).mp hp').2.2
    · intro ha
      by_cases hae : a∈E
      · apply List.mem_append_right
        rw [(hpSome i a).mpr ⟨hi,hae,ha⟩]
        simp
      · have haH : a∈H := mem_sdiff.mpr ⟨mem_univ _,hae⟩
        obtain ⟨j,rfl⟩ := hsurj a haH
        apply List.mem_append.mpr
        left
        exact (groupHoles_mem h q i (h j)).mpr ⟨j,((hqEq j i).mpr ha).trans hi,rfl⟩
  let K := makePattern h q p
  have hOcc (a : Cell) : a∈occupied K ↔ a∈E := by
    simp [occupied,K,makePattern,cells,hholes,H]
  have hSame (a b : Cell) : same K a b=true ↔ D a=D b := by
    constructor
    · intro he
      by_cases hh : a=b
      · exact congrArg D hh
      · obtain ⟨G,hG,ha,hb⟩ := same_group hh he
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hG
        have hi' : q i=i := of_decide_eq_true (List.mem_filter.mp hi).2
        exact ((class_mem i hi' a).mp ha).trans ((class_mem i hi' b).mp hb).symm
    · intro he
      by_cases hh : a=b
      · simp [same,hh]
      · have hHole : a∈H ∨ b∈H := by
          by_contra! hn
          have ha : a∈E := by simpa [H] using hn.1
          have hb : b∈E := by simpa [H] using hn.2
          exact hh (hEInj ha hb he)
        have hex : ∃ i : Fin 4, q i=i ∧ D a=D (h i) ∧ D b=D (h i) := by
          rcases hHole with ha|hb
          · obtain ⟨j,hj⟩ := hsurj a ha
            refine ⟨q j,hqId j,?_,?_⟩
            · rw [hqD,hj]
            · rw [hqD,hj,he]
          · obtain ⟨j,hj⟩ := hsurj b hb
            refine ⟨q j,hqId j,?_,?_⟩
            · rw [hqD,hj,he]
            · rw [hqD,hj]
        obtain ⟨i,hi,ha,hb⟩ := hex
        unfold same
        simp only [hh,decide_false,Bool.false_or]
        refine List.any_eq_true.mpr ⟨groupHoles h q i++(p i).toList,?_ ,?_⟩
        · exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨by simp [ranks],by simpa using hi⟩,rfl⟩
        · simpa using And.intro ((class_mem i hi a).mpr ha) ((class_mem i hi b).mpr hb)
  refine ⟨h,q,p,h.strictMono,fun i => ⟨hqLe i,hqId i⟩,?_,?_,?_,hOcc,hSame⟩
  · unfold groupOK
    refine List.all_eq_true.mpr (fun i _ => List.all_eq_true.mpr (fun a ha =>
      List.all_eq_true.mpr (fun b hb => hcomp a b ((groupD i a ha).trans (groupD i b hb).symm))))
  · intro i
    cases he : p i with
    | none => unfold choices; split <;> simp
    | some a =>
      have hp' := (hpSome i a).mp he
      unfold choices
      rw [if_pos hp'.1]
      apply List.mem_cons.mpr
      right
      refine List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨by simp [cells],?_⟩,rfl⟩
      have hn : a∉holesOf h := by
        rw [hholes]
        exact fun hh => (mem_sdiff.mp hh).2 hp'.2.1
      simp only [List.contains_eq_mem,hn,decide_false,Bool.not_false,Bool.true_and]
      refine List.all_eq_true.mpr (fun z hz => hcomp a z (hp'.2.2.trans (groupD i z hz).symm))
  · unfold partnerOK
    refine List.all_eq_true.mpr (fun i _ => List.all_eq_true.mpr (fun j _ => ?_))
    apply decide_eq_true
    by_cases he : i=j
    · exact Or.inl he
    · cases hp' : p i with
      | none => exact Or.inr (Or.inl rfl)
      | some a =>
        right; right
        intro he'
        have h1 := (hpSome i a).mp hp'
        have h2 := (hpSome j a).mp (he' ▸ hp')
        exact he (h1.1.symm.trans (((hqEq i j).mpr (h1.2.2.symm.trans h2.2.2)).trans h2.1))

#print axioms extract_pattern
end Tyler650.Mixed12
