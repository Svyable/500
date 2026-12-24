/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import Erdos539
open scoped BigOperators Pointwise
open Finset Erdos539Small
namespace Erdos539Eight
noncomputable section
open Classical

lemma profile8_numeric (r b : ℕ) (hr : 2 ≤ r) (hb : 1 ≤ b)
    (hrb : r+b ≤ 7) (hsize : 8 ≤ r*(if b=5 then 6 else b))
    (hpay : 16 ≤ r*(b*(8-r-b)+1)) :
    (r=2 ∧ b=4) ∨ (r=3 ∧ b=3) ∨ (r=4 ∧ b=2) ∨ (r=4 ∧ b=3) := by
  have hr6 : r ≤ 6 := by omega
  have hb5 : b ≤ 5 := by omega
  interval_cases r <;> interval_cases b <;> simp_all

lemma profile8 {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.card=8) (hD : (shadow F).card≤6)
    (hr : 2 ≤ (F.image (fun x => x i)).card) :
    let r := (F.image (fun x => x i)).card
    let b := (fiber (shadow F) i 0).card
    (r=2 ∧ b=4) ∨ (r=3 ∧ b=3) ∨ (r=4 ∧ b=2) ∨ (r=4 ∧ b=3) := by
  dsimp only
  let L := F.image (fun x => x i)
  let r := L.card
  let b := (fiber (shadow F) i 0).card
  have hp := fiber_profile F i hr F.card (by intro t _; exact card_filter_le _ _)
  dsimp only at hp
  change 1 ≤ b ∧ r+b ≤ (shadow F).card+1 ∧ _ ∧ _ at hp
  have hrr : 2 ≤ r := hr
  have hb5 : b≤5 := by omega
  have hfb : ∀ t ∈ L, (fiber F i t).card ≤ (if b=5 then 6 else b) := by
    intro t _
    exact small_shadow_bound b hb5 (fiber F i t) (card_le_card (shadow_fiber_subset F i t))
  have hh := fiber_profile F i hr _ hfb
  dsimp only at hh
  change 1 ≤ b ∧ r+b ≤ (shadow F).card+1 ∧ F.card ≤ r*(if b=5 then 6 else b) ∧
    2*F.card ≤ r*(b*((shadow F).card+2-r-b)+1) at hh
  apply profile8_numeric r b hr hh.1 (by omega) (by omega)
  have he := Nat.mul_le_mul_left b (show (shadow F).card+2-r-b ≤ 8-r-b by omega)
  have h2 := hh.2.2.2.trans (Nat.mul_le_mul_left r (Nat.add_le_add_right he 1))
  omega

/-- Distinct gaps from an extreme level compete for the same nonzero shadow budget. -/
lemma star_gap_budget {ι : Type*} (F : Finset (V ι)) (i : ι) (a : ℤ)
    (ha : a ∈ F.image (fun x => x i))
    (hmax : ∀ t ∈ F.image (fun x => x i), t ≤ a) :
    let L := F.image (fun x => x i)
    (fiber (shadow F) i 0).card +
      ∑ t ∈ L.erase a, (fiber (shadow F) i (a-t)).card ≤ (shadow F).card := by
  intro L
  let D := shadow F
  let T := D.image (fun x => x i)
  let G := (L.erase a).image (fun t => a-t)
  have hg : G ⊆ T.erase 0 := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    have ht' := mem_of_mem_erase ht
    have hlt : t<a := lt_of_le_of_ne (hmax t ht') (ne_of_mem_erase ht)
    obtain ⟨x,hx,hxa⟩ := mem_image.mp ha
    obtain ⟨y,hy,hyt⟩ := mem_image.mp ht'
    exact mem_erase.mpr ⟨by omega,mem_image.mpr ⟨pos (x-y),mem_shadow hx hy,
      by simp [pos,hxa,hyt,max_eq_left (by omega : 0≤a-t)]⟩⟩
  have hF : F.Nonempty := by
    obtain ⟨x,hx,_⟩ := mem_image.mp ha
    exact ⟨x,hx⟩
  have h0 : (0:ℤ) ∈ T := mem_image.mpr ⟨0,zero_mem_shadow hF,by simp⟩
  have hsum : D.card = ∑ t ∈ T, (fiber D i t).card :=
    card_eq_sum_card_image (fun x => x i) D
  have hle := sum_le_sum_of_subset_of_nonneg hg
    (f := fun t => (fiber D i t).card) (by intro _ _ _; exact Nat.zero_le _)
  have he := sum_erase_add T (fun t => (fiber D i t).card) h0
  have hG : (∑ t ∈ G, (fiber D i t).card) =
      ∑ t ∈ L.erase a, (fiber D i (a-t)).card := by
    dsimp [G]
    rw [sum_image]
    intro x _ y _ h
    change a-x=a-y at h
    omega
  change (∑ t ∈ G, (fiber D i t).card) ≤ _ at hle
  rw [hG] at hle
  change (fiber D i 0).card + (∑ t ∈ L.erase a, (fiber D i (a-t)).card) ≤ D.card
  omega

lemma pair_fiber_lower {ι : Type*} (F : Finset (V ι)) (i : ι)
    (B : ℕ) (hB : ∀ t ∈ F.image (fun x => x i), (fiber F i t).card ≤ B)
    {a t : ℤ} (ha : a ∈ F.image (fun x => x i))
    (ht : t ∈ F.image (fun x => x i)) (hne : t ≠ a) :
    F.card ≤ (fiber F i a).card + (fiber F i t).card +
      ((F.image (fun x => x i)).card-2)*B := by
  let L := F.image (fun x => x i)
  let f := fun t => (fiber F i t).card
  have hta : t ∈ L.erase a := mem_erase.mpr ⟨hne,ht⟩
  have hsum : F.card = ∑ t ∈ L, f t := card_eq_sum_card_image _ _
  have he := sum_erase_add L f ha
  have he' := sum_erase_add (L.erase a) f hta
  have hcard : ((L.erase a).erase t).card = L.card-2 := by
    rw [card_erase_of_mem hta, card_erase_of_mem ha]
    change L.card-1-1 = L.card-2
    omega
  have hle : (∑ u ∈ (L.erase a).erase t, f u) ≤ (L.card-2)*B := by
    calc _ ≤ ∑ _ ∈ (L.erase a).erase t, B := sum_le_sum (by
              intro u hu
              exact hB u (mem_of_mem_erase (mem_of_mem_erase hu)))
         _ = _ := by simp [hcard]
  change F.card ≤ f a + f t + (L.card-2)*B
  omega

lemma all_gap_positive {ι : Type*} (F : Finset (V ι)) (i : ι)
    {a t : ℤ} (ha : a ∈ F.image (fun x => x i))
    (ht : t ∈ F.image (fun x => x i)) (hlt : t<a) :
    1 ≤ (fiber (shadow F) i (a-t)).card := by
  obtain ⟨x,hx,hxa⟩ := mem_image.mp ha
  obtain ⟨y,hy,hyt⟩ := mem_image.mp ht
  exact card_pos.mpr ⟨pos (x-y),mem_filter.mpr ⟨mem_shadow hx hy,
    by simp [pos,hxa,hyt,max_eq_left (by omega : 0≤a-t)]⟩⟩

lemma exclude_33_42 {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.card=8) (hD : (shadow F).card≤6)
    (hcase : let r := (F.image (fun x => x i)).card
             let b := (fiber (shadow F) i 0).card
             (r=3 ∧ b=3) ∨ (r=4 ∧ b=2)) : False := by
  let L := F.image (fun x => x i)
  let b := (fiber (shadow F) i 0).card
  change (L.card=3 ∧ b=3) ∨ (L.card=4 ∧ b=2) at hcase
  have hL : L.Nonempty := card_pos.mp (by rcases hcase with h|h <;> omega)
  let a := L.max' hL
  have ha : a∈L := max'_mem _ _
  have hmax : ∀ t∈L, t≤a := fun t ht => le_max' _ _ ht
  have hb : b≤3 := by rcases hcase with h|h <;> omega
  have hf : ∀ t∈L, (fiber F i t).card≤b := by
    intro t _
    have h := small_shadow_bound b (by omega) (fiber F i t)
      (card_le_card (shadow_fiber_subset F i t))
    simpa [show b≠5 by omega] using h
  have hgap : ∀ t∈L.erase a, 2 ≤ (fiber (shadow F) i (a-t)).card := by
    intro t ht
    have htL := mem_of_mem_erase ht
    have hlt : t<a := lt_of_le_of_ne (hmax t htL) (ne_of_mem_erase ht)
    have hpair := pair_fiber_lower F i b hf ha htL (ne_of_mem_erase ht)
    have hcross := cross_bound F i ha htL hlt
    change F.card≤_+_+(L.card-2)*b at hpair
    change _≤ b*(fiber (shadow F) i (a-t)).card at hcross
    rcases hcase with ⟨hr,hb⟩|⟨hr,hb⟩ <;> rw [hr,hb] at hpair <;> rw [hb] at hcross <;> omega
  have hstar := star_gap_budget F i a ha hmax
  dsimp only at hstar
  change b+∑ t∈L.erase a, (fiber (shadow F) i (a-t)).card≤(shadow F).card at hstar
  have hs := sum_le_sum (s:=L.erase a) hgap
  simp only [sum_const,smul_eq_mul,card_erase_of_mem ha] at hs
  rcases hcase with h|h <;> omega


lemma two_fibers_43 {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.card=8) (hD : (shadow F).card≤6)
    (hr : (F.image (fun x => x i)).card=4)
    (hb : (fiber (shadow F) i 0).card=3) :
    ∀ t ∈ F.image (fun x => x i), (fiber F i t).card=2 := by
  let L := F.image (fun x => x i)
  let f := fun t => (fiber F i t).card
  have hrL : L.card=4 := hr
  have hsum : F.card = ∑ t∈L, f t := card_eq_sum_card_image _ _
  have hpair : ∀ a∈L, ∀ t∈L, a≠t → f a+f t≤4 := by
    intro a ha t ht hne
    wlog hlt : t<a generalizing a t
    · rw [add_comm]
      exact this t ht a ha hne.symm (by omega)
    have h := cross_bound F i ha ht hlt
    have h' := level_budget F i ha ht hlt
    rw [hb,hr] at h'
    rw [hb] at h
    change f a+f t-1≤_ at h
    omega
  have hf : ∀ t∈L, f t≤2 := by
    intro t ht
    by_contra! hbig
    have he : ∀ u∈L.erase t, f u≤1 := by
      intro u hu
      have h := hpair t ht u (mem_of_mem_erase hu) (ne_of_mem_erase hu).symm
      omega
    have hle := sum_le_sum he
    simp only [sum_const,smul_eq_mul,card_erase_of_mem ht,hrL] at hle
    have hsmall := small_shadow_bound 3 (by decide) (fiber F i t)
      (by rw [← hb]; exact card_le_card (shadow_fiber_subset F i t))
    have hsmall' : f t≤3 := by simpa using hsmall
    have hh := sum_erase_add L f ht
    omega
  intro t ht
  change t∈L at ht
  change f t=2
  have he := sum_erase_add L f ht
  have hle := sum_le_sum (s:=L.erase t) (f:=f) (g:=fun _=>2)
    (by intro u hu; exact hf u (mem_of_mem_erase hu))
  simp only [sum_const,smul_eq_mul,card_erase_of_mem ht,hrL] at hle
  have h := hf t ht
  omega

lemma unique_cross_43 {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hD : (shadow F).card≤6)
    (hr : (F.image (fun x => x i)).card=4)
    (hb : (fiber (shadow F) i 0).card=3)
    {a t : ℤ} (ha : a∈F.image (fun x => x i))
    (ht : t∈F.image (fun x => x i)) (hlt : t<a) :
    (fiber (shadow F) i (a-t)).card=1 := by
  have h := level_budget F i ha ht hlt
  have h' := all_gap_positive F i ha ht hlt
  omega

lemma cross_diff_card {ι : Type*} (F : Finset (V ι)) (i : ι) {a t : ℤ}
    (hlt : t<a) :
    (fiber F i a - fiber F i t).card ≤
      (fiber (shadow F) i 0).card * (fiber (shadow F) i (a-t)).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun z => (pos (-z),pos z))
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
    obtain ⟨hxF,hxa⟩ := mem_filter.mp hx
    obtain ⟨hyF,hyt⟩ := mem_filter.mp hy
    apply mem_product.mpr
    refine ⟨mem_filter.mpr ⟨?_,?_⟩,mem_filter.mpr ⟨mem_shadow hxF hyF,?_⟩⟩
    · simpa only [neg_sub] using mem_shadow hyF hxF
    · simp [pos,hxa,hyt,max_eq_right (by omega : t-a≤0)]
    · simp [pos,hxa,hyt,max_eq_left (by omega : 0≤a-t)]
  · intro z _ w _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    funext j
    have e1 := congrFun h1 j
    have e2 := congrFun h2 j
    simp only [pos,Pi.neg_apply] at e1 e2
    omega

/-- Two double fibers, separated in a coordinate on just one side, require
four distinct ordinary differences. -/
lemma double_difference_four {ι : Type*} (A B : Finset (V ι)) (j : ι)
    {x x' y y' : V ι} (hx : x∈A) (hx' : x'∈A) (hy : y∈B) (hy' : y'∈B)
    (hxx : x j≠x' j) (hyy : y≠y') (hyj : y j=y' j) :
    4≤(A-B).card := by
  have h1 : x-y ∈ A-B := mem_sub.mpr ⟨x,hx,y,hy,rfl⟩
  have h2 : x-y' ∈ A-B := mem_sub.mpr ⟨x,hx,y',hy',rfl⟩
  have h3 : x'-y ∈ A-B := mem_sub.mpr ⟨x',hx',y,hy,rfl⟩
  have h4 : x'-y' ∈ A-B := mem_sub.mpr ⟨x',hx',y',hy',rfl⟩
  have ne12 : x-y≠x-y' := by intro h; exact hyy (sub_right_inj.mp h)
  have ne34 : x'-y≠x'-y' := by intro h; exact hyy (sub_right_inj.mp h)
  have ne13 : x-y≠x'-y := by intro h; exact hxx (congrFun (sub_left_inj.mp h) j)
  have ne24 : x-y'≠x'-y' := by intro h; exact hxx (congrFun (sub_left_inj.mp h) j)
  have ne14 : x-y≠x'-y' := by
    intro h
    have he := congrFun h j
    change x j-y j=x' j-y' j at he
    omega
  have ne23 : x-y'≠x'-y := by
    intro h
    have he := congrFun h j
    change x j-y' j=x' j-y j at he
    omega
  have hs : ({x-y,x-y',x'-y,x'-y'} : Finset (V ι)) ⊆ A-B := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption
  have hh := card_le_card hs
  simpa [ne12,ne13,ne14,ne23,ne24,ne34] using hh


lemma cross_diff_symm {ι : Type*} (A B : Finset (V ι)) :
    (A-B).card=(B-A).card := by
  suffices h : ∀ X Y : Finset (V ι), (X-Y).card≤(Y-X).card by
    exact le_antisymm (h A B) (h B A)
  intro X Y
  apply card_le_card_of_injOn (fun z : V ι => -z)
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
    change -(x-y) ∈ Y-X
    rw [neg_sub]
    exact mem_sub.mpr ⟨y,hy,x,hx,rfl⟩
  · intro x _ y _ h
    exact neg_injective h

/-- Every double fiber must vary on any coordinate that distinguishes one
double fiber; otherwise the four differences exceed the budget of three. -/
lemma variation_transfer {ι : Type*} (F : Finset (V ι)) (i j : ι)
    (hD : (shadow F).card≤6)
    (hr : (F.image (fun x => x i)).card=4)
    (hb : (fiber (shadow F) i 0).card=3)
    (hf : ∀ t∈F.image (fun x => x i), (fiber F i t).card=2)
    {a : ℤ} (ha : a∈F.image (fun x => x i))
    (hv : ∃ x∈fiber F i a, ∃ y∈fiber F i a, x j≠y j) :
    ∀ t∈F.image (fun x => x i), ∃ x∈fiber F i t, ∃ y∈fiber F i t, x j≠y j := by
  intro t ht
  by_cases he : t=a
  · subst t; exact hv
  by_contra! hn
  obtain ⟨x,hx,x',hx',hxx⟩ := hv
  obtain ⟨y,hy,y',hy',hyy⟩ := one_lt_card.mp (show 1<(fiber F i t).card by rw [hf t ht]; decide)
  have hj := hn y hy y' hy'
  have hfour := double_difference_four (fiber F i a) (fiber F i t) j hx hx' hy hy' hxx hyy hj
  rcases lt_or_gt_of_ne he with hlt|hlt
  · have h := cross_diff_card F i hlt
    rw [hb,unique_cross_43 F i hD hr hb ha ht hlt] at h
    omega
  · have h := cross_diff_card F i hlt
    rw [hb,unique_cross_43 F i hD hr hb ht ha hlt] at h
    rw [cross_diff_symm] at hfour
    omega

lemma stack_fibers {ι : Type*} (F : Finset (V ι)) (i j : ι)
    (hD : (shadow F).card≤6)
    (hr : (F.image (fun x => x i)).card=4)
    (hb : (fiber (shadow F) i 0).card=3)
    (hv : ∀ t∈F.image (fun x => x i), ∃ x∈fiber F i t, ∃ y∈fiber F i t, x j≠y j)
    {a t : ℤ} (ha : a∈F.image (fun x => x i))
    (ht : t∈F.image (fun x => x i)) (hlt : t<a)
    {x y : V ι} (hx : x∈fiber F i a) (hy : y∈fiber F i t) : x j ≤ y j := by
  obtain ⟨u,hu,v,hv',hne⟩ := hv a ha
  have hex : ∃ x'∈fiber F i a, x j≠x' j := by
    by_cases hh : x j=u j
    · exact ⟨v,hv',by omega⟩
    · exact ⟨u,hu,hh⟩
  obtain ⟨x',hx',hxx⟩ := hex
  obtain ⟨hxF,hxa⟩ := mem_filter.mp hx
  obtain ⟨hx'F,hx'a⟩ := mem_filter.mp hx'
  obtain ⟨hyF,hyt⟩ := mem_filter.mp hy
  have hmem (w : V ι) (hw : w∈F) (hwa : w i=a) :
      pos (w-y)∈fiber (shadow F) i (a-t) := by
    exact mem_filter.mpr ⟨mem_shadow hw hyF,by simp [pos,hwa,hyt,max_eq_left (by omega : 0≤a-t)]⟩
  have hcard := unique_cross_43 F i hD hr hb ha ht hlt
  obtain ⟨z,hz⟩ := card_eq_one.mp hcard
  have h1 := hmem x hxF hxa
  have h2 := hmem x' hx'F hx'a
  rw [hz,mem_singleton] at h1 h2
  have h := congrFun (h1.trans h2.symm) j
  change max (x j-y j) 0 = max (x' j-y j) 0 at h
  omega

lemma exclude_43 {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.card=8) (hD : (shadow F).card≤6)
    (hr : (F.image (fun x => x i)).card=4)
    (hb : (fiber (shadow F) i 0).card=3) : False := by
  let L := F.image (fun x => x i)
  have hL : L.Nonempty := card_pos.mp (by change 0<(F.image _).card; omega)
  let a := L.min' hL
  have ha : a∈L := min'_mem _ _
  have hf := two_fibers_43 F i hF hD hr hb
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1<(fiber F i a).card by rw [hf a ha]; decide)
  have hex : ∃ j, x j≠y j := by
    by_contra! hh
    exact hxy (funext hh)
  obtain ⟨j,hj⟩ := hex
  have hv := variation_transfer F i j hD hr hb hf ha ⟨x,hx,y,hy,hj⟩
  -- Select the minimum j-level from each of the four varying i-fibers.
  let J (t : ℤ) := (fiber F i t).image (fun w => w j)
  have hJ (t : ℤ) (ht : t∈L) : (J t).Nonempty :=
    (level_nonempty F i ht).image _
  let m (t : ℤ) := if ht : t∈L then (J t).min' (hJ t ht) else 0
  have hm (t : ℤ) (ht : t∈L) : m t∈J t := by
    simp only [m,dite_eq_left ht]
    exact min'_mem _ _
  have hmin (t : ℤ) (ht : t∈L) (z : ℤ) (hz : z∈J t) : m t≤z := by
    simp only [m,dite_eq_left ht]
    exact min'_le _ _ hz
  have hgt (t : ℤ) (ht : t∈L) : ∃ w∈fiber F i t, m t < w j := by
    obtain ⟨u,hu,v,hv',hne⟩ := hv t ht
    have hu' := hmin t ht (u j) (mem_image_of_mem _ hu)
    have hv'' := hmin t ht (v j) (mem_image_of_mem _ hv')
    by_cases hu0 : m t<u j
    · exact ⟨u,hu,hu0⟩
    · exact ⟨v,hv',by omega⟩
  have hanti (s t : ℤ) (hs : s∈L) (ht : t∈L) (hlt : s<t) : m t<m s := by
    obtain ⟨u,hu,hu'⟩ := hgt t ht
    obtain ⟨v,hv',hveq⟩ := mem_image.mp (hm s hs)
    have h := stack_fibers F i j hD hr hb hv ht hs hlt hu hv'
    omega
  obtain ⟨w,hw,hwgt⟩ := hgt a ha
  let T := F.image (fun z => z j)
  have hwT : w j∈T := mem_image_of_mem _ (mem_filter.mp hw).1
  have hcard : L.card≤(T.erase (w j)).card := by
    apply card_le_card_of_injOn m
    · intro t ht
      obtain ⟨v,hv',hveq⟩ := mem_image.mp (hm t ht)
      have hmt : m t≤m a := by
        by_cases he : a=t
        · rw [he]
        · exact (hanti a t ha ht (lt_of_le_of_ne (min'_le L t ht) he)).le
      refine mem_erase.mpr ⟨by omega,?_⟩
      exact mem_image.mpr ⟨v,(mem_filter.mp hv').1,hveq⟩
    · intro s hs t ht he
      by_contra hn
      rcases lt_or_gt_of_ne hn with h|h
      · have hh := hanti s t hs ht h; omega
      · have hh := hanti t s ht hs h; omega
  rw [card_erase_of_mem hwT] at hcard
  have hTc : 5≤T.card := by change (F.image _).card=4 at hr; change L.card=4 at hr; omega
  have hpc := profile8 F j hF hD (show 2≤T.card by omega)
  change (T.card=2 ∧ _) ∨ (T.card=3 ∧ _) ∨ (T.card=4 ∧ _) ∨ (T.card=4 ∧ _) at hpc
  rcases hpc with h|h|h|h <;> omega


/-- Any coordinate of an eight-vector counterexample is either constant
or splits it into two fibers of four, with exactly four zero shadows. -/
theorem balanced_binary {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.card=8) (hD : (shadow F).card≤6)
    (hr : 2≤(F.image (fun x => x i)).card) :
    (F.image (fun x => x i)).card=2 ∧ (fiber (shadow F) i 0).card=4 ∧
      ∀ t∈F.image (fun x => x i), (fiber F i t).card=4 := by
  have h := profile8 F i hF hD hr
  dsimp only at h
  obtain ⟨hr',hb⟩ : (F.image (fun x => x i)).card=2 ∧ (fiber (shadow F) i 0).card=4 := by
    rcases h with h|h|h|h
    · exact h
    · exact False.elim (exclude_33_42 F i hF hD (Or.inl h))
    · exact False.elim (exclude_33_42 F i hF hD (Or.inr h))
    · exact False.elim (exclude_43 F i hF hD h.1 h.2)
  refine ⟨hr',hb,?_⟩
  let L := F.image (fun x => x i)
  let f := fun t => (fiber F i t).card
  have hsum : F.card = ∑ t∈L, f t := card_eq_sum_card_image _ _
  have hf : ∀ t∈L, f t≤4 := by
    intro t _
    have h' := small_shadow_bound 4 (by decide) (fiber F i t)
      (by rw [← hb]; exact card_le_card (shadow_fiber_subset F i t))
    simpa using h'
  intro t ht
  change t∈L at ht
  change f t=4
  have he := sum_erase_add L f ht
  have hle := sum_le_sum (s:=L.erase t) (f:=f) (g:=fun _=>4)
    (by intro u hu; exact hf u (mem_of_mem_erase hu))
  have hrL : L.card=2 := hr'
  simp only [sum_const,smul_eq_mul,card_erase_of_mem ht,hrL] at hle
  have hh := hf t ht
  omega

lemma square_classes {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (f : α→β) (hP : P.card=16) (hf : (P.image f).card≤2)
    (p q : β→Prop) [DecidablePred p] [DecidablePred q]
    (hp : ∃ m : ℕ, 1≤m ∧ m≤3 ∧ (P.filter (fun x=>p (f x))).card=m*m)
    (hq : ∃ m : ℕ, 1≤m ∧ m≤3 ∧ (P.filter (fun x=>q (f x))).card=m*m) :
    P.filter (fun x=>p (f x))=P.filter (fun x=>q (f x)) := by
  let S := P.filter (fun x=>p (f x))
  let T := P.filter (fun x=>q (f x))
  obtain ⟨m,hm1,hm3,hm⟩ := hp
  obtain ⟨n,hn1,hn3,hn⟩ := hq
  change S.card=m*m at hm
  change T.card=n*n at hn
  have hmb : 0<S.card ∧ S.card<16 := by interval_cases m <;> omega
  have hnb : 0<T.card ∧ T.card<16 := by interval_cases n <;> omega
  have hs : S.Nonempty := card_pos.mp hmb.1
  have ht : T.Nonempty := card_pos.mp hnb.1
  have hS : S⊆P := filter_subset _ _
  have hT : T⊆P := filter_subset _ _
  have houtS : (P\S).Nonempty := by
    apply card_pos.mp
    rw [card_sdiff_of_subset hS]
    omega
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := houtS
  have haP := hS ha
  have hbP := (mem_sdiff.mp hb).1
  have haPp := (mem_filter.mp ha).2
  have hbp : ¬p (f b) := fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨hbP,h⟩)
  have hab : f a≠f b := by intro h; exact hbp (h ▸ haPp)
  have htwo : P.image f = {f a,f b} := by
    symm
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_image_of_mem f haP
      · exact mem_image_of_mem f hbP
    · simpa [hab] using hf
  have hc (x : α) (hx : x∈P) : f x=f a ∨ f x=f b := by
    have h := mem_image_of_mem f hx
    rw [htwo] at h
    simpa only [mem_insert,mem_singleton] using h
  have hsum : S.card+T.card≠16 := by interval_cases m <;> interval_cases n <;> omega
  by_cases hqa : q (f a) <;> by_cases hqb : q (f b)
  · have hh : T=P := by
      ext x
      constructor
      · exact fun hx=>hT hx
      · intro hx
        rcases hc x hx with h|h <;> exact mem_filter.mpr ⟨hx,by simpa [h]⟩
    rw [hh,hP] at hnb
    omega
  · ext x
    simp only [mem_filter]
    by_cases hx : x∈P
    · rcases hc x hx with h|h <;> simp [hx,h,haPp,hbp,hqa,hqb]
    · simp [hx]
  · have he : T=P\S := by
      ext x
      simp only [T,S,mem_filter,mem_sdiff]
      by_cases hx : x∈P
      · rcases hc x hx with h|h <;> simp [hx,h,haPp,hbp,hqa,hqb]
      · simp [hx]
    rw [he,card_sdiff_of_subset hS,hP] at hsum
    omega
  · obtain ⟨x,hx⟩ := ht
    have hh := (mem_filter.mp hx).2
    rcases hc x (hT hx) with h|h
    · exact False.elim (hqa (h ▸ hh))
    · exact False.elim (hqb (h ▸ hh))


/-- The binary partition of a varying coordinate, inside any complementary
four-by-four division of an eight-point counterexample. -/
lemma rectangle_square {ι : Type*} (F A B : Finset (V ι)) (j : ι)
    (hF : F.card=8) (hD : (shadow F).card≤6)
    (hA : A.card=4) (hB : B.card=4) (hAB : A∪B=F) (hdis : Disjoint A B)
    (hv : 2≤(A.image (fun x=>x j)).card) :
    ∃ lo hi : ℤ, lo<hi ∧ (∀ x∈F, x j=lo ∨ x j=hi) ∧
      let Al := fiber A j lo
      let Bh := fiber B j hi
      1≤Al.card ∧ Al.card≤3 ∧ Bh.card=Al.card ∧
      ((B×ˢA).filter (fun p=>0<pos (p.1-p.2) j)) = Bh×ˢAl := by
  have hsubA : A⊆F := fun x hx => hAB ▸ mem_union.mpr (Or.inl hx)
  have hsubB : B⊆F := fun x hx => hAB ▸ mem_union.mpr (Or.inr hx)
  have hlevel : 2≤(F.image (fun x => x j)).card :=
    hv.trans (card_le_card (image_subset_image hsubA))
  obtain ⟨hlevels,_,hf⟩ := balanced_binary F j hF hD hlevel
  obtain ⟨l,u,hne,he⟩ := card_eq_two.mp hlevels
  have hsort : ∃ lo hi : ℤ, lo<hi ∧ F.image (fun x=>x j)={lo,hi} := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨l,u,h,he⟩
    · exact ⟨u,l,h,by rw [he]; ext z; simp [or_comm]⟩
  obtain ⟨lo,hi,hlt,hLu⟩ := hsort
  have hall : ∀ x∈F, x j=lo ∨ x j=hi := by
    intro x hx
    have h := mem_image_of_mem (fun x=>x j) hx
    rwa [hLu,mem_insert,mem_singleton] at h
  have hlo : (fiber F j lo).card=4 := hf lo (by rw [hLu]; simp)
  have hhi : (fiber F j hi).card=4 := hf hi (by rw [hLu]; simp)
  let Al := fiber A j lo
  let Ah := fiber A j hi
  let Bl := fiber B j lo
  let Bh := fiber B j hi
  have partition (X : Finset (V ι)) (hX : X⊆F) :
      fiber X j lo ∪ fiber X j hi=X := by
    ext x
    simp only [fiber,mem_union,mem_filter]
    constructor
    · rintro (⟨hx,_⟩|⟨hx,_⟩) <;> exact hx
    · intro hx
      rcases hall x (hX hx) with h|h <;> simp [hx,h]
  have hsep (X : Finset (V ι)) : Disjoint (fiber X j lo) (fiber X j hi) := by
    rw [disjoint_left]
    intro x hx hy
    have h := (mem_filter.mp hx).2
    have h' := (mem_filter.mp hy).2
    omega
  have hAs : Al.card+Ah.card=4 := by
    rw [← card_union_of_disjoint (hsep A),partition A hsubA,hA]
  have hBs : Bl.card+Bh.card=4 := by
    rw [← card_union_of_disjoint (hsep B),partition B hsubB,hB]
  have hlow : Al.card+Bl.card=4 := by
    have hh : Al∪Bl=fiber F j lo := by
      ext x
      simp only [Al,Bl,fiber,mem_union,mem_filter,← hAB]
      tauto
    have hd : Disjoint Al Bl := hdis.mono (filter_subset _ _) (filter_subset _ _)
    rw [← card_union_of_disjoint hd,hh,hlo]
  have hnAl : Al.Nonempty := by
    by_contra! h
    have he := h
    have hsub : A.image (fun x=>x j)⊆{hi} := by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      rcases hall x (hsubA hx) with hh|hh
      · have hm : x∈Al := mem_filter.mpr ⟨hx,hh⟩
        rw [he] at hm
        exact False.elim (notMem_empty _ hm)
      · simp [hh]
    have h := card_le_card hsub
    simp at h
    omega
  have hnAh : Ah.Nonempty := by
    by_contra! h
    have he := h
    have hsub : A.image (fun x=>x j)⊆{lo} := by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      rcases hall x (hsubA hx) with hh|hh
      · simp [hh]
      · have hm : x∈Ah := mem_filter.mpr ⟨hx,hh⟩
        rw [he] at hm
        exact False.elim (notMem_empty _ hm)
    have h := card_le_card hsub
    simp at h
    omega
  have hpAl := card_pos.mpr hnAl
  have hpAh := card_pos.mpr hnAh
  refine ⟨lo,hi,hlt,hall,?_⟩
  change 1≤Al.card ∧ Al.card≤3 ∧ Bh.card=Al.card ∧ _
  refine ⟨by omega,by omega,by omega,?_⟩
  apply Finset.ext
  intro z
  rcases z with ⟨x,y⟩
  change (x,y)∈(B×ˢA).filter (fun p=>0<pos (p.1-p.2) j) ↔ (x,y)∈Bh×ˢAl
  constructor
  · intro hz
    obtain ⟨hxy,hpos⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    change 0<max (x j-y j) 0 at hpos
    apply mem_product.mpr
    refine ⟨mem_filter.mpr ⟨hx,?_⟩,mem_filter.mpr ⟨hy,?_⟩⟩
    · rcases hall x (hsubB hx) with h|h <;> rcases hall y (hsubA hy) with h'|h' <;> omega
    · rcases hall x (hsubB hx) with h|h <;> rcases hall y (hsubA hy) with h'|h' <;> omega
  · intro hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    obtain ⟨hxB,hx'⟩ := mem_filter.mp hx
    obtain ⟨hyA,hy'⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hxB,hyA⟩,?_⟩
    change x j=hi at hx'
    change y j=lo at hy'
    change 0<max (x j-y j) 0
    omega


/-- Dimension-free exact obstruction: eight vectors always have at least
seven distinct positive-part differences. The binary case uses square
cardinalities, not an enumeration of rank tables. -/
theorem eight_shadow_bound {ι : Type*} (F : Finset (V ι)) (hF : F.card=8) :
    7≤(shadow F).card := by
  by_contra! hD'
  have hD : (shadow F).card≤6 := by omega
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1<F.card by omega)
  have hi : ∃ i, x i≠y i := by by_contra! h; exact hxy (funext h)
  obtain ⟨i,hi⟩ := hi
  have hr : 2≤(F.image (fun z=>z i)).card :=
    one_lt_card.mpr ⟨x i,mem_image_of_mem _ hx,y i,mem_image_of_mem _ hy,hi⟩
  obtain ⟨hlevels,hzero,hfib⟩ := balanced_binary F i hF hD hr
  obtain ⟨l,u,hne,he⟩ := card_eq_two.mp hlevels
  have hsort : ∃ lo hi : ℤ, lo<hi ∧ F.image (fun z=>z i)={lo,hi} := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨l,u,h,he⟩
    · exact ⟨u,l,h,by rw [he]; ext z; simp [or_comm]⟩
  obtain ⟨lo,hi,hlt,hLu⟩ := hsort
  have hlo : lo∈F.image (fun z=>z i) := by rw [hLu]; simp
  have hhi : hi∈F.image (fun z=>z i) := by rw [hLu]; simp
  let A := fiber F i lo
  let B := fiber F i hi
  have hA : A.card=4 := hfib lo hlo
  have hB : B.card=4 := hfib hi hhi
  have hAB : A∪B=F := by
    ext z
    simp only [A,B,fiber,mem_union,mem_filter]
    constructor
    · rintro (⟨hz,_⟩|⟨hz,_⟩) <;> exact hz
    · intro hz
      have h := mem_image_of_mem (fun z=>z i) hz
      rw [hLu,mem_insert,mem_singleton] at h
      rcases h with h|h <;> simp [hz,h]
  have hdis : Disjoint A B := by
    rw [disjoint_left]
    intro z hz hz'
    have h := (mem_filter.mp hz).2
    have h' := (mem_filter.mp hz').2
    omega
  let P := B×ˢA
  let f : V ι × V ι → V ι := fun z=>pos (z.1-z.2)
  have hP : P.card=16 := by simp [P,hA,hB]
  have hcross : (P.image f).card≤2 := by
    have hsub : P.image f ⊆ fiber (shadow F) i (hi-lo) := by
      intro z hz
      obtain ⟨⟨v,w⟩,hvw,rfl⟩ := mem_image.mp hz
      obtain ⟨hv,hw⟩ := mem_product.mp hvw
      obtain ⟨hvF,hvi⟩ := mem_filter.mp hv
      obtain ⟨hwF,hwi⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨mem_shadow hvF hwF,
        by change v i=hi at hvi; change w i=lo at hwi; simp [f,pos,hvi,hwi,max_eq_left (by omega : 0≤hi-lo)]⟩
    have hb := level_budget F i hhi hlo hlt
    rw [hlevels,hzero] at hb
    exact (card_le_card hsub).trans (by omega)
  have hvar (j : ι) : 2≤(A.image (fun z=>z j)).card →
      ∃ m : ℕ, 1≤m ∧ m≤3 ∧ (P.filter (fun z=>0<f z j)).card=m*m := by
    intro hj
    obtain ⟨l,u,_,_,hm1,hm3,heq,hr⟩ := rectangle_square F A B j hF hD hA hB hAB hdis hj
    refine ⟨(fiber A j l).card,hm1,hm3,?_⟩
    change ((B×ˢA).filter (fun z=>0<pos (z.1-z.2) j)).card=_
    rw [hr,card_product,heq]
  obtain ⟨v,hv,w,hw,hvw⟩ := one_lt_card.mp (show 1<A.card by omega)
  have hj : ∃ j, v j≠w j := by by_contra! h; exact hvw (funext h)
  obtain ⟨j,hj⟩ := hj
  have hjv : 2≤(A.image (fun z=>z j)).card :=
    one_lt_card.mpr ⟨v j,mem_image_of_mem _ hv,w j,mem_image_of_mem _ hw,hj⟩
  obtain ⟨lj,uj,hju,hjall,hj1,hj3,hjeq,hjr⟩ := rectangle_square F A B j hF hD hA hB hAB hdis hjv
  have same_low (k : ι) (hkv : 2≤(A.image (fun z=>z k)).card) :
      ∃ lk uk : ℤ, lk<uk ∧ (∀ z∈F,z k=lk∨z k=uk) ∧ fiber A k lk=fiber A j lj := by
    obtain ⟨lk,uk,hku,hkall,hk1,hk3,hkeq,hkr⟩ := rectangle_square F A B k hF hD hA hB hAB hdis hkv
    have hevents := square_classes P f hP hcross (fun z=>0<z k) (fun z=>0<z j) (hvar k hkv) (hvar j hjv)
    change (B×ˢA).filter (fun z=>0<pos (z.1-z.2) k) =
      (B×ˢA).filter (fun z=>0<pos (z.1-z.2) j) at hevents
    rw [hkr,hjr] at hevents
    have hBk : (fiber B k uk).Nonempty := card_pos.mp (by omega)
    have hBj : (fiber B j uj).Nonempty := card_pos.mp (by omega)
    refine ⟨lk,uk,hku,hkall,?_⟩
    ext z
    constructor
    · intro hz
      obtain ⟨b,hb⟩ := hBk
      have hm : (b,z)∈fiber B k uk×ˢfiber A k lk := mem_product.mpr ⟨hb,hz⟩
      rw [hevents] at hm
      exact (mem_product.mp hm).2
    · intro hz
      obtain ⟨b,hb⟩ := hBj
      have hm : (b,z)∈fiber B j uj×ˢfiber A j lj := mem_product.mpr ⟨hb,hz⟩
      rw [← hevents] at hm
      exact (mem_product.mp hm).2
  have htwo : A.card≤2 := by
    calc A.card ≤ (Finset.univ : Finset Bool).card := by
          apply card_le_card_of_injOn (fun z=>decide (z j=lj))
          · intro z _
            exact mem_univ _
          · intro a ha b hb he
            change decide (a j=lj) = decide (b j=lj) at he
            have hbiteq : a j=lj ↔ b j=lj := by
              constructor
              · intro hh
                have hd : decide (a j=lj)=true := decide_eq_true hh
                rw [he] at hd
                exact of_decide_eq_true hd
              · intro hh
                have hd : decide (b j=lj)=true := decide_eq_true hh
                rw [← he] at hd
                exact of_decide_eq_true hd
            funext k
            by_contra hne
            have hkv : 2≤(A.image (fun z=>z k)).card :=
              one_lt_card.mpr ⟨a k,mem_image_of_mem _ ha,b k,mem_image_of_mem _ hb,hne⟩
            obtain ⟨lk,uk,hku,hkall,hloeq⟩ := same_low k hkv
            have haF : a∈F := (mem_filter.mp ha).1
            have hbF : b∈F := (mem_filter.mp hb).1
            have hal := hkall a haF
            have hbl := hkall b hbF
            rcases hal with hal|hal <;> rcases hbl with hbl|hbl
            · omega
            · have hm : a∈fiber A k lk := mem_filter.mpr ⟨ha,hal⟩
              rw [hloeq] at hm
              have hmem : b∈fiber A j lj := mem_filter.mpr ⟨hb,hbiteq.mp (mem_filter.mp hm).2⟩
              rw [← hloeq] at hmem
              have h := (mem_filter.mp hmem).2
              omega
            · have hm : b∈fiber A k lk := mem_filter.mpr ⟨hb,hbl⟩
              rw [hloeq] at hm
              have hmem : a∈fiber A j lj := mem_filter.mpr ⟨ha,hbiteq.mpr (mem_filter.mp hm).2⟩
              rw [← hloeq] at hmem
              have h := (mem_filter.mp hmem).2
              omega
            · omega
         _ = 2 := by decide
  omega


theorem eight_positive_lower (A : Finset ℕ) (hp : ∀ a∈A,0<a) (hA : A.card=8) :
    7≤(cofactorSet A).card := by
  have hcard : (A.image valuations).card=A.card :=
    card_image_of_injOn (by intro a ha b hb h; exact valuations_inj (hp a ha).ne' (hp b hb).ne' h)
  have h := eight_shadow_bound (A.image valuations) (by omega)
  rw [shadow_of_valuations A hp] at h
  exact h.trans card_image_le

theorem eight_zero_lower (A : Finset ℕ) (hA : A.card=8) :
    7≤(cofactorSet A).card := by
  by_cases hz : 0∈A
  · let B := A.erase 0
    have hB : B.card=7 := by rw [card_erase_of_mem hz,hA]
    have hp : ∀ a∈B,0<a := by intro a ha; exact Nat.pos_of_ne_zero (ne_of_mem_erase ha)
    have hl := at_least_six B hp (by omega)
    have hsub : cofactorSet B ⊆ cofactorSet A := by
      intro z hz'
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hz'
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_of_mem_erase ha,mem_of_mem_erase hb⟩,rfl⟩
    have hzA : 0∈cofactorSet A := mem_image.mpr ⟨(0,0),mem_product.mpr ⟨hz,hz⟩,by decide⟩
    have hnB : 0∉cofactorSet B := by
      intro h
      obtain ⟨⟨a,b⟩,hab,he⟩ := mem_image.mp h
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      change a/a.gcd b=0 at he
      have ha' := hp a ha
      have hgpos : 0<a.gcd b := Nat.gcd_pos_of_pos_left _ ha'
      have hgle := Nat.gcd_le_left b ha'
      have hpos := Nat.div_pos hgle hgpos
      omega
    have h := card_le_card (insert_subset hzA hsub)
    rw [card_insert_of_notMem hnB] at h
    omega
  · exact eight_positive_lower A (by intro a ha; exact Nat.pos_of_ne_zero (by rintro rfl; exact hz ha)) hA

set_option maxRecDepth 10000 in
theorem eight_exact_positive :
    IsLeast {q : ℕ | ∃ A : Finset ℕ, (∀ a∈A,0<a) ∧ A.card=8 ∧ (cofactorSet A).card=q} 7 := by
  constructor
  · exact ⟨{2,3,4,6,9,12,18,27},by decide,by decide,by decide⟩
  · rintro q ⟨A,hp,hA,rfl⟩
    exact eight_positive_lower A hp hA

set_option maxRecDepth 10000 in
theorem eight_exact :
    IsLeast {q : ℕ | ∃ A : Finset ℕ, A.card=8 ∧ (cofactorSet A).card=q} 7 := by
  constructor
  · exact ⟨{2,3,4,6,9,12,18,27},by decide,by decide⟩
  · rintro q ⟨A,hA,rfl⟩
    exact eight_zero_lower A hA

#print axioms eight_shadow_bound
#print axioms eight_exact_positive
#print axioms eight_exact
#print axioms balanced_binary
#print axioms square_classes
#print axioms exclude_43
#print axioms profile8
#print axioms star_gap_budget
#print axioms exclude_33_42
end
end Erdos539Eight
