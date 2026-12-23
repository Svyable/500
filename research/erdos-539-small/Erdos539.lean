/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

open scoped BigOperators Pointwise
open Finset

namespace Erdos539Small

noncomputable section
open Classical

abbrev V (ι : Type*) := ι → ℤ

def pos {ι : Type*} (x : V ι) : V ι := fun i => max (x i) 0
def shadow {ι : Type*} (F : Finset (V ι)) : Finset (V ι) :=
  (F ×ˢ F).image (fun p => pos (p.1 - p.2))
def fiber {ι : Type*} (F : Finset (V ι)) (i : ι) (t : ℤ) : Finset (V ι) :=
  F.filter fun x => x i = t

lemma mem_shadow {ι : Type*} {F : Finset (V ι)} {x y : V ι}
    (hx : x ∈ F) (hy : y ∈ F) : pos (x - y) ∈ shadow F :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

lemma zero_mem_shadow {ι : Type*} {F : Finset (V ι)} (h : F.Nonempty) :
    0 ∈ shadow F := by
  obtain ⟨x,hx⟩ := h
  have h' := mem_shadow hx hx
  have hz : pos (0 : V ι) = 0 := by funext i; simp [pos]
  simpa only [sub_self,hz] using h'

lemma level_nonempty {ι : Type*} (F : Finset (V ι)) (i : ι) {t : ℤ}
    (ht : t ∈ F.image (fun x => x i)) : (fiber F i t).Nonempty := by
  obtain ⟨x,hx,he⟩ := mem_image.mp ht
  exact ⟨x, mem_filter.mpr ⟨hx,he⟩⟩

lemma shadow_fiber_subset {ι : Type*} (F : Finset (V ι)) (i : ι) (t : ℤ) :
    shadow (fiber F i t) ⊆ fiber (shadow F) i 0 := by
  intro z hz
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨hxF,hxt⟩ := mem_filter.mp hx
  obtain ⟨hyF,hyt⟩ := mem_filter.mp hy
  change x i = t at hxt
  change y i = t at hyt
  exact mem_filter.mpr ⟨mem_shadow hxF hyF, by simp [pos,hxt,hyt]⟩

lemma cross_bound {ι : Type*} (F : Finset (V ι)) (i : ι) {a b : ℤ}
    (ha : a ∈ F.image (fun x => x i)) (hb : b ∈ F.image (fun x => x i))
    (hab : b < a) :
    (fiber F i a).card + (fiber F i b).card - 1 ≤
      (fiber (shadow F) i 0).card * (fiber (shadow F) i (a-b)).card := by
  let A := fiber F i a
  let B := fiber F i b
  have hA : A.Nonempty := level_nonempty F i ha
  have hB : B.Nonempty := level_nonempty F i hb
  have low := cauchy_davenport_of_isAddTorsionFree hA hB.neg
  have hlow : A.card + B.card - 1 ≤ (A - B).card := by
    simpa [sub_eq_add_neg] using low
  refine hlow.trans ?_
  rw [← card_product]
  apply card_le_card_of_injOn (fun z => (pos (-z), pos z))
  · intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
    obtain ⟨hxF,hxa⟩ := mem_filter.mp hx
    obtain ⟨hyF,hyb⟩ := mem_filter.mp hy
    apply mem_product.mpr
    constructor
    · refine mem_filter.mpr ⟨?_,?_⟩
      · simpa only [neg_sub] using mem_shadow hyF hxF
      · simp [pos,hxa,hyb, max_eq_right (by omega : b-a ≤ 0)]
    · exact mem_filter.mpr ⟨mem_shadow hxF hyF, by simp [pos,hxa,hyb,max_eq_left (by omega : 0 ≤ a-b)]⟩
  · intro z _ w _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    funext j
    have e1 := congrFun h1 j
    have e2 := congrFun h2 j
    simp only [pos, Pi.neg_apply] at e1 e2
    omega

lemma levels_le_shadow_levels {ι : Type*} (F : Finset (V ι)) (i : ι) :
    (F.image (fun x => x i)).card ≤ ((shadow F).image (fun x => x i)).card := by
  let L := F.image (fun x => x i)
  by_cases hL : L.Nonempty
  · let t := L.min' hL
    have ht : t ∈ L := min'_mem _ _
    apply card_le_card_of_injOn (fun a : ℤ => a-t)
    · intro a ha
      have hta := min'_le L a ha
      obtain ⟨x,hx,hxa⟩ := mem_image.mp ha
      obtain ⟨y,hy,hyt⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨pos (x-y),mem_shadow hx hy,by simp [pos,hxa,hyt,max_eq_left (by omega : 0 ≤ a-t)]⟩
    · intro a _ b _ hab
      change a-t = b-t at hab
      omega
  · have h : L = ∅ := not_nonempty_iff_eq_empty.mp hL
    simp [L,h]

lemma level_budget {ι : Type*} (F : Finset (V ι)) (i : ι) {a b : ℤ}
    (ha : a ∈ F.image (fun x => x i)) (hb : b ∈ F.image (fun x => x i))
    (hab : b < a) :
    (fiber (shadow F) i 0).card + (fiber (shadow F) i (a-b)).card +
      (F.image (fun x => x i)).card ≤ (shadow F).card + 2 := by
  let D := shadow F
  let T := D.image (fun x => x i)
  have hF : F.Nonempty := by
    obtain ⟨x,hx,_⟩ := mem_image.mp ha
    exact ⟨x,hx⟩
  have h0 : (0 : ℤ) ∈ T := mem_image.mpr ⟨0,zero_mem_shadow hF,by simp⟩
  have hd : a-b ∈ T := by
    obtain ⟨x,hx,hxa⟩ := mem_image.mp ha
    obtain ⟨y,hy,hyb⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨pos (x-y),mem_shadow hx hy,by simp [pos,hxa,hyb,max_eq_left (by omega : 0 ≤ a-b)]⟩
  let R := D.filter (fun z => z i ≠ 0 ∧ z i ≠ a-b)
  have hTR : (T.erase 0).erase (a-b) ⊆ R.image (fun z => z i) := by
    intro t ht
    simp only [mem_erase] at ht
    obtain ⟨z,hz,hzt⟩ := mem_image.mp ht.2.2
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,by rw [hzt]; exact ⟨ht.2.1,ht.1⟩⟩,hzt⟩
  have hne : a-b ≠ 0 := by omega
  have hcard := card_le_card hTR |>.trans card_image_le
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne,hd⟩),card_erase_of_mem h0] at hcard
  have hsum : (fiber D i 0).card + (fiber D i (a-b)).card + R.card = D.card := by
    have h1 : fiber D i 0 ∪ fiber D i (a-b) ∪ R = D := by
      ext x
      simp only [fiber,R,mem_union,mem_filter]
      by_cases h0 : x i = 0 <;> by_cases h1 : x i = a-b <;> simp_all
    have hd1 : Disjoint (fiber D i 0) (fiber D i (a-b)) := by
      rw [disjoint_left]
      intro x hx hy
      have h0 := (mem_filter.mp hx).2
      have h1 := (mem_filter.mp hy).2
      omega
    have hd2 : Disjoint (fiber D i 0 ∪ fiber D i (a-b)) R := by
      rw [disjoint_left]
      intro x hx hy
      have hh := (mem_filter.mp hy).2
      rcases mem_union.mp hx with h | h
      · exact hh.1 (mem_filter.mp h).2
      · exact hh.2 (mem_filter.mp h).2
    calc _ = (fiber D i 0 ∪ fiber D i (a-b) ∪ R).card := by
              rw [card_union_of_disjoint hd2,card_union_of_disjoint hd1]
         _ = D.card := congrArg Finset.card h1
  have hlev := levels_le_shadow_levels F i
  have hT2 : 2 ≤ T.card := by
    have hsub : ({0,a-b} : Finset ℤ) ⊆ T := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact h0
      · exact hd
    have hh := card_le_card hsub
    simpa [hne,Ne.symm hne] using hh
  dsimp only [D,T] at hcard hsum hT2
  omega

lemma pair_sum_bound {α : Type*} (L : Finset α) (f : α → ℕ) (C : ℕ)
    (hr : 2 ≤ L.card)
    (hpair : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → f a + f b ≤ C) :
    2 * (∑ a ∈ L, f a) ≤ L.card * C := by
  let n := ∑ a ∈ L, f a
  let r := L.card
  have hrow : ∀ a ∈ L, (r-1)*f a + n ≤ (r-1)*C + f a := by
    intro a ha
    have hh : ∑ b ∈ L.erase a, (f a + f b) ≤ ∑ _ ∈ L.erase a, C := by
      apply sum_le_sum
      intro b hb
      exact hpair a ha b (mem_of_mem_erase hb) (Ne.symm (ne_of_mem_erase hb))
    rw [sum_add_distrib, sum_const, sum_const, card_erase_of_mem ha] at hh
    simp only [smul_eq_mul] at hh
    have he := sum_erase_add L f ha
    change (r - 1) * f a + ∑ b ∈ L.erase a, f b ≤ (r - 1) * C at hh
    change (∑ b ∈ L.erase a, f b) + f a = n at he
    omega
  have hs := sum_le_sum hrow
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,sum_const] at hs
  simp only [smul_eq_mul] at hs
  change (r-1)*n+r*n ≤ r*((r-1)*C)+n at hs
  have hpos : 0 < r-1 := by dsimp [r]; omega
  have hh : (r-1)*(2*n) ≤ (r-1)*(r*C) := by
    have he : r-1+1=r := by dsimp [r]; omega
    have hrn : r*n = (r-1)*n+n := by
      calc r*n = ((r-1)+1)*n := congrArg (fun x => x*n) he.symm
           _ = _ := by ring
    rw [hrn] at hs
    calc
      (r-1)*(2*n) = (r-1)*n+(r-1)*n := by ring
      _ ≤ r*((r-1)*C) := by omega
      _ = (r-1)*(r*C) := by ring
  exact Nat.le_of_mul_le_mul_left hh hpos


/-- A dimension-free two-sided profile bound for any nonconstant coordinate.
It combines the zero-shadow fiber with Cauchy-Davenport across distinct levels. -/
theorem fiber_profile {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hr : 2 ≤ (F.image (fun x => x i)).card) (B : ℕ)
    (hf : ∀ t ∈ F.image (fun x => x i), (fiber F i t).card ≤ B) :
    let r := (F.image (fun x => x i)).card
    let b := (fiber (shadow F) i 0).card
    let q := (shadow F).card
    1 ≤ b ∧ r + b ≤ q + 1 ∧ F.card ≤ r * B ∧
      2 * F.card ≤ r * (b * (q + 2 - r - b) + 1) := by
  dsimp only
  let L := F.image (fun x => x i)
  let r := L.card
  let b := (fiber (shadow F) i 0).card
  let q := (shadow F).card
  have hF : F.Nonempty := by
    by_contra hh
    have he := not_nonempty_iff_eq_empty.mp hh
    simp [he] at hr
  have hb : 1 ≤ b := by
    exact card_pos.mpr ⟨0,mem_filter.mpr ⟨zero_mem_shadow hF,by simp⟩⟩
  have hpair : ∀ a ∈ L, ∀ c ∈ L, c < a →
      (fiber F i a).card + (fiber F i c).card ≤ b * (q + 2 - r - b) + 1 := by
    intro a ha c hc hca
    have hbudget := level_budget F i ha hc hca
    change b + (fiber (shadow F) i (a-c)).card + r ≤ q+2 at hbudget
    have hcross := cross_bound F i ha hc hca
    change (fiber F i a).card + (fiber F i c).card - 1 ≤
      b * (fiber (shadow F) i (a-c)).card at hcross
    have hprod := Nat.mul_le_mul_left b (show (fiber (shadow F) i (a-c)).card ≤ q+2-r-b by omega)
    omega
  have hrb : r+b≤q+1 := by
    change 2 ≤ L.card at hr
    obtain ⟨a,ha,c,hc,hne⟩ := one_lt_card.mp (show 1 < L.card by omega)
    wlog hlt : c < a generalizing a c
    · exact this c hc a ha hne.symm (by omega)
    have hbudget := level_budget F i ha hc hlt
    have hpos : 1 ≤ (fiber (shadow F) i (a-c)).card := by
      obtain ⟨x,hx,hxa⟩ := mem_image.mp ha
      obtain ⟨y,hy,hyc⟩ := mem_image.mp hc
      exact card_pos.mpr ⟨pos (x-y),mem_filter.mpr ⟨mem_shadow hx hy,by simp [pos,hxa,hyc,max_eq_left (by omega : 0 ≤ a-c)]⟩⟩
    change b+(fiber (shadow F) i (a-c)).card+r≤q+2 at hbudget
    omega
  have hsum : F.card = ∑ a ∈ L, (fiber F i a).card :=
    card_eq_sum_card_image (fun x => x i) F
  have hfirst : F.card ≤ r*B := by
    rw [hsum]
    calc _ ≤ ∑ _ ∈ L, B := sum_le_sum hf
         _ = r*B := by simp [r]
  have hsecond := pair_sum_bound L (fun a => (fiber F i a).card) (b*(q+2-r-b)+1) hr
    (by intro a ha c hc hne
        rcases lt_or_gt_of_ne hne with h | h
        · rw [add_comm]; exact hpair c hc a ha h
        · exact hpair a ha c hc h)
  rw [← hsum] at hsecond
  exact ⟨hb,hrb,hfirst,hsecond⟩

lemma profile_numeric (q r b N : ℕ) (hq : q ≤ 5) (hr : 2 ≤ r) (hb : 1 ≤ b)
    (hbq : r+b ≤ q+1) (hfirst : N ≤ r*b)
    (hsecond : 2*N ≤ r*(b*(q+2-r-b)+1)) : N ≤ (if q=5 then 6 else q) := by
  have hr5 : r ≤ 5 := by omega
  have hb5 : b ≤ 4 := by omega
  interval_cases q <;> interval_cases r <;> interval_cases b <;> simp_all <;> omega

theorem small_shadow_bound {ι : Type*} (q : ℕ) (hq : q ≤ 5) :
    ∀ F : Finset (V ι), (shadow F).card ≤ q →
      F.card ≤ (if q = 5 then 6 else q) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro F hD
    by_cases hF : F.Nonempty
    · have hDpos : 0 < (shadow F).card := card_pos.mpr ⟨0,zero_mem_shadow hF⟩
      have hq1 : 1 ≤ q := by omega
      by_cases hsmall : F.card ≤ 1
      · split_ifs <;> omega
      obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < F.card by omega)
      have hex : ∃ i, x i ≠ y i := by
        by_contra hh
        apply hne
        funext i
        by_contra h
        exact hh ⟨i,h⟩
      obtain ⟨i,hi⟩ := hex
      let L := F.image (fun x => x i)
      let r := L.card
      let b := (fiber (shadow F) i 0).card
      have hr : 2 ≤ r := one_lt_card.mpr ⟨x i,mem_image_of_mem _ hx,y i,mem_image_of_mem _ hy,hi⟩
      have hpre := fiber_profile F i hr F.card (by intro t _; exact card_filter_le _ _)
      dsimp only at hpre
      change 1 ≤ b ∧ r+b ≤ (shadow F).card+1 ∧ _ ∧ _ at hpre
      have hb : b < q := by omega
      have hfib : ∀ t ∈ L, (fiber F i t).card ≤ b := by
        intro t _
        have hh := ih b hb (by omega) (fiber F i t)
          (card_le_card (shadow_fiber_subset F i t))
        simpa [show b ≠ 5 by omega] using hh
      have hh := fiber_profile F i hr b hfib
      dsimp only at hh
      change 1 ≤ b ∧ r+b ≤ (shadow F).card+1 ∧ F.card ≤ r*b ∧
        2*F.card ≤ r*(b*((shadow F).card+2-r-b)+1) at hh
      have hmul := Nat.mul_le_mul_left b
        (show (shadow F).card+2-r-b ≤ q+2-r-b by omega)
      have hb2 : 2*F.card≤r*(b*(q+2-r-b)+1) :=
        hh.2.2.2.trans (Nat.mul_le_mul_left r (by omega))
      have hfirst := hh.2.2.1
      have hbudget := hh.2.1
      have hb1 := hh.1
      exact profile_numeric q r b F.card hq hr hb1 (by omega) hfirst hb2
    · simp [not_nonempty_iff_eq_empty.mp hF]

def cofactorSet (A : Finset ℕ) : Finset ℕ :=
  (A ×ˢ A).image (fun p => p.1 / p.1.gcd p.2)

def valuations (a : ℕ) : V ℕ := fun p => (a.factorization p : ℤ)

lemma valuations_inj {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : valuations a = valuations b) : a=b := by
  apply Nat.eq_of_factorization_eq ha hb
  intro p
  exact_mod_cast (show (a.factorization p : ℤ) = (b.factorization p : ℤ) from congrFun h p)

lemma valuation_cofactor {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    valuations (a / a.gcd b) = pos (valuations a - valuations b) := by
  funext p
  simp only [valuations,pos,Pi.sub_apply,Nat.factorization_div (Nat.gcd_dvd_left a b),
    Nat.factorization_gcd ha hb,Finsupp.tsub_apply,Finsupp.inf_apply]
  omega

lemma shadow_of_valuations (A : Finset ℕ) (ha : ∀ a ∈ A, 0 < a) :
    shadow (A.image valuations) = (cofactorSet A).image valuations := by
  ext z
  constructor
  · intro hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨a,haA,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hbA,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨a/a.gcd b,mem_image.mpr ⟨(a,b),mem_product.mpr ⟨haA,hbA⟩,rfl⟩,
      valuation_cofactor (ha a haA).ne' (ha b hbA).ne'⟩
  · intro hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hn
    obtain ⟨haA,hbA⟩ := mem_product.mp hab
    rw [valuation_cofactor (ha a haA).ne' (ha b hbA).ne']
    exact mem_shadow (mem_image_of_mem _ haA) (mem_image_of_mem _ hbA)

theorem cofactor_small_bound (A : Finset ℕ) (ha : ∀ a ∈ A, 0 < a) (q : ℕ)
    (hq : q ≤ 5) (hQ : (cofactorSet A).card ≤ q) :
    A.card ≤ (if q=5 then 6 else q) := by
  have hcard : (A.image valuations).card = A.card :=
    card_image_of_injOn (by intro a haA b hbA h; exact valuations_inj (ha a haA).ne' (ha b hbA).ne' h)
  have h := small_shadow_bound q hq (A.image valuations)
    (by rw [shadow_of_valuations A ha]; exact card_image_le.trans hQ)
  rwa [hcard] at h

theorem at_least_five (A : Finset ℕ) (ha : ∀ a ∈ A, 0 < a) (hn : 5 ≤ A.card) :
    5 ≤ (cofactorSet A).card := by
  by_contra h
  have := cofactor_small_bound A ha 4 (by decide) (by omega)
  simp at this
  omega

theorem at_least_six (A : Finset ℕ) (ha : ∀ a ∈ A, 0 < a) (hn : 7 ≤ A.card) :
    6 ≤ (cofactorSet A).card := by
  by_contra h
  have := cofactor_small_bound A ha 5 (by decide) (by omega)
  simp at this
  omega

theorem attain_five : ∃ A : Finset ℕ, (∀ a ∈ A, 0 < a) ∧ A.card = 5 ∧
    (cofactorSet A).card = 5 := by
  exact ⟨{1,2,4,8,16}, by decide,by decide,by decide⟩

theorem attain_seven : ∃ A : Finset ℕ, (∀ a ∈ A, 0 < a) ∧ A.card = 7 ∧
    (cofactorSet A).card = 6 := by
  exact ⟨{2,3,4,6,9,12,18},by decide,by decide,by decide⟩

theorem h5_exact : IsLeast {q : ℕ | ∃ A : Finset ℕ, (∀ a ∈ A, 0 < a) ∧ A.card = 5 ∧
    (cofactorSet A).card = q} 5 := by
  refine ⟨attain_five, ?_⟩
  rintro q ⟨A,ha,hn,rfl⟩
  exact at_least_five A ha hn.ge

theorem h7_exact : IsLeast {q : ℕ | ∃ A : Finset ℕ, (∀ a ∈ A, 0 < a) ∧ A.card = 7 ∧
    (cofactorSet A).card = q} 6 := by
  refine ⟨attain_seven, ?_⟩
  rintro q ⟨A,ha,hn,rfl⟩
  exact at_least_six A ha hn.ge

#print axioms fiber_profile
#print axioms h5_exact
#print axioms h7_exact

end
end Erdos539Small
