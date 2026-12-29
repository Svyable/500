/-
Copyright 2026 Jaime Nistal. AI-assisted proof by Codex.
SPDX-License-Identifier: Apache-2.0
Coordinate initial-interval compression, actual integer fibres and projections.
Classical compression method: Green--Tao, arXiv:math/0511069v2, Lemma 2.8.
-/
module
public import SharpCore
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Finset.Max

@[expose] public section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option linter.unusedVariables false
namespace Erdos539Sharp

noncomputable section
open scoped Classical BigOperators Pointwise
variable {ι:Type}

abbrev ZVec (ι:Type) := ι→ℤ

def eraseCoord (i:ι) (x:ZVec ι) : ZVec ι :=
  fun j↦if j=i then 0 else x j

def putCoord (i:ι) (a:ℤ) (x:ZVec ι) : ZVec ι :=
  fun j↦if j=i then a else x j

def bases (F:Finset (ZVec ι)) (i:ι) : Finset (ZVec ι) :=
  F.image (eraseCoord i)

def zfiber (F:Finset (ZVec ι)) (i:ι) (u:ZVec ι) : Finset ℤ :=
  (F.filter fun x↦eraseCoord i x=u).image fun x↦x i

def compress (F:Finset (ZVec ι)) (i:ι) : Finset (ZVec ι) :=
  (bases F i).biUnion fun u↦
    (Finset.range (zfiber F i u).card).image fun (k:ℕ)↦putCoord i (k:ℤ) u

lemma erase_put (i:ι) (a:ℤ) (x:ZVec ι) :
    eraseCoord i (putCoord i a x)=eraseCoord i x := by
  funext j
  by_cases h:j=i <;> simp [eraseCoord,putCoord,h]

@[simp] lemma erase_erase (i:ι) (x:ZVec ι) :
    eraseCoord i (eraseCoord i x)=eraseCoord i x := by
  funext j
  by_cases h:j=i <;> simp [eraseCoord,h]

@[simp] lemma put_erase (i:ι) (x:ZVec ι) :
    putCoord i (x i) (eraseCoord i x)=x := by
  funext j
  by_cases h:j=i
  · subst j; simp [putCoord]
  · simp [putCoord,eraseCoord,h]

lemma erase_add (i:ι) (x y:ZVec ι) :
    eraseCoord i (x+y)=eraseCoord i x+eraseCoord i y := by
  funext j
  by_cases h:j=i <;> simp [eraseCoord,h]

lemma eq_of_erase_eq_and_eval {i:ι} {x y:ZVec ι}
    (h:eraseCoord i x=eraseCoord i y) (hi:x i=y i) : x=y := by
  funext j
  by_cases hj:j=i
  · simpa [hj] using hi
  · simpa [eraseCoord,hj] using congrFun h j

lemma mem_zfiber {F:Finset (ZVec ι)} {i:ι} {u:ZVec ι} {a:ℤ} :
    a∈zfiber F i u ↔ ∃ x∈F,eraseCoord i x=u ∧ x i=a := by
  constructor
  · intro h
    obtain ⟨x,hx,ha⟩ := Finset.mem_image.mp h
    exact ⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2,ha⟩
  · rintro ⟨x,hx,he,ha⟩
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,he⟩,ha⟩

lemma zfiber_nonempty {F:Finset (ZVec ι)} {i:ι} {u:ZVec ι}
    (hu:u∈bases F i) : (zfiber F i u).Nonempty := by
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hu
  exact ⟨x i,mem_zfiber.mpr ⟨x,hx,he,rfl⟩⟩

lemma base_fixed {F:Finset (ZVec ι)} {i:ι} {u:ZVec ι}
    (hu:u∈bases F i) : eraseCoord i u=u := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
  exact erase_erase _ _

lemma mem_compress {F:Finset (ZVec ι)} {i:ι} {x:ZVec ι} :
    x∈compress F i ↔ eraseCoord i x∈bases F i ∧
      0≤x i ∧ x i<(zfiber F i (eraseCoord i x)).card := by
  constructor
  · intro hx
    obtain ⟨u,hu,hk⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨k,hk',rfl⟩ := Finset.mem_image.mp hk
    have he : eraseCoord i (putCoord i (k:ℤ) u)=u :=
      (erase_put _ _ _).trans (base_fixed hu)
    rw [he]
    exact ⟨hu,by simp [putCoord],by
      simpa [putCoord] using (show (k:ℤ)<(zfiber F i u).card by
        exact_mod_cast Finset.mem_range.mp hk')⟩
  · rintro ⟨hu,hx,hcard⟩
    let k := (x i).toNat
    have hk : (k:ℤ)=x i := Int.toNat_of_nonneg hx
    apply Finset.mem_biUnion.mpr
    refine ⟨eraseCoord i x,hu,Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr ?_,?_⟩⟩
    · exact_mod_cast (show (k:ℤ)<(zfiber F i (eraseCoord i x)).card by rwa [hk])
    · rw [hk,put_erase]

lemma bases_compress (F:Finset (ZVec ι)) (i:ι) :
    bases (compress F i) i=bases F i := by
  ext u
  constructor
  · intro hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    exact (mem_compress.mp hx).1
  · intro hu
    let x := putCoord i 0 u
    have he : eraseCoord i x=u := (erase_put _ _ _).trans (base_fixed hu)
    refine Finset.mem_image.mpr ⟨x,?_,he⟩
    apply mem_compress.mpr
    rw [he]
    refine ⟨hu,by simp [x,putCoord],?_⟩
    simpa [x,putCoord] using (show (0:ℤ)<(zfiber F i u).card by
      exact_mod_cast (zfiber_nonempty hu).card_pos)

lemma zfiber_card_eq (F:Finset (ZVec ι)) (i:ι) (u:ZVec ι) :
    (zfiber F i u).card=(F.filter fun x↦eraseCoord i x=u).card := by
  unfold zfiber
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  exact eq_of_erase_eq_and_eval ((Finset.mem_filter.mp hx).2.trans
    (Finset.mem_filter.mp hy).2.symm) he

lemma sum_zfiber_cards (F:Finset (ZVec ι)) (i:ι) :
    F.card=∑ u∈bases F i,(zfiber F i u).card := by
  simp_rw [zfiber_card_eq]
  exact Finset.card_eq_sum_card_fiberwise
    (fun x hx↦Finset.mem_image.mpr ⟨x,hx,rfl⟩)

lemma zfiber_compress {F:Finset (ZVec ι)} {i:ι} {u:ZVec ι} (hu:u∈bases F i) :
    zfiber (compress F i) i u=
      (Finset.range (zfiber F i u).card).image Int.ofNat := by
  ext a
  rw [mem_zfiber]
  constructor
  · rintro ⟨x,hx,he,ha⟩
    obtain ⟨_,hn,hlt⟩ := mem_compress.mp hx
    rw [he,ha] at hlt
    rw [ha] at hn
    exact Finset.mem_image.mpr ⟨a.toNat,Finset.mem_range.mpr (by
      exact_mod_cast (show (a.toNat:ℤ)<(zfiber F i u).card by rwa [Int.toNat_of_nonneg hn])),
      Int.toNat_of_nonneg hn⟩
  · intro ha
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ha
    let x := putCoord i (k:ℤ) u
    have he : eraseCoord i x=u := (erase_put _ _ _).trans (base_fixed hu)
    refine ⟨x,?_,he,by simp [x,putCoord]⟩
    apply mem_compress.mpr
    rw [he]
    exact ⟨hu,by simp [x,putCoord],by
      simpa [x,putCoord] using (show (k:ℤ)<(zfiber F i u).card by
        exact_mod_cast Finset.mem_range.mp hk)⟩

lemma compress_card (F:Finset (ZVec ι)) (i:ι) : (compress F i).card=F.card := by
  rw [sum_zfiber_cards (compress F i) i,sum_zfiber_cards F i,bases_compress]
  apply Finset.sum_congr rfl
  intro u hu
  have hinj : Function.Injective Int.ofNat := fun a b h ↦ Int.ofNat_inj.mp h
  rw [zfiber_compress hu,Finset.card_image_of_injective _ hinj,Finset.card_range]

-- Elementary ordered sumset lower bound.
lemma scalar_sum_card (A B:Finset ℤ) (hA:A.Nonempty) (hB:B.Nonempty) :
    A.card+B.card≤(A+B).card+1 := by
  let a := A.max' hA
  let b := B.min' hB
  let S := A.image fun x↦x+b
  let T := B.image fun y↦a+y
  have ha : a∈A := Finset.max'_mem _ _
  have hb : b∈B := Finset.min'_mem _ _
  have hS : S⊆A+B := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_add.mpr ⟨x,hx,b,hb,rfl⟩
  have hT : T⊆A+B := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_add.mpr ⟨a,ha,y,hy,rfl⟩
  have hI : S∩T={a+b} := by
    ext z
    constructor
    · intro hz
      obtain ⟨hs,ht⟩ := Finset.mem_inter.mp hz
      obtain ⟨x,hx,hxz⟩ := Finset.mem_image.mp hs
      obtain ⟨y,hy,hyz⟩ := Finset.mem_image.mp ht
      have hx' : x≤a := Finset.le_max' _ _ hx
      have hy' : b≤y := Finset.min'_le _ _ hy
      apply Finset.mem_singleton.mpr
      omega
    · intro hz
      have hh := Finset.mem_singleton.mp hz
      subst z
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨a,ha,rfl⟩,
        Finset.mem_image.mpr ⟨b,hb,rfl⟩⟩
  have hs : S.card=A.card := Finset.card_image_of_injective _ (fun _ _ h↦add_right_cancel h)
  have ht : T.card=B.card := Finset.card_image_of_injective _ (fun _ _ h↦add_left_cancel h)
  have hu := Finset.card_le_card (Finset.union_subset hS hT)
  have hc := Finset.card_union_add_card_inter S T
  rw [hs,ht,hI,Finset.card_singleton] at hc
  omega

lemma zfiber_add_subset (A B:Finset (ZVec ι)) (i:ι) (u v:ZVec ι) :
    zfiber A i u+zfiber B i v⊆zfiber (A+B) i (u+v) := by
  intro a ha
  obtain ⟨b,hb,c,hc,rfl⟩ := Finset.mem_add.mp ha
  obtain ⟨x,hx,hex,hxi⟩ := mem_zfiber.mp hb
  obtain ⟨y,hy,hey,hyi⟩ := mem_zfiber.mp hc
  exact mem_zfiber.mpr ⟨x+y,Finset.mem_add.mpr ⟨x,hx,y,hy,rfl⟩,
    by rw [erase_add,hex,hey],by simp [hxi,hyi]⟩

lemma compress_add_subset (A B:Finset (ZVec ι)) (i:ι) :
    compress A i+compress B i⊆compress (A+B) i := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨hxu,hxi,hxc⟩ := mem_compress.mp hx
  obtain ⟨hyu,hyi,hyc⟩ := mem_compress.mp hy
  let u := eraseCoord i x
  let v := eraseCoord i y
  have hbase : u+v∈bases (A+B) i := by
    obtain ⟨a,ha,hea⟩ := Finset.mem_image.mp hxu
    obtain ⟨b,hb,heb⟩ := Finset.mem_image.mp hyu
    exact Finset.mem_image.mpr ⟨a+b,Finset.mem_add.mpr ⟨a,ha,b,hb,rfl⟩,
      by rw [erase_add,hea,heb]⟩
  have hcard := scalar_sum_card (zfiber A i u) (zfiber B i v)
    (zfiber_nonempty hxu) (zfiber_nonempty hyu)
  have hsub := Finset.card_le_card (zfiber_add_subset A B i u v)
  apply mem_compress.mpr
  rw [erase_add]
  refine ⟨hbase,by change 0≤x i+y i;omega,?_⟩
  change x i+y i<(zfiber (A+B) i (u+v)).card
  change x i<(zfiber A i u).card at hxc
  change y i<(zfiber B i v).card at hyc
  omega

lemma compress_add_card (A B:Finset (ZVec ι)) (i:ι) :
    (compress A i+compress B i).card≤(A+B).card := by
  have h := Finset.card_le_card (compress_add_subset A B i)
  rwa [compress_card] at h

def DownAt (F:Finset (ZVec ι)) (j:ι) : Prop :=
  (∀ x∈F,0≤x j) ∧
  (∀ x∈F,∀ a:ℤ,0≤a→a≤x j→putCoord j a x∈F)

lemma compress_down (F:Finset (ZVec ι)) (i:ι) : DownAt (compress F i) i := by
  constructor
  · intro x hx
    exact (mem_compress.mp hx).2.1
  · intro x hx a ha hax
    obtain ⟨hb,hn,hc⟩ := mem_compress.mp hx
    apply mem_compress.mpr
    rw [erase_put]
    exact ⟨hb,by simp [putCoord,ha],by simp [putCoord];omega⟩

lemma erase_put_other {i j:ι} (h:i≠j) (a:ℤ) (x:ZVec ι) :
    eraseCoord i (putCoord j a x)=putCoord j a (eraseCoord i x) := by
  funext k
  by_cases hi:k=i
  · subst k; simp [eraseCoord,putCoord,h]
  · by_cases hj:k=j <;> simp [eraseCoord,putCoord,hi,hj,h.symm]

lemma fibre_down_subset {F:Finset (ZVec ι)} {i j:ι} (hij:i≠j)
    (hD:DownAt F j) {u:ZVec ι} {a:ℤ} (ha:0≤a) (hau:a≤u j) :
    zfiber F i u⊆zfiber F i (putCoord j a u) := by
  intro t ht
  obtain ⟨x,hx,he,hxt⟩ := mem_zfiber.mp ht
  have huj : x j=u j := by
    simpa [eraseCoord,hij.symm] using congrFun he j
  have hnew := hD.2 x hx a ha (by rwa [huj])
  exact mem_zfiber.mpr ⟨putCoord j a x,hnew,
    by rw [erase_put_other hij,he],by simp [putCoord,hij,hxt]⟩

lemma compress_down_other {F:Finset (ZVec ι)} {i j:ι} (hij:i≠j)
    (hD:DownAt F j) : DownAt (compress F i) j := by
  constructor
  · intro x hx
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp (mem_compress.mp hx).1
    have hh := congrFun he j
    have h : x j=u j := by simpa [eraseCoord,hij.symm] using hh.symm
    rw [h]
    exact hD.1 u hu
  · intro x hx a ha hax
    obtain ⟨hb,hn,hc⟩ := mem_compress.mp hx
    let u := eraseCoord i x
    have huj : u j=x j := by simp [u,eraseCoord,hij.symm]
    have hnewbase : putCoord j a u∈bases F i := by
      obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hb
      have hwj : w j=u j := by simpa [u,eraseCoord,hij.symm] using congrFun he j
      have hw' := hD.2 w hw a ha (by rw [hwj,huj];exact hax)
      exact Finset.mem_image.mpr ⟨putCoord j a w,hw',by rw [erase_put_other hij,he]⟩
    have hsub := Finset.card_le_card (fibre_down_subset (u:=u) (a:=a) hij hD ha (by rwa [huj]))
    apply mem_compress.mpr
    rw [erase_put_other hij]
    refine ⟨hnewbase,by simpa [putCoord,hij] using hn,?_⟩
    simp [putCoord,hij]
    change x i<(zfiber F i (putCoord j a u)).card
    exact hc.trans_le (by exact_mod_cast hsub)

def mask (I:Finset ι) (x:ZVec ι) : ZVec ι :=
  fun j↦if j∈I then x j else 0

lemma mask_erase (I:Finset ι) (i:ι) (x:ZVec ι) :
    mask I (eraseCoord i x)=eraseCoord i (mask I x) := by
  funext j
  by_cases hi:j=i <;> by_cases hI:j∈I <;> simp [mask,eraseCoord,hi,hI]

lemma mask_eq_of_erase {I:Finset ι} {i:ι} (hi:i∉I) {x y:ZVec ι}
    (h:eraseCoord i x=eraseCoord i y) : mask I x=mask I y := by
  funext j
  by_cases hI:j∈I
  · have hj:j≠i := by intro e;exact hi (e ▸ hI)
    simpa [mask,hI,eraseCoord,hj] using congrFun h j
  · simp [mask,hI]

lemma compress_mask_card (F:Finset (ZVec ι)) (i:ι) (I:Finset ι) :
    ((compress F i).image (mask I)).card≤(F.image (mask I)).card := by
  by_cases hi:i∈I
  · have hsub : (compress F i).image (mask I)⊆compress (F.image (mask I)) i := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hb,hn,hc⟩ := mem_compress.mp hx
      let u := eraseCoord i x
      have hbase : mask I u∈bases (F.image (mask I)) i := by
        obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hb
        exact Finset.mem_image.mpr ⟨mask I y,Finset.mem_image.mpr ⟨y,hy,rfl⟩,
          by rw [←mask_erase,he]⟩
      have hfib : zfiber F i u⊆zfiber (F.image (mask I)) i (mask I u) := by
        intro t ht
        obtain ⟨y,hy,he,hyi⟩ := mem_zfiber.mp ht
        exact mem_zfiber.mpr ⟨mask I y,Finset.mem_image.mpr ⟨y,hy,rfl⟩,
          by rw [←mask_erase,he],by simp [mask,hi,hyi]⟩
      apply mem_compress.mpr
      rw [←mask_erase]
      refine ⟨hbase,by simpa [mask,hi] using hn,?_⟩
      simp [mask,hi]
      exact hc.trans_le (by exact_mod_cast Finset.card_le_card hfib)
    have h := Finset.card_le_card hsub
    rwa [compress_card] at h
  · apply Finset.card_le_card
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp (mem_compress.mp hx).1
    exact Finset.mem_image.mpr ⟨y,hy,mask_eq_of_erase hi he⟩

end
end Erdos539Sharp
