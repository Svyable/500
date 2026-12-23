/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import GapTableSpine
open scoped Pointwise
open Finset Erdos539Small Erdos539Eight
namespace Erdos539Stack
noncomputable section
open Classical

/-- A unique positive shadow locks two distinct levels into reverse
order on every coordinate that varies in the higher fiber. -/
lemma unique_shadow_stack {ι : Type*} (F : Finset (V ι)) (i j : ι)
    {a t : ℤ} (hlt : t<a)
    (hcard : (fiber (shadow F) i (a-t)).card=1)
    (hv : ∃ u∈fiber F i a, ∃ v∈fiber F i a, u j≠v j)
    {x y : V ι} (hx : x∈fiber F i a) (hy : y∈fiber F i t) :
    x j ≤ y j := by
  obtain ⟨u,hu,v,hv',hne⟩ := hv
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
  obtain ⟨z,hz⟩ := card_eq_one.mp hcard
  have h1 := hmem x hxF hxa
  have h2 := hmem x' hx'F hx'a
  rw [hz,mem_singleton] at h1 h2
  have h := congrFun (h1.trans h2.symm) j
  change max (x j-y j) 0 = max (x' j-y j) 0 at h
  omega

/-- An actual point simultaneously minimizing i and maximizing j
injects all j levels into the zero-i shadow. -/
theorem corner_zero_budget {ι : Type*} (F : Finset (V ι)) (i j : ι)
    {x : V ι} (hx : x∈F)
    (hmin : ∀ y∈F,x i≤y i) (hmax : ∀ y∈F,y j≤x j) :
    (F.image (fun y=>y j)).card ≤ (fiber (shadow F) i 0).card := by
  let L := F.image (fun y=>y j)
  have hrep : ∀ t∈L,∃ y∈F,y j=t := fun t ht=>mem_image.mp ht
  let f (t : ℤ) : V ι := if ht : t∈L then (hrep t ht).choose else x
  have hf (t : ℤ) (ht : t∈L) : f t∈F ∧ f t j=t := by
    simpa only [f,dite_eq_left ht] using (hrep t ht).choose_spec
  apply card_le_card_of_injOn (fun t=>pos (x-f t))
  · intro t ht
    have h := hf t ht
    exact mem_filter.mpr ⟨mem_shadow hx h.1,by
      simp [pos,max_eq_right (sub_nonpos.mpr (hmin _ h.1))]⟩
  · intro s hs t ht he
    have h1 := hf s hs
    have h2 := hf t ht
    have hj := congrFun he j
    change max (x j-f s j) 0=max (x j-f t j) 0 at hj
    rw [max_eq_left (sub_nonneg.mpr (hmax _ h1.1)),
        max_eq_left (sub_nonneg.mpr (hmax _ h2.1)),h1.2,h2.2] at hj
    omega

/-- If every ordered pair of occupied levels has a unique positive
shadow, and every fiber varies in a common coordinate j, the number
of j levels is paid wholly by the zero-i budget. -/
theorem stacked_zero_budget {ι : Type*} (F : Finset (V ι)) (i j : ι)
    (hF : F.Nonempty)
    (huniq : ∀ a∈F.image (fun w=>w i), ∀ t∈F.image (fun w=>w i),
      t<a → (fiber (shadow F) i (a-t)).card=1)
    (hv : ∀ a∈F.image (fun w=>w i),
      ∃ u∈fiber F i a, ∃ v∈fiber F i a,u j≠v j) :
    (F.image (fun y=>y j)).card ≤ (fiber (shadow F) i 0).card := by
  let L := F.image (fun w=>w i)
  have hL : L.Nonempty := hF.image _
  let a := L.min' hL
  have ha : a∈L := min'_mem _ _
  let J := (fiber F i a).image (fun w=>w j)
  have hJ : J.Nonempty := (level_nonempty F i ha).image _
  obtain ⟨x,hx,hxj⟩ := mem_image.mp (max'_mem J hJ)
  obtain ⟨hxF,hxi⟩ := mem_filter.mp hx
  apply corner_zero_budget F i j hxF
  · intro y hy
    rw [hxi]
    exact min'_le L _ (mem_image_of_mem _ hy)
  · intro y hy
    have hyL : y i∈L := mem_image_of_mem _ hy
    have hyi := min'_le L _ hyL
    rcases eq_or_lt_of_le hyi with he|hlt
    · rw [hxj]
      have hyf : y∈fiber F i a := mem_filter.mpr ⟨hy,he.symm⟩
      exact le_max' J (y j) (mem_image_of_mem _ hyf)
    · exact unique_shadow_stack F i j hlt (huniq _ hyL _ ha hlt) (hv _ hyL)
        (mem_filter.mpr ⟨hy,rfl⟩) hx

/-- Distinct minima across the stacked fibers plus one extra level
at their top give a strict zero-budget lower bound. -/
theorem stacked_zero_budget_strict {ι : Type*} (F : Finset (V ι)) (i j : ι)
    (hF : F.Nonempty)
    (huniq : ∀ a∈F.image (fun w=>w i), ∀ t∈F.image (fun w=>w i),
      t<a → (fiber (shadow F) i (a-t)).card=1)
    (hv : ∀ a∈F.image (fun w=>w i),
      ∃ u∈fiber F i a, ∃ v∈fiber F i a,u j≠v j) :
    (F.image (fun y=>y i)).card+1 ≤ (fiber (shadow F) i 0).card := by
  let L := F.image (fun x => x i)
  have hL : L.Nonempty := hF.image _
  let a := L.min' hL
  have ha : a∈L := min'_mem _ _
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
    have h := unique_shadow_stack F i j hlt (huniq t ht s hs hlt) (hv t ht) hu hv'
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
  have hb := stacked_zero_budget F i j hF huniq hv
  change T.card≤_ at hb
  change L.card+1≤_
  have hpos := card_pos.mpr ⟨w j,hwT⟩
  omega

/-- Two disjoint translated copies of a constant-coordinate fiber
must both fit in the ordinary cross-difference set. -/
lemma constant_fiber_double_cost {ι : Type*} (A B : Finset (V ι)) (j : ι)
    {x y : V ι} (hx : x∈A) (hy : y∈A) (hxy : x j≠y j)
    (hconst : ∀ u∈B, ∀ v∈B,u j=v j) :
    2*B.card≤(A-B).card := by
  let U := B.image (fun z=>x-z)
  let W := B.image (fun z=>y-z)
  have hU : U.card=B.card := card_image_of_injOn (fun _ _ _ _ h=>sub_right_inj.mp h)
  have hW : W.card=B.card := card_image_of_injOn (fun _ _ _ _ h=>sub_right_inj.mp h)
  have hd : Disjoint U W := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨u,hu,hu'⟩ := mem_image.mp hz
    obtain ⟨v,hv,hv'⟩ := mem_image.mp hz'
    have h := congrFun (hu'.trans hv'.symm) j
    change x j-u j=y j-v j at h
    have := hconst u hu v hv
    omega
  have hs : U∪W⊆A-B := by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      exact mem_sub.mpr ⟨x,hx,u,hu,rfl⟩
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      exact mem_sub.mpr ⟨y,hy,u,hu,rfl⟩
  have h := card_le_card hs
  rw [card_union_of_disjoint hd,hU,hW] at h
  omega

/-- A singleton positive-gap budget forces common variation across
all sufficiently large fibers, then charges it to the zero budget. -/
theorem uniform_cross_budget {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.Nonempty)
    (huniq : ∀ a∈F.image (fun w=>w i), ∀ t∈F.image (fun w=>w i),
      t<a → (fiber (shadow F) i (a-t)).card=1)
    (hsize : ∀ a∈F.image (fun w=>w i),
      (fiber (shadow F) i 0).card<2*(fiber F i a).card)
    {a : ℤ} (ha : a∈F.image (fun w=>w i)) (ha2 : 2≤(fiber F i a).card) :
    (F.image (fun y=>y i)).card+1 ≤ (fiber (shadow F) i 0).card := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1<(fiber F i a).card by omega)
  have hj : ∃ j,x j≠y j := by
    by_contra! h
    exact hxy (funext h)
  obtain ⟨j,hj⟩ := hj
  apply stacked_zero_budget_strict F i j hF huniq
  intro t ht
  by_cases he : t=a
  · subst t; exact ⟨x,hx,y,hy,hj⟩
  by_contra! hconst
  have hlo := constant_fiber_double_cost (fiber F i a) (fiber F i t) j hx hy hj hconst
  have hsz := hsize t ht
  rcases lt_or_gt_of_ne he with hlt|hlt
  · have h := cross_diff_card F i hlt
    rw [huniq a ha t ht hlt] at h
    omega
  · have h := cross_diff_card F i hlt
    rw [huniq t ht a ha hlt, cross_diff_symm] at h
    omega

/-- Slicing a difference set by a coordinate on which A is constant
pays one copy of A (minus one) for each occupied B level. -/
theorem constant_slice_lower {ι : Type*} (A B : Finset (V ι)) (j : ι)
    (hA : A.Nonempty) (c : ℤ) (hc : ∀ x∈A,x j=c) :
    B.card+(A.card-1)*(B.image (fun y=>y j)).card ≤ (A-B).card := by
  let L := B.image (fun y=>y j)
  let D := A-B
  let T := D.image (fun z=>z j)
  let G := L.image (fun t=>c-t)
  have hg : G⊆T := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,hyj⟩ := mem_image.mp ht
    obtain ⟨x,hx⟩ := hA
    exact mem_image.mpr ⟨x-y,mem_sub.mpr ⟨x,hx,y,hy,rfl⟩,by
      change x j-y j=c-t
      rw [hc x hx,hyj]⟩
  have hsub (t : ℤ) (ht : t∈L) :
      (A.card-1)+(fiber B j t).card ≤ (fiber D j (c-t)).card := by
    have hB := level_nonempty B j ht
    have hlow := cauchy_davenport_of_isAddTorsionFree hA hB.neg
    have hlow' : A.card+(fiber B j t).card-1 ≤ (A-fiber B j t).card := by
      simpa [sub_eq_add_neg] using hlow
    have hsubset : A-fiber B j t ⊆ fiber D j (c-t) := by
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
      obtain ⟨hyB,hyj⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_sub.mpr ⟨x,hx,y,hyB,rfl⟩,by
        change x j-y j=c-t
        rw [hc x hx,hyj]⟩
    have h := hlow'.trans (card_le_card hsubset)
    have := card_pos.mpr hA
    omega
  have hsum := sum_le_sum (s:=L) (fun t ht=>hsub t ht)
  have hLsum : B.card=∑ t∈L,(fiber B j t).card :=
    card_eq_sum_card_image (fun y=>y j) B
  have hDsum : D.card=∑ t∈T,(fiber D j t).card :=
    card_eq_sum_card_image (fun y=>y j) D
  have hGsum : (∑ t∈G,(fiber D j t).card)=∑ t∈L,(fiber D j (c-t)).card := by
    dsimp [G]
    rw [sum_image]
    intro x _ y _ he
    change c-x=c-y at he
    omega
  have hle := sum_le_sum_of_subset_of_nonneg hg
    (f:=fun t=>(fiber D j t).card) (by intro t _ _; exact Nat.zero_le _)
  rw [hGsum,←hDsum] at hle
  rw [sum_add_distrib, sum_const, nsmul_eq_mul,←hLsum] at hsum
  change B.card+(A.card-1)*L.card≤D.card
  calc
    B.card+(A.card-1)*L.card = L.card*(A.card-1)+B.card := by ac_rfl
    _ ≤ ∑ t∈L,(fiber D j (c-t)).card := hsum
    _ ≤ D.card := hle

/-- A repeated coordinate plus another level forces strictly more
cross differences than the constant-slice invoice. -/
theorem repeated_slice_cost {ι : Type*} (A B : Finset (V ι)) (j : ι)
    (hB : B.Nonempty) {x y w : V ι}
    (hx : x∈A) (hy : y∈A) (hw : w∈A) (hxy : x≠y)
    (heq : x j=y j) (hne : w j≠x j) :
    B.card+(B.image (fun z=>z j)).card+1≤(A-B).card := by
  let A0 : Finset (V ι) := {x,y}
  have hA0 : A0.Nonempty := ⟨x,by simp [A0]⟩
  have hcard : A0.card=2 := by simp [A0,hxy]
  have hc : ∀ z∈A0,z j=x j := by
    intro z hz
    simp only [A0,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · rfl
    · exact heq.symm
  have hlo := constant_slice_lower A0 B j hA0 (x j) hc
  rw [hcard] at hlo
  simp only [Nat.reduceSub,Nat.one_mul] at hlo
  have hs : A0-B⊆A-B := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
    have ha' : a∈A := by
      simp only [A0,mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl <;> assumption
    exact mem_sub.mpr ⟨a,ha',b,hb,rfl⟩
  let L := B.image (fun z=>z j)
  have hL : L.Nonempty := hB.image _
  have hex : ∃ z∈A-B,z∉A0-B := by
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · obtain ⟨b,hb,hbj⟩ := mem_image.mp (max'_mem L hL)
      refine ⟨w-b,mem_sub.mpr ⟨w,hw,b,hb,rfl⟩,?_⟩
      intro hz
      obtain ⟨a,ha,u,hu,he⟩ := mem_sub.mp hz
      have hf := congrFun he j
      change a j-u j=w j-b j at hf
      rw [hc a ha] at hf
      have hbu : u j≤b j := by
        rw [hbj]
        exact le_max' L _ (mem_image_of_mem _ hu)
      omega
    · obtain ⟨b,hb,hbj⟩ := mem_image.mp (min'_mem L hL)
      refine ⟨w-b,mem_sub.mpr ⟨w,hw,b,hb,rfl⟩,?_⟩
      intro hz
      obtain ⟨a,ha,u,hu,he⟩ := mem_sub.mp hz
      have hf := congrFun he j
      change a j-u j=w j-b j at hf
      rw [hc a ha] at hf
      have hbu : b j≤u j := by
        rw [hbj]
        exact min'_le L _ (mem_image_of_mem _ hu)
      omega
  obtain ⟨z,hz,hzn⟩ := hex
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,by
    intro he; exact hzn (he.symm ▸ hz)⟩)
  omega

/-- A stack with at least k+1 different values in each fiber costs
at least k times its number of fibers, plus the top endpoint. -/
theorem stacked_zero_budget_layers {ι : Type*} (F : Finset (V ι)) (i j : ι)
    (hF : F.Nonempty) (k : ℕ) (hk : 0<k)
    (huniq : ∀ a∈F.image (fun w=>w i), ∀ t∈F.image (fun w=>w i),
      t<a → (fiber (shadow F) i (a-t)).card=1)
    (hlevels : ∀ t∈F.image (fun w=>w i),
      k+1≤((fiber F i t).image (fun w=>w j)).card) :
    k*(F.image (fun y=>y i)).card+1 ≤ (fiber (shadow F) i 0).card := by
  let L := F.image (fun x=>x i)
  let T := F.image (fun x=>x j)
  let J (t : ℤ) := (fiber F i t).image (fun w=>w j)
  have hL : L.Nonempty := hF.image _
  let a := L.min' hL
  have ha : a∈L := min'_mem _ _
  have hJ (t : ℤ) (ht : t∈L) : (J t).Nonempty :=
    (level_nonempty F i ht).image _
  let M (t : ℤ) := if ht : t∈L then (J t).max' (hJ t ht) else 0
  have hM (t : ℤ) (ht : t∈L) : M t∈J t := by
    simp only [M,dite_eq_left ht]
    exact max'_mem _ _
  have hmax (t : ℤ) (ht : t∈L) (z : ℤ) (hz : z∈J t) : z≤M t := by
    simp only [M,dite_eq_left ht]
    exact le_max' _ _ hz
  let K (t : ℤ) := (J t).erase (M t)
  have hK (t : ℤ) (ht : t∈L) : k≤(K t).card := by
    have h := hlevels t ht
    change k+1≤(J t).card at h
    dsimp [K]
    rw [card_erase_of_mem (hM t ht)]
    omega
  have hv : ∀ t∈L,∃ u∈fiber F i t,∃ v∈fiber F i t,u j≠v j := by
    intro t ht
    have hc := hlevels t ht
    obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp (show 1<(J t).card by change k+1≤(J t).card at hc; omega)
    obtain ⟨x,hx,hxj⟩ := mem_image.mp hu
    obtain ⟨y,hy,hyj⟩ := mem_image.mp hv
    exact ⟨x,hx,y,hy,by rw [hxj,hyj]; exact hne⟩
  have hstack (s t : ℤ) (hs : s∈L) (ht : t∈L) (hlt : s<t) :
      ∀ u∈K t,∀ v∈J s,u<v := by
    intro u hu v hv'
    obtain ⟨x,hx,hxj⟩ := mem_image.mp (mem_of_mem_erase hu)
    obtain ⟨y,hy,hyj⟩ := mem_image.mp hv'
    obtain ⟨z,hz,hzj⟩ := mem_image.mp (hM t ht)
    have hl := hmax t ht u (mem_of_mem_erase hu)
    have hn := ne_of_mem_erase hu
    have h := unique_shadow_stack F i j hlt (huniq t ht s hs hlt) (hv t ht) hz hy
    omega
  have hd : (L : Set ℤ).PairwiseDisjoint K := by
    intro s hs t ht hn
    apply disjoint_left.mpr
    intro z hz hz'
    rcases lt_or_gt_of_ne hn with hlt|hlt
    · exact (lt_irrefl z) (hstack s t hs ht hlt z hz' z (mem_of_mem_erase hz))
    · exact (lt_irrefl z) (hstack t s ht hs hlt z hz z (mem_of_mem_erase hz'))
  have hMT : M a∈T := by
    obtain ⟨x,hx,hxj⟩ := mem_image.mp (hM a ha)
    exact mem_image.mpr ⟨x,(mem_filter.mp hx).1,hxj⟩
  have hsub : L.biUnion K⊆T.erase (M a) := by
    intro z hz
    obtain ⟨t,ht,hzt⟩ := mem_biUnion.mp hz
    obtain ⟨x,hx,hxj⟩ := mem_image.mp (mem_of_mem_erase hzt)
    refine mem_erase.mpr ⟨?_,mem_image.mpr ⟨x,(mem_filter.mp hx).1,hxj⟩⟩
    by_cases he : t=a
    · subst t; exact ne_of_mem_erase hzt
    · exact ne_of_lt (hstack a t ha ht (lt_of_le_of_ne (min'_le L _ ht) (Ne.symm he)) z hzt (M a) (hM a ha))
  have hcard := card_le_card hsub
  rw [card_biUnion hd,card_erase_of_mem hMT] at hcard
  have hsum := sum_le_sum (s:=L) (f:=fun _=>k) (g:=fun t=>(K t).card) hK
  rw [sum_const,nsmul_eq_mul] at hsum
  have hbudget := stacked_zero_budget F i j hF huniq hv
  change T.card≤_ at hbudget
  have hpos := card_pos.mpr ⟨M a,hMT⟩
  change k*L.card+1≤_
  have hs : L.card*k≤T.card-1 := hsum.trans hcard
  have ht : L.card*k+1≤T.card := by omega
  rw [Nat.mul_comm k L.card]
  exact ht.trans hbudget

/-- Triple fibers with singleton positive shadows either pay at least
two zero levels per fiber plus one, or already exceed five cross
differences. In particular four triples cannot have zero budget 5. -/
theorem triple_stack_budget {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.Nonempty)
    (hr : 2≤(F.image (fun w=>w i)).card)
    (hb : (fiber (shadow F) i 0).card≤5)
    (huniq : ∀ a∈F.image (fun w=>w i), ∀ t∈F.image (fun w=>w i),
      t<a → (fiber (shadow F) i (a-t)).card=1)
    (hf : ∀ a∈F.image (fun w=>w i),(fiber F i a).card=3) :
    2*(F.image (fun w=>w i)).card+1≤(fiber (shadow F) i 0).card := by
  let L := F.image (fun w=>w i)
  have hL : L.Nonempty := hF.image _
  obtain ⟨a,ha⟩ := hL
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1<(fiber F i a).card by rw [hf a ha]; decide)
  have hj : ∃ j,x j≠y j := by
    by_contra! h
    exact hxy (funext h)
  obtain ⟨j,hj⟩ := hj
  have hcross (s t : ℤ) (hs : s∈L) (ht : t∈L) (hne : s≠t) :
      (fiber F i s-fiber F i t).card≤5 := by
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have h := cross_diff_card F i hlt
      rw [huniq t ht s hs hlt,mul_one,cross_diff_symm] at h
      exact h.trans hb
    · have h := cross_diff_card F i hlt
      rw [huniq s hs t ht hlt,mul_one] at h
      exact h.trans hb
  have hv : ∀ t∈L,∃ u∈fiber F i t,∃ v∈fiber F i t,u j≠v j := by
    intro t ht
    by_cases he : t=a
    · subst t; exact ⟨x,hx,y,hy,hj⟩
    by_contra! hconst
    have hlo := constant_fiber_double_cost (fiber F i a) (fiber F i t) j hx hy hj hconst
    have hh := hcross a t ha ht (Ne.symm he)
    rw [hf t ht] at hlo
    omega
  apply stacked_zero_budget_layers F i j hF 2 (by decide) huniq
  intro t ht
  by_contra! hsmall
  have hcard := hf t ht
  have hni : ¬Set.InjOn (fun z : V ι=>z j) (fiber F i t) := by
    intro he
    have h := card_image_of_injOn he
    omega
  unfold Set.InjOn at hni
  push Not at hni
  obtain ⟨u,hu,v,hv',heq,hne⟩ := hni
  obtain ⟨r,hr',s,hs',hrs⟩ := hv t ht
  have hw : ∃ w∈fiber F i t,w j≠u j := by
    by_cases he : r j=u j
    · exact ⟨s,hs',by omega⟩
    · exact ⟨r,hr',he⟩
  obtain ⟨w,hw,hwu⟩ := hw
  have hother : ∃ t'∈L,t'≠t := by
    by_contra! h
    have hs : L⊆{t} := by intro z hz; simp [h z hz]
    have hh := card_le_card hs
    simp at hh
    change 2≤L.card at hr
    omega
  obtain ⟨t',ht',htne⟩ := hother
  obtain ⟨p,hp,q,hq,hpq⟩ := hv t' ht'
  have htwo : 2≤((fiber F i t').image (fun z=>z j)).card := by
    have hsub : ({p j,q j}:Finset ℤ)⊆(fiber F i t').image (fun z=>z j) := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_image_of_mem _ hp
      · exact mem_image_of_mem _ hq
    have hh := card_le_card hsub
    simpa [hpq] using hh
  have hlo := repeated_slice_cost (fiber F i t) (fiber F i t') j
    (level_nonempty F i ht') hu hv' hw hne heq hwu
  have hhi := hcross t t' ht ht' htne.symm
  rw [hf t' ht'] at hlo
  omega

#print axioms unique_shadow_stack
#print axioms corner_zero_budget
#print axioms stacked_zero_budget
#print axioms stacked_zero_budget_strict
#print axioms constant_fiber_double_cost
#print axioms uniform_cross_budget
#print axioms constant_slice_lower
#print axioms repeated_slice_cost
#print axioms stacked_zero_budget_layers
#print axioms triple_stack_budget
end
end Erdos539Stack
