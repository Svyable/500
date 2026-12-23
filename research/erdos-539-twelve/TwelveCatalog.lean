/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ProjectedCrossBudget
import ElevenComplete
open Finset Erdos539Small Erdos539Eight Erdos539Nine Erdos539Resilience
namespace Erdos539Twelve
noncomputable section
open Classical
def cap12 (b : ℕ) : ℕ := if b=8 then 10 else Erdos539Eleven.cap b
lemma small_shadow_bound_eight {ι : Type*} (F : Finset (V ι)) (q : ℕ)
    (hq : q≤8) (hD : (shadow F).card≤q) : F.card≤cap12 q := by
  by_cases he : q=8
  · subst q
    simp [cap12]
    by_contra! h
    obtain ⟨U,hUF,hU⟩ := exists_subset_card_eq (s:=F) (n:=11) (by omega)
    have h := Erdos539Eleven.eleven_shadow_bound U hU
    have h' := card_le_card (shadow_mono hUF)
    omega
  · simpa [cap12,he] using Erdos539Eleven.small_shadow_bound_seven F q (by omega) hD

lemma profile_full_numeric (r b : ℕ) (hr : 2≤r) (hb : 1≤b)
    (hrb : r+b≤10) (hs : 12≤r*cap12 b)
    (hp : 24≤r*(b*(11-r-b)+1)) :
    (r=2 ∧ b=5) ∨
    (r=2 ∧ b=6) ∨
    (r=2 ∧ b=7) ∨
    (r=3 ∧ b=4) ∨
    (r=3 ∧ b=5) ∨
    (r=3 ∧ b=6) ∨
    (r=3 ∧ b=7) ∨
    (r=4 ∧ b=3) ∨
    (r=4 ∧ b=4) ∨
    (r=4 ∧ b=5) ∨
    (r=4 ∧ b=6) ∨
    (r=5 ∧ b=3) ∨
    (r=5 ∧ b=4) ∨
    (r=5 ∧ b=5) ∨
    (r=6 ∧ b=2) ∨
    (r=6 ∧ b=3) ∨
    (r=6 ∧ b=4) ∨
    (r=7 ∧ b=2) ∨
    (r=7 ∧ b=3) ∨
    (r=8 ∧ b=2) := by
  have hr8 : r≤9 := by omega
  have hb8 : b≤8 := by omega
  interval_cases r <;> interval_cases b <;> simp_all [cap12,Erdos539Eleven.cap]

lemma profile12 {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.card=12) (hD : (shadow F).card≤9)
    (hr : 2≤(levels F i).card) :
    let r := (levels F i).card
    let b := (fiber (shadow F) i 0).card
    (r=2 ∧ b=5) ∨
    (r=2 ∧ b=6) ∨
    (r=2 ∧ b=7) ∨
    (r=3 ∧ b=4) ∨
    (r=3 ∧ b=5) ∨
    (r=3 ∧ b=6) ∨
    (r=3 ∧ b=7) ∨
    (r=4 ∧ b=3) ∨
    (r=4 ∧ b=4) ∨
    (r=4 ∧ b=5) ∨
    (r=4 ∧ b=6) ∨
    (r=5 ∧ b=3) ∨
    (r=5 ∧ b=4) ∨
    (r=5 ∧ b=5) ∨
    (r=6 ∧ b=2) ∨
    (r=6 ∧ b=3) ∨
    (r=6 ∧ b=4) ∨
    (r=7 ∧ b=2) ∨
    (r=7 ∧ b=3) ∨
    (r=8 ∧ b=2) := by
  dsimp only
  let L := levels F i
  let r := L.card
  let b := (fiber (shadow F) i 0).card
  have hrr : 2≤r := hr
  have hp := fiber_profile F i hr F.card (by intro t _; exact card_filter_le _ _)
  dsimp only at hp
  change 1≤b ∧ r+b≤(shadow F).card+1 ∧ _ ∧ _ at hp
  have hb8 : b≤8 := by omega
  have hf : ∀ t∈L,(fiber F i t).card≤cap12 b :=
    fun t _=>small_shadow_bound_eight _ b hb8 (card_le_card (shadow_fiber_subset F i t))
  have hh := fiber_profile F i hr _ hf
  dsimp only at hh
  change 1≤b ∧ r+b≤(shadow F).card+1 ∧ F.card≤r*cap12 b ∧
    2*F.card≤r*(b*((shadow F).card+2-r-b)+1) at hh
  apply profile_full_numeric r b hr hh.1 (by omega) (by omega)
  have he := Nat.mul_le_mul_left b (show (shadow F).card+2-r-b≤11-r-b by omega)
  have h2 := hh.2.2.2.trans (Nat.mul_le_mul_left r (Nat.add_le_add_right he 1))
  omega

def vectors (r cap total : ℕ) : List (List ℕ) :=
  match r with
  | 0 => [[]]
  | r+1 => (List.range (min cap total)).flatMap fun n=>
      (vectors r cap (total-(n+1))).map (fun l=>(n+1)::l)
lemma vectors_complete (l : List ℕ) (c t : ℕ)
    (hpos : ∀ x∈l,1≤x ∧ x≤c) (hsum : l.sum≤t) :
    l∈vectors l.length c t := by
  induction l generalizing t with
  | nil => simp [vectors]
  | cons x xs ih =>
    have hx := hpos x (by simp)
    have htail : ∀ y∈xs,1≤y ∧ y≤c := fun y hy=>hpos y (by simp [hy])
    simp only [List.sum_cons] at hsum
    simp only [List.length_cons,vectors]
    apply List.mem_flatMap.mpr
    refine ⟨x-1,List.mem_range.mpr (by omega),?_⟩
    apply List.mem_map.mpr
    refine ⟨xs,ih _ htail (by omega),?_⟩
    simp [show x-1+1=x by omega]
lemma range_map_sum (r : ℕ) (s : ℕ→ℕ) :
    ((List.range r).map s).sum=∑ j∈Finset.range r,s j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]
    simp

def checkCatalog (r b : ℕ) : Bool :=
  (vectors r (cap12 b) 12).all fun S=>
    if S.sum=12 ∧ 2≤S.getD 0 0 ∧ 2≤S.getD (r-1) 0 then
      (vectors r 9 9).all fun G=>
        if G.getD 0 0=b &&
          (List.range r).all (fun a=>(List.range a).all fun c=>
            decide (S.getD a 0+S.getD c 0-1≤b*G.getD (a-c) 0))
        then catalog.contains (S,b) else true
    else true
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma checkCatalog_2_5 : checkCatalog 2 5=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma checkCatalog_2_6 : checkCatalog 2 6=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma checkCatalog_2_7 : checkCatalog 2 7=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma checkCatalog_3_4 : checkCatalog 3 4=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma checkCatalog_3_5 : checkCatalog 3 5=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma checkCatalog_3_6 : checkCatalog 3 6=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma checkCatalog_3_7 : checkCatalog 3 7=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma checkCatalog_4_3 : checkCatalog 4 3=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma checkCatalog_4_4 : checkCatalog 4 4=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma checkCatalog_4_5 : checkCatalog 4 5=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma checkCatalog_4_6 : checkCatalog 4 6=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma checkCatalog_5_3 : checkCatalog 5 3=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma checkCatalog_5_4 : checkCatalog 5 4=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma checkCatalog_5_5 : checkCatalog 5 5=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma checkCatalog_6_2 : checkCatalog 6 2=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma checkCatalog_6_3 : checkCatalog 6 3=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma checkCatalog_6_4 : checkCatalog 6 4=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma checkCatalog_7_2 : checkCatalog 7 2=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma checkCatalog_7_3 : checkCatalog 7 3=true := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
lemma checkCatalog_8_2 : checkCatalog 8 2=true := by decide +kernel

set_option maxHeartbeats 0 in
theorem catalog_numeric (r b : ℕ) (s g : ℕ→ℕ)
    (hp : (r=2 ∧ b=5) ∨
    (r=2 ∧ b=6) ∨
    (r=2 ∧ b=7) ∨
    (r=3 ∧ b=4) ∨
    (r=3 ∧ b=5) ∨
    (r=3 ∧ b=6) ∨
    (r=3 ∧ b=7) ∨
    (r=4 ∧ b=3) ∨
    (r=4 ∧ b=4) ∨
    (r=4 ∧ b=5) ∨
    (r=4 ∧ b=6) ∨
    (r=5 ∧ b=3) ∨
    (r=5 ∧ b=4) ∨
    (r=5 ∧ b=5) ∨
    (r=6 ∧ b=2) ∨
    (r=6 ∧ b=3) ∨
    (r=6 ∧ b=4) ∨
    (r=7 ∧ b=2) ∨
    (r=7 ∧ b=3) ∨
    (r=8 ∧ b=2))
    (hs : ∑ j∈Finset.range r,s j=12)
    (hg : ∑ j∈Finset.range r,g j≤9)
    (hg0 : g 0=b)
    (hpos : ∀ j<r,1≤s j ∧ s j≤cap12 b ∧ 1≤g j)
    (hcross : ∀ a<r,∀ c<a,s a+s c-1≤b*g (a-c))
    (hfirst : 2≤s 0) (hlast : 2≤s (r-1)) :
    ((List.range r).map s,b)∈catalog := by
  have hcheck : checkCatalog r b=true := by
    rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · obtain ⟨rfl,rfl⟩ := h; exact checkCatalog_2_5
    · obtain ⟨rfl,rfl⟩ := h; exact checkCatalog_2_6
    · obtain ⟨rfl,rfl⟩ := h; exact checkCatalog_2_7
    · obtain ⟨rfl,rfl⟩ := h; exact checkCatalog_3_4
    · obtain ⟨rfl,rfl⟩ := h; exact checkCatalog_3_5
    · obtain ⟨rfl,rfl⟩ := h; exact checkCatalog_3_6
    · obtain ⟨rfl,rfl⟩ := h; exact checkCatalog_3_7
    · obtain ⟨rfl,rfl⟩ := h; exact checkCatalog_4_3
    · obtain ⟨rfl,rfl⟩ := h; exact checkCatalog_4_4
    · obtain ⟨rfl,rfl⟩ := h; exact checkCatalog_4_5
    · obtain ⟨rfl,rfl⟩ := h; exact checkCatalog_4_6
    · obtain ⟨rfl,rfl⟩ := h; exact checkCatalog_5_3
    · obtain ⟨rfl,rfl⟩ := h; exact checkCatalog_5_4
    · obtain ⟨rfl,rfl⟩ := h; exact checkCatalog_5_5
    · obtain ⟨rfl,rfl⟩ := h; exact checkCatalog_6_2
    · obtain ⟨rfl,rfl⟩ := h; exact checkCatalog_6_3
    · obtain ⟨rfl,rfl⟩ := h; exact checkCatalog_6_4
    · obtain ⟨rfl,rfl⟩ := h; exact checkCatalog_7_2
    · obtain ⟨rfl,rfl⟩ := h; exact checkCatalog_7_3
    · obtain ⟨rfl,rfl⟩ := h; exact checkCatalog_8_2

  let S := (List.range r).map s
  let G := (List.range r).map g
  have hSr : S.length=r := by simp [S]
  have hGr : G.length=r := by simp [G]
  have hSs : S.sum=12 := (range_map_sum r s).trans hs
  have hGs : G.sum≤9 := (range_map_sum r g).trans_le hg
  have hSm : S∈vectors r (cap12 b) 12 := by
    rw [←hSr]
    apply vectors_complete
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact ⟨(hpos j (List.mem_range.mp hj)).1, (hpos j (List.mem_range.mp hj)).2.1⟩
    · exact hSs.le
  have hGm : G∈vectors r 9 9 := by
    rw [←hGr]
    apply vectors_complete
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      have hpos' := (hpos j (List.mem_range.mp hj)).2.2
      have hle : g j≤∑ j∈Finset.range r,g j :=
        single_le_sum (fun _ _=>Nat.zero_le _) (mem_range.mpr (List.mem_range.mp hj))
      exact ⟨hpos',hle.trans hg⟩
    · exact hGs
  have hSget (j : ℕ) (hj : j<r) : S.getD j 0=s j := by
    simp [S,List.getD_eq_getElem?_getD,hj]
  have hGget (j : ℕ) (hj : j<r) : G.getD j 0=g j := by
    simp [G,List.getD_eq_getElem?_getD,hj]
  have hr : 2≤r := by rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
  unfold checkCatalog at hcheck
  have h := List.all_eq_true.mp hcheck S hSm
  have hguard : S.sum=12 ∧ 2≤S.getD 0 0 ∧ 2≤S.getD (r-1) 0 := by
    rw [hSget 0 (by omega),hSget (r-1) (by omega)]
    exact ⟨hSs,hfirst,hlast⟩
  rw [ite_eq_left hguard] at h
  have hh := List.all_eq_true.mp h G hGm
  have hguard2 : (decide (G.getD 0 0=b) && (List.range r).all (fun a=>
       (List.range a).all fun c=>decide (S.getD a 0+S.getD c 0-1≤b*G.getD (a-c) 0)))=true := by
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨by rw [hGget 0 (by omega),hg0],?_⟩
    apply List.all_eq_true.mpr
    intro a ha
    have ha' := List.mem_range.mp ha
    apply List.all_eq_true.mpr
    intro c hc
    have hc' := List.mem_range.mp hc
    apply decide_eq_true
    rw [hSget a ha',hSget c (by omega),hGget (a-c) (by omega)]
    exact hcross a ha' c hc'
  rw [ite_eq_left hguard2] at hh
  exact List.contains_iff_mem.mp hh

lemma hist_extremes {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.card=12) (hD : (shadow F).card≤9) (hr : 2≤(levels F i).card) :
    2≤hist F i 0 ∧ 2≤hist F i ((levels F i).card-1) := by
  let L := levels F i
  have hL : 2≤L.card := hr
  let o := L.orderIsoOfFin rfl
  let a : Fin L.card := ⟨0,by omega⟩
  let b : Fin L.card := ⟨L.card-1,by omega⟩
  have hab : a<b := by change 0<L.card-1; omega
  have hlt : (o a).val<(o b).val := o.strictMono hab
  have hbound (t : ℤ) (ht : t∈L) : (o a).val≤t ∧ t≤(o b).val := by
    let j := o.symm ⟨t,ht⟩
    have h1 : a≤j := by change 0≤j.val; omega
    have h2 : j≤b := by change j.val≤L.card-1; have := j.isLt; omega
    have h1' := o.monotone h1
    have h2' := o.monotone h2
    rw [o.apply_symm_apply] at h1' h2'
    exact ⟨h1',h2'⟩
  have h := extreme_fibres_lower 11 9 Erdos539Eleven.eleven_shadow_bound F (by omega) hD i
    (o a).val (o b).val (o a).property (o b).property hlt hbound
  have ha := hist_fiber F i (o a).property
  have hb := hist_fiber F i (o b).property
  rw [rankIn_at L a] at ha
  rw [rankIn_at L b] at hb
  change hist F i 0=_ at ha
  change hist F i (L.card-1)=_ at hb
  rw [ha,hb]
  omega

theorem coordinate_catalog {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.card=12) (hD : (shadow F).card≤9)
    (hr : 2≤(levels F i).card) :
    ((List.range (levels F i).card).map (hist F i),(fiber (shadow F) i 0).card)∈catalog := by
  have hFn : F.Nonempty := card_pos.mp (by omega)
  have he := twelve_gap_levels F i hF hD hr
  have hp := profile12 F i hF hD hr
  dsimp only at hp
  have hb : (fiber (shadow F) i 0).card≤8 := by
    rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
  have hex := hist_extremes F i hF hD hr
  apply catalog_numeric _ _ (hist F i) (gapHist F i) hp
  · rw [hist_sum,hF]
  · rw [← he,gapHist_sum]; exact hD
  · exact gapHist_zero F i hFn
  · intro j hj
    refine ⟨hist_positive F i hj,?_,?_⟩
    · let L := levels F i
      let a := (L.orderIsoOfFin rfl) ⟨j,hj⟩
      have hh := hist_fiber F i a.property
      rw [rankIn_at L ⟨j,hj⟩] at hh
      rw [hh]
      exact small_shadow_bound_eight _ _ hb (card_le_card (shadow_fiber_subset F i a.val))
    · change 1≤hist (shadow F) i j
      exact hist_positive _ _ (by change j<(gaps F i).card; rwa [he])
  · intro a ha c hc
    exact hist_cross F i hFn he ha hc
  · exact hex.1
  · exact hex.2


#print axioms coordinate_catalog
end
end Erdos539Twelve
