/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import DeletionResilience
open Finset Erdos539Small Erdos539Eight Erdos539Nine Erdos539Resilience
namespace Erdos539Eleven
noncomputable section
open Classical

def cap (b : ℕ) : ℕ := if b=7 then 8 else if b=6 then 7 else if b=5 then 6 else b

lemma small_shadow_bound_seven {ι : Type*} (F : Finset (V ι)) (q : ℕ)
    (hq : q≤7) (hD : (shadow F).card≤q) : F.card≤cap q := by
  by_cases he : q=7
  · subst q
    simp [cap]
    by_contra! h
    obtain ⟨U,hUF,hU⟩ := exists_subset_card_eq (s:=F) (n:=9) (by omega)
    have h := nine_shadow_bound U hU
    have h' := card_le_card (shadow_mono hUF)
    omega
  · simpa [cap,he] using small_shadow_bound_six F q (by omega) hD

lemma profile_numeric (r b : ℕ) (hr : 2≤r) (hb : 1≤b)
    (hrb : r+b≤9) (hs : 11≤r*cap b)
    (hp : 22≤r*(b*(10-r-b)+1)) :
    (r=2 ∧ b=5) ∨ (r=2 ∧ b=6) ∨ (r=3 ∧ b=4) ∨ (r=3 ∧ b=5) ∨
    (r=4 ∧ b=3) ∨ (r=4 ∧ b=4) ∨ (r=4 ∧ b=5) ∨ (r=5 ∧ b=3) ∨
    (r=5 ∧ b=4) ∨ (r=6 ∧ b=2) ∨ (r=6 ∧ b=3) := by
  have hr8 : r≤8 := by omega
  have hb7 : b≤7 := by omega
  interval_cases r <;> interval_cases b <;> simp_all [cap]

lemma profile11 {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.card=11) (hD : (shadow F).card≤8)
    (hr : 2≤(levels F i).card) :
    let r := (levels F i).card
    let b := (fiber (shadow F) i 0).card
    (r=2 ∧ b=5) ∨ (r=2 ∧ b=6) ∨ (r=3 ∧ b=4) ∨ (r=3 ∧ b=5) ∨
    (r=4 ∧ b=3) ∨ (r=4 ∧ b=4) ∨ (r=4 ∧ b=5) ∨ (r=5 ∧ b=3) ∨
    (r=5 ∧ b=4) ∨ (r=6 ∧ b=2) ∨ (r=6 ∧ b=3) := by
  dsimp only
  let L := levels F i
  let r := L.card
  let b := (fiber (shadow F) i 0).card
  have hrr : 2≤r := hr
  have hp := fiber_profile F i hr F.card (by intro t _; exact card_filter_le _ _)
  dsimp only at hp
  change 1≤b ∧ r+b≤(shadow F).card+1 ∧ _ ∧ _ at hp
  have hb7 : b≤7 := by omega
  have hf : ∀ t∈L, (fiber F i t).card≤cap b :=
    fun t _=>small_shadow_bound_seven _ b hb7 (card_le_card (shadow_fiber_subset F i t))
  have hh := fiber_profile F i hr _ hf
  dsimp only at hh
  change 1≤b ∧ r+b≤(shadow F).card+1 ∧ F.card≤r*cap b ∧
    2*F.card≤r*(b*((shadow F).card+2-r-b)+1) at hh
  apply profile_numeric r b hr hh.1 (by omega) (by omega)
  have he := Nat.mul_le_mul_left b (show (shadow F).card+2-r-b≤10-r-b by omega)
  have h2 := hh.2.2.2.trans (Nat.mul_le_mul_left r (Nat.add_le_add_right he 1))
  omega

/-- A pair of distinct fibres has to account for what the other fibres
could not possibly contain. -/
lemma pair_count_lower {ι : Type*} (F : Finset (V ι)) (i : ι) (c : ℕ)
    (hf : ∀ t∈levels F i,(fiber F i t).card≤c)
    {x y : ℤ} (hx : x∈levels F i) (hy : y∈levels F i) (hne : x≠y) :
    F.card≤(fiber F i x).card+(fiber F i y).card+
      ((levels F i).card-2)*c := by
  let L := levels F i
  have hs : F.card=∑ t∈L,(fiber F i t).card := card_eq_sum_card_image _ _
  have hy' : y∈L.erase x := mem_erase.mpr ⟨hne.symm,hy⟩
  have h1 := sum_erase_add L (fun t=>(fiber F i t).card) hx
  have h2 := sum_erase_add (L.erase x) (fun t=>(fiber F i t).card) hy'
  have h3 := sum_le_sum (s:=(L.erase x).erase y)
    (f:=fun t=>(fiber F i t).card) (g:=fun _=>c)
    (fun t ht=>hf t (mem_of_mem_erase (mem_of_mem_erase ht)))
  have hxL : x∈L := hx
  simp only [sum_const,nsmul_eq_mul,card_erase_of_mem hy',card_erase_of_mem hxL] at h3
  rw [show L.card-1-1=L.card-2 by omega] at h3
  change (∑ t∈(L.erase x).erase y,(fiber F i t).card)≤(L.card-2)*c at h3
  change F.card≤(fiber F i x).card+(fiber F i y).card+(L.card-2)*c
  omega

theorem eleven_gap_levels {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.card=11) (hD : (shadow F).card≤8)
    (hr : 2≤(levels F i).card) : (gaps F i).card=(levels F i).card := by
  let L := levels F i
  let G := gaps F i
  let b := (fiber (shadow F) i 0).card
  let r := L.card
  have hrr : 2≤r := hr
  have hFn : F.Nonempty := card_pos.mp (by omega)
  have hG0 : (0:ℤ)∈G := mem_image.mpr ⟨0,zero_mem_shadow hFn,by simp⟩
  have hl := levels_le_shadow_levels F i
  change r≤G.card at hl
  by_contra! hneq
  change G.card≠r at hneq
  have hmore : r+1≤G.card := by omega
  have hp := profile11 F i hF hD hr
  dsimp only at hp
  change (r=2 ∧ b=5) ∨ (r=2 ∧ b=6) ∨ (r=3 ∧ b=4) ∨ (r=3 ∧ b=5) ∨
    (r=4 ∧ b=3) ∨ (r=4 ∧ b=4) ∨ (r=4 ∧ b=5) ∨ (r=5 ∧ b=3) ∨
    (r=5 ∧ b=4) ∨ (r=6 ∧ b=2) ∨ (r=6 ∧ b=3) at hp
  have hGsum := all_gap_budget F i hFn (G.erase 0) (by rfl)
  have hGsize := sum_le_sum (s:=G.erase 0) (f:=fun _=>1)
    (g:=fun t=>(fiber (shadow F) i t).card)
    (by intro t ht; exact gap_fiber_pos F i (mem_of_mem_erase ht))
  simp only [sum_const,smul_eq_mul,card_erase_of_mem hG0,mul_one] at hGsize
  change b+∑ t∈G.erase 0,(fiber (shadow F) i t).card≤(shadow F).card at hGsum
  have hBG : b+G.card≤9 := by omega
  by_cases h2 : r=2
  · obtain ⟨a,c,hne,he⟩ := card_eq_two.mp h2
    have hsort : ∃ a c : ℤ, c<a∧L={a,c} := by
      rcases lt_or_gt_of_ne hne with h|h
      · exact ⟨c,a,h,by rw [he]; ext z; simp [or_comm]⟩
      · exact ⟨a,c,h,he⟩
    obtain ⟨a,c,hlt,heL⟩ := hsort
    have hsub : G⊆{0,a-c} := by
      intro g hg
      obtain ⟨z,hz,hzi⟩ := mem_image.mp hg
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      have hxi : x i∈L := mem_image_of_mem _ hx
      have hyi : y i∈L := mem_image_of_mem _ hy
      rw [heL,mem_insert,mem_singleton] at hxi hyi
      rw [← hzi]
      simp only [pos,Pi.sub_apply,mem_insert,mem_singleton]
      rcases hxi with h|h <;> rcases hyi with h'|h' <;> omega
    have hh := card_le_card hsub
    simp [show (0:ℤ)≠a-c by omega] at hh
    omega
  by_cases hsmall : (r=3∧b=4)∨(r=4∧b=3)
  · have hb4 : b≤4 := by omega
    have hf : ∀ t∈L,(fiber F i t).card≤b := fun t _=>by
      have h := small_shadow_bound b (by omega) (fiber F i t) (card_le_card (shadow_fiber_subset F i t))
      simpa [show b≠5 by omega] using h
    have hmin : ∀ g∈G.erase 0,2≤(fiber (shadow F) i g).card := by
      intro g hg
      obtain ⟨z,hz,hzi⟩ := mem_image.mp (mem_of_mem_erase hg)
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      have ha : x i∈L := mem_image_of_mem _ hx
      have hc : y i∈L := mem_image_of_mem _ hy
      have hn := ne_of_mem_erase hg
      change max (x i-y i) 0=g at hzi
      have hlt : y i<x i := by omega
      have he : x i-y i=g := by omega
      have hh := pair_count_lower F i b hf ha hc hlt.ne'
      rw [hF] at hh
      change 11≤_+_+(r-2)*b at hh
      have hcross := cross_bound F i ha hc hlt
      rw [he] at hcross
      change _≤b*(fiber (shadow F) i g).card at hcross
      rcases hsmall with ⟨hr,hb⟩|⟨hr,hb⟩ <;> rw [hr,hb] at hh <;> rw [hb] at hcross <;> omega
    have hh := sum_le_sum (s:=G.erase 0) (f:=fun _=>2) hmin
    simp only [sum_const,smul_eq_mul,card_erase_of_mem hG0] at hh
    omega
  have hrb : r+b≥8 := by rcases hp with h|h|h|h|h|h|h|h|h|h|h <;> omega
  have hsingle : ∀ g∈G.erase 0,(fiber (shadow F) i g).card≤1 := by
    intro g hg
    have hh := gap_budget_one F i hFn hg
    change b+_+G.card≤_ at hh
    omega
  have hpair : ∀ a∈L,∀ c∈L,a≠c→(fiber F i a).card+(fiber F i c).card≤b+1 := by
    intro a ha c hc hne
    wlog hlt : c<a generalizing a c
    · rw [add_comm]; exact this c hc a ha hne.symm (by omega)
    have hg : a-c∈G.erase 0 := mem_erase.mpr ⟨by omega,by
      simpa [max_eq_left (by omega : 0≤a-c)] using mem_gap F i ha hc⟩
    have hh := cross_bound F i ha hc hlt
    have hm := Nat.mul_le_mul_left b (hsingle (a-c) hg)
    change _≤b*(fiber (shadow F) i (a-c)).card at hh
    simp only [mul_one] at hm
    omega
  have hh := pair_sum_bound L (fun t=>(fiber F i t).card) (b+1) hr hpair
  have hsum : F.card=∑ t∈L,(fiber F i t).card := card_eq_sum_card_image _ _
  rw [← hsum,hF] at hh
  change 22≤r*(b+1) at hh
  rcases hp with h|h|h|h|h|h|h|h|h|h|h <;> obtain ⟨hr',hb'⟩ := h <;> rw [hr',hb'] at hh <;> omega

def catalog : List (List ℕ × ℕ) := [
  ([5, 6], 5),
  ([5, 6], 6),
  ([6, 5], 5),
  ([6, 5], 6),
  ([4, 7], 6),
  ([7, 4], 6),
  ([3, 4, 4], 4),
  ([4, 3, 4], 4),
  ([4, 4, 3], 4),
  ([3, 5, 3], 5),
  ([5, 1, 5], 5),
  ([3, 2, 3, 3], 5),
  ([3, 3, 2, 3], 5)
]

set_option maxHeartbeats 0 in
theorem catalog_numeric (r b : ℕ) (s g : ℕ→ℕ)
    (hp : (r=2 ∧ b=5) ∨ (r=2 ∧ b=6) ∨ (r=3 ∧ b=4) ∨ (r=3 ∧ b=5) ∨ (r=4 ∧ b=3) ∨ (r=4 ∧ b=4) ∨ (r=4 ∧ b=5) ∨ (r=5 ∧ b=3) ∨ (r=5 ∧ b=4) ∨ (r=6 ∧ b=2) ∨ (r=6 ∧ b=3))
    (hs : ∑ j∈Finset.range r,s j=11)
    (hg : ∑ j∈Finset.range r,g j≤8)
    (hg0 : g 0=b)
    (hpos : ∀ j<r,1≤s j ∧ s j≤cap b ∧ 1≤g j)
    (hcross : ∀ a<r,∀ c<a,s a+s c-1≤b*g (a-c))
    (hfirst : 3≤s 0) (hlast : 3≤s (r-1)) :
    ((List.range r).map s,b)∈catalog := by
  rcases hp with h|h|h|h|h|h|h|h|h|h|h
  · obtain ⟨rfl,rfl⟩ := h
    have hp0 := hpos 0 (by decide)
    have hp1 := hpos 1 (by decide)
    have hc10 := hcross 1 (by decide) 0 (by decide)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at hs hg
    norm_num [cap] at hp0 hp1 hc10 hlast
    simp [catalog,List.range_succ]
    omega
  · obtain ⟨rfl,rfl⟩ := h
    have hp0 := hpos 0 (by decide)
    have hp1 := hpos 1 (by decide)
    have hc10 := hcross 1 (by decide) 0 (by decide)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at hs hg
    norm_num [cap] at hp0 hp1 hc10 hlast
    simp [catalog,List.range_succ]
    omega
  · obtain ⟨rfl,rfl⟩ := h
    have hp0 := hpos 0 (by decide)
    have hp1 := hpos 1 (by decide)
    have hp2 := hpos 2 (by decide)
    have hc10 := hcross 1 (by decide) 0 (by decide)
    have hc20 := hcross 2 (by decide) 0 (by decide)
    have hc21 := hcross 2 (by decide) 1 (by decide)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at hs hg
    norm_num [cap] at hp0 hp1 hp2 hc10 hc20 hc21 hlast
    simp [catalog,List.range_succ]
    omega
  · obtain ⟨rfl,rfl⟩ := h
    have hp0 := hpos 0 (by decide)
    have hp1 := hpos 1 (by decide)
    have hp2 := hpos 2 (by decide)
    have hc10 := hcross 1 (by decide) 0 (by decide)
    have hc20 := hcross 2 (by decide) 0 (by decide)
    have hc21 := hcross 2 (by decide) 1 (by decide)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at hs hg
    norm_num [cap] at hp0 hp1 hp2 hc10 hc20 hc21 hlast
    simp [catalog,List.range_succ]
    omega
  · obtain ⟨rfl,rfl⟩ := h
    have hp0 := hpos 0 (by decide)
    have hp1 := hpos 1 (by decide)
    have hp2 := hpos 2 (by decide)
    have hp3 := hpos 3 (by decide)
    have hc10 := hcross 1 (by decide) 0 (by decide)
    have hc20 := hcross 2 (by decide) 0 (by decide)
    have hc21 := hcross 2 (by decide) 1 (by decide)
    have hc30 := hcross 3 (by decide) 0 (by decide)
    have hc31 := hcross 3 (by decide) 1 (by decide)
    have hc32 := hcross 3 (by decide) 2 (by decide)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at hs hg
    norm_num [cap] at hp0 hp1 hp2 hp3 hc10 hc20 hc21 hc30 hc31 hc32 hlast
    simp [catalog,List.range_succ]
    omega
  · obtain ⟨rfl,rfl⟩ := h
    have hp0 := hpos 0 (by decide)
    have hp1 := hpos 1 (by decide)
    have hp2 := hpos 2 (by decide)
    have hp3 := hpos 3 (by decide)
    have hc10 := hcross 1 (by decide) 0 (by decide)
    have hc20 := hcross 2 (by decide) 0 (by decide)
    have hc21 := hcross 2 (by decide) 1 (by decide)
    have hc30 := hcross 3 (by decide) 0 (by decide)
    have hc31 := hcross 3 (by decide) 1 (by decide)
    have hc32 := hcross 3 (by decide) 2 (by decide)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at hs hg
    norm_num [cap] at hp0 hp1 hp2 hp3 hc10 hc20 hc21 hc30 hc31 hc32 hlast
    simp [catalog,List.range_succ]
    omega
  · obtain ⟨rfl,rfl⟩ := h
    have hp0 := hpos 0 (by decide)
    have hp1 := hpos 1 (by decide)
    have hp2 := hpos 2 (by decide)
    have hp3 := hpos 3 (by decide)
    have hc10 := hcross 1 (by decide) 0 (by decide)
    have hc20 := hcross 2 (by decide) 0 (by decide)
    have hc21 := hcross 2 (by decide) 1 (by decide)
    have hc30 := hcross 3 (by decide) 0 (by decide)
    have hc31 := hcross 3 (by decide) 1 (by decide)
    have hc32 := hcross 3 (by decide) 2 (by decide)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at hs hg
    norm_num [cap] at hp0 hp1 hp2 hp3 hc10 hc20 hc21 hc30 hc31 hc32 hlast
    simp [catalog,List.range_succ]
    omega
  · obtain ⟨rfl,rfl⟩ := h
    have hp0 := hpos 0 (by decide)
    have hp1 := hpos 1 (by decide)
    have hp2 := hpos 2 (by decide)
    have hp3 := hpos 3 (by decide)
    have hp4 := hpos 4 (by decide)
    have hc10 := hcross 1 (by decide) 0 (by decide)
    have hc20 := hcross 2 (by decide) 0 (by decide)
    have hc21 := hcross 2 (by decide) 1 (by decide)
    have hc30 := hcross 3 (by decide) 0 (by decide)
    have hc31 := hcross 3 (by decide) 1 (by decide)
    have hc32 := hcross 3 (by decide) 2 (by decide)
    have hc40 := hcross 4 (by decide) 0 (by decide)
    have hc41 := hcross 4 (by decide) 1 (by decide)
    have hc42 := hcross 4 (by decide) 2 (by decide)
    have hc43 := hcross 4 (by decide) 3 (by decide)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at hs hg
    norm_num [cap] at hp0 hp1 hp2 hp3 hp4 hc10 hc20 hc21 hc30 hc31 hc32 hc40 hc41 hc42 hc43 hlast
    simp [catalog,List.range_succ]
    omega
  · obtain ⟨rfl,rfl⟩ := h
    have hp0 := hpos 0 (by decide)
    have hp1 := hpos 1 (by decide)
    have hp2 := hpos 2 (by decide)
    have hp3 := hpos 3 (by decide)
    have hp4 := hpos 4 (by decide)
    have hc10 := hcross 1 (by decide) 0 (by decide)
    have hc20 := hcross 2 (by decide) 0 (by decide)
    have hc21 := hcross 2 (by decide) 1 (by decide)
    have hc30 := hcross 3 (by decide) 0 (by decide)
    have hc31 := hcross 3 (by decide) 1 (by decide)
    have hc32 := hcross 3 (by decide) 2 (by decide)
    have hc40 := hcross 4 (by decide) 0 (by decide)
    have hc41 := hcross 4 (by decide) 1 (by decide)
    have hc42 := hcross 4 (by decide) 2 (by decide)
    have hc43 := hcross 4 (by decide) 3 (by decide)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at hs hg
    norm_num [cap] at hp0 hp1 hp2 hp3 hp4 hc10 hc20 hc21 hc30 hc31 hc32 hc40 hc41 hc42 hc43 hlast
    simp [catalog,List.range_succ]
    omega
  · obtain ⟨rfl,rfl⟩ := h
    have hp0 := hpos 0 (by decide)
    have hp1 := hpos 1 (by decide)
    have hp2 := hpos 2 (by decide)
    have hp3 := hpos 3 (by decide)
    have hp4 := hpos 4 (by decide)
    have hp5 := hpos 5 (by decide)
    have hc10 := hcross 1 (by decide) 0 (by decide)
    have hc20 := hcross 2 (by decide) 0 (by decide)
    have hc21 := hcross 2 (by decide) 1 (by decide)
    have hc30 := hcross 3 (by decide) 0 (by decide)
    have hc31 := hcross 3 (by decide) 1 (by decide)
    have hc32 := hcross 3 (by decide) 2 (by decide)
    have hc40 := hcross 4 (by decide) 0 (by decide)
    have hc41 := hcross 4 (by decide) 1 (by decide)
    have hc42 := hcross 4 (by decide) 2 (by decide)
    have hc43 := hcross 4 (by decide) 3 (by decide)
    have hc50 := hcross 5 (by decide) 0 (by decide)
    have hc51 := hcross 5 (by decide) 1 (by decide)
    have hc52 := hcross 5 (by decide) 2 (by decide)
    have hc53 := hcross 5 (by decide) 3 (by decide)
    have hc54 := hcross 5 (by decide) 4 (by decide)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at hs hg
    norm_num [cap] at hp0 hp1 hp2 hp3 hp4 hp5 hc10 hc20 hc21 hc30 hc31 hc32 hc40 hc41 hc42 hc43 hc50 hc51 hc52 hc53 hc54 hlast
    simp [catalog,List.range_succ]
    omega
  · obtain ⟨rfl,rfl⟩ := h
    have hp0 := hpos 0 (by decide)
    have hp1 := hpos 1 (by decide)
    have hp2 := hpos 2 (by decide)
    have hp3 := hpos 3 (by decide)
    have hp4 := hpos 4 (by decide)
    have hp5 := hpos 5 (by decide)
    have hc10 := hcross 1 (by decide) 0 (by decide)
    have hc20 := hcross 2 (by decide) 0 (by decide)
    have hc21 := hcross 2 (by decide) 1 (by decide)
    have hc30 := hcross 3 (by decide) 0 (by decide)
    have hc31 := hcross 3 (by decide) 1 (by decide)
    have hc32 := hcross 3 (by decide) 2 (by decide)
    have hc40 := hcross 4 (by decide) 0 (by decide)
    have hc41 := hcross 4 (by decide) 1 (by decide)
    have hc42 := hcross 4 (by decide) 2 (by decide)
    have hc43 := hcross 4 (by decide) 3 (by decide)
    have hc50 := hcross 5 (by decide) 0 (by decide)
    have hc51 := hcross 5 (by decide) 1 (by decide)
    have hc52 := hcross 5 (by decide) 2 (by decide)
    have hc53 := hcross 5 (by decide) 3 (by decide)
    have hc54 := hcross 5 (by decide) 4 (by decide)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at hs hg
    norm_num [cap] at hp0 hp1 hp2 hp3 hp4 hp5 hc10 hc20 hc21 hc30 hc31 hc32 hc40 hc41 hc42 hc43 hc50 hc51 hc52 hc53 hc54 hlast
    simp [catalog,List.range_succ]
    omega

lemma hist_extremes {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.card=11) (hD : (shadow F).card≤8) (hr : 2≤(levels F i).card) :
    3≤hist F i 0 ∧ 3≤hist F i ((levels F i).card-1) := by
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
  have h := extreme_fibres_lower 9 8 nine_shadow_bound F (by omega) hD i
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
    (hF : F.card=11) (hD : (shadow F).card≤8)
    (hr : 2≤(levels F i).card) :
    ((List.range (levels F i).card).map (hist F i),(fiber (shadow F) i 0).card)∈catalog := by
  have hFn : F.Nonempty := card_pos.mp (by omega)
  have he := eleven_gap_levels F i hF hD hr
  have hp := profile11 F i hF hD hr
  dsimp only at hp
  have hb : (fiber (shadow F) i 0).card≤7 := by
    rcases hp with h|h|h|h|h|h|h|h|h|h|h <;> omega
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
      exact small_shadow_bound_seven _ _ hb (card_le_card (shadow_fiber_subset F i a.val))
    · change 1≤hist (shadow F) i j
      exact hist_positive _ _ (by change j<(gaps F i).card; rwa [he])
  · intro a ha c hc
    exact hist_cross F i hFn he ha hc
  · exact hex.1
  · exact hex.2

#print axioms coordinate_catalog

#print axioms eleven_gap_levels
end
end Erdos539Eleven
