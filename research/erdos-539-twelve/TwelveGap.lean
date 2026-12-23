/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveKernel
import StackedFibers
import ElevenFinish
open Finset Erdos539Small Erdos539Eight Erdos539Nine Erdos539Eleven Erdos539Stack
namespace Erdos539Twelve
noncomputable section
open Classical

lemma profile_numeric (r b : ℕ) (hr : 2≤r) (hb : 1≤b)
    (hrb : r+b≤9) (hs : 12≤r*cap b)
    (hp : 24≤r*(b*(11-r-b)+1)) :
    (r=2 ∧ b=5) ∨ (r=2 ∧ b=6) ∨ (r=2 ∧ b=7) ∨
    (r=3 ∧ b=4) ∨ (r=3 ∧ b=5) ∨ (r=3 ∧ b=6) ∨
    (r=4 ∧ b=3) ∨ (r=4 ∧ b=4) ∨ (r=4 ∧ b=5) ∨
    (r=5 ∧ b=3) ∨ (r=5 ∧ b=4) ∨
    (r=6 ∧ b=2) ∨ (r=6 ∧ b=3) ∨ (r=7 ∧ b=2) := by
  have hr8 : r≤8 := by omega
  have hb7 : b≤7 := by omega
  interval_cases r <;> interval_cases b <;> simp_all [cap]

lemma gap_budget_two {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.Nonempty) {g h : ℤ} (hg : g∈(gaps F i).erase 0)
    (hh : h∈(gaps F i).erase 0) (hne : g≠h) :
    (fiber (shadow F) i 0).card+(fiber (shadow F) i g).card+
      (fiber (shadow F) i h).card+(gaps F i).card≤(shadow F).card+3 := by
  let G := gaps F i
  have h0 : (0:ℤ)∈G := mem_image.mpr ⟨0,zero_mem_shadow hF,by simp⟩
  have he := all_gap_budget F i hF (G.erase 0) (by rfl)
  have hh' : h∈(G.erase 0).erase g := mem_erase.mpr ⟨hne.symm,hh⟩
  have hs := sum_erase_add (G.erase 0) (fun t=>(fiber (shadow F) i t).card) hg
  have hs' := sum_erase_add ((G.erase 0).erase g) (fun t=>(fiber (shadow F) i t).card) hh'
  have hl := sum_le_sum (s:=((G.erase 0).erase g).erase h) (f:=fun _=>1)
     (g:=fun t=>(fiber (shadow F) i t).card)
     (by intro t ht; exact gap_fiber_pos F i (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase ht))))
  simp only [sum_const,smul_eq_mul,mul_one] at hl
  rw [card_erase_of_mem hh',card_erase_of_mem hg,card_erase_of_mem h0] at hl
  have hcard : 3≤G.card := by
    have hsub : ({g,h,0}:Finset ℤ)⊆G := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      · exact mem_of_mem_erase hg
      · exact mem_of_mem_erase hh
      · exact h0
    have h := card_le_card hsub
    simpa [hne,ne_of_mem_erase hg,ne_of_mem_erase hh] using h
  change _+(∑ t∈G.erase 0, _ )≤_ at he
  change _+_+_+G.card≤_
  omega

/-- Nonminimal gaps with at most one unit of surplus: all expensive
positive gaps must have the very same length. -/
theorem unique_heavy_gap {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.Nonempty) (hb : 9≤(fiber (shadow F) i 0).card+(gaps F i).card)
    (hD : (shadow F).card≤9)
    {a c x y : ℤ} (ha : a∈levels F i) (hc : c∈levels F i)
    (hx : x∈levels F i) (hy : y∈levels F i) (hac : c<a) (hxy : y<x)
    (h1 : (fiber (shadow F) i 0).card+1<(fiber F i a).card+(fiber F i c).card)
    (h2 : (fiber (shadow F) i 0).card+1<(fiber F i x).card+(fiber F i y).card) :
    a-c=x-y := by
  by_contra hn
  have hg : a-c∈(gaps F i).erase 0 := mem_erase.mpr ⟨by omega,by
    simpa [max_eq_left (by omega : 0≤a-c)] using mem_gap F i ha hc⟩
  have hh : x-y∈(gaps F i).erase 0 := mem_erase.mpr ⟨by omega,by
    simpa [max_eq_left (by omega : 0≤x-y)] using mem_gap F i hx hy⟩
  have hcross1 := cross_bound F i ha hc hac
  have hcross2 := cross_bound F i hx hy hxy
  have hbig1 : 2≤(fiber (shadow F) i (a-c)).card := by
    by_contra! h
    have h' := Nat.mul_le_mul_left (fiber (shadow F) i 0).card (show (fiber (shadow F) i (a-c)).card≤1 by omega)
    simp only [mul_one] at h'
    omega
  have hbig2 : 2≤(fiber (shadow F) i (x-y)).card := by
    by_contra! h
    have h' := Nat.mul_le_mul_left (fiber (shadow F) i 0).card (show (fiber (shadow F) i (x-y)).card≤1 by omega)
    simp only [mul_one] at h'
    omega
  have h := gap_budget_two F i hF hg hh hn
  omega

/-- A unique expensive positive gap cannot support a triangle. -/
lemma heavy_triangle {s : ℕ→ℕ} {z : ℕ→ℤ} {b a c d : ℕ}
    (hac : z a<z c) (hcd : z c<z d)
    (huniq : ∀ a' c' x y, z c'<z a' → z y<z x →
      b+1<s a'+s c' → b+1<s x+s y → z a'-z c'=z x-z y) :
    ¬(b+1<s a+s c ∧ b+1<s a+s d ∧ b+1<s c+s d) := by
  rintro ⟨h1,h2,h3⟩
  have hl := huniq c a d a hac (hac.trans hcd) (by omega) (by omega)
  omega


set_option maxHeartbeats 0 in
lemma heavy_numeric (r b : ℕ) (s : ℕ→ℕ)
    (hp : (r=3 ∧ b=5) ∨ (r=4 ∧ b=4) ∨ (r=5 ∧ b=3) ∨ (r=6 ∧ b=2))
    (hs : ∑ j∈Finset.range r,s j=12)
    (hsize : ∀ j<r,1≤s j ∧ s j≤cap b)
    (hno : ∀ a c d, a<c → c<d → d<r → ¬(b+1<s a+s d ∧
      (b+1<s a+s c ∨ b+1<s c+s d))) :
    r=3 ∧ b=5 ∧ b+1<s 0+s 1 ∧ b+1<s 1+s 2 := by
  rcases hp with h|h|h|h
  · obtain ⟨rfl,rfl⟩ := h
    have h0 := hsize 0 (by decide)
    have h1 := hsize 1 (by decide)
    have h2 := hsize 2 (by decide)
    have n012 := hno 0 1 2 (by decide) (by decide) (by decide)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at hs
    norm_num [cap] at h0 h1 h2
    omega
  · obtain ⟨rfl,rfl⟩ := h
    have h0 := hsize 0 (by decide)
    have h1 := hsize 1 (by decide)
    have h2 := hsize 2 (by decide)
    have h3 := hsize 3 (by decide)
    have n012 := hno 0 1 2 (by decide) (by decide) (by decide)
    have n013 := hno 0 1 3 (by decide) (by decide) (by decide)
    have n023 := hno 0 2 3 (by decide) (by decide) (by decide)
    have n123 := hno 1 2 3 (by decide) (by decide) (by decide)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at hs
    norm_num [cap] at h0 h1 h2 h3
    omega
  · obtain ⟨rfl,rfl⟩ := h
    have h0 := hsize 0 (by decide)
    have h1 := hsize 1 (by decide)
    have h2 := hsize 2 (by decide)
    have h3 := hsize 3 (by decide)
    have h4 := hsize 4 (by decide)
    have n012 := hno 0 1 2 (by decide) (by decide) (by decide)
    have n013 := hno 0 1 3 (by decide) (by decide) (by decide)
    have n014 := hno 0 1 4 (by decide) (by decide) (by decide)
    have n023 := hno 0 2 3 (by decide) (by decide) (by decide)
    have n024 := hno 0 2 4 (by decide) (by decide) (by decide)
    have n034 := hno 0 3 4 (by decide) (by decide) (by decide)
    have n123 := hno 1 2 3 (by decide) (by decide) (by decide)
    have n124 := hno 1 2 4 (by decide) (by decide) (by decide)
    have n134 := hno 1 3 4 (by decide) (by decide) (by decide)
    have n234 := hno 2 3 4 (by decide) (by decide) (by decide)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at hs
    norm_num [cap] at h0 h1 h2 h3 h4
    omega
  · obtain ⟨rfl,rfl⟩ := h
    have h0 := hsize 0 (by decide)
    have h1 := hsize 1 (by decide)
    have h2 := hsize 2 (by decide)
    have h3 := hsize 3 (by decide)
    have h4 := hsize 4 (by decide)
    have h5 := hsize 5 (by decide)
    have n012 := hno 0 1 2 (by decide) (by decide) (by decide)
    have n013 := hno 0 1 3 (by decide) (by decide) (by decide)
    have n014 := hno 0 1 4 (by decide) (by decide) (by decide)
    have n015 := hno 0 1 5 (by decide) (by decide) (by decide)
    have n023 := hno 0 2 3 (by decide) (by decide) (by decide)
    have n024 := hno 0 2 4 (by decide) (by decide) (by decide)
    have n025 := hno 0 2 5 (by decide) (by decide) (by decide)
    have n034 := hno 0 3 4 (by decide) (by decide) (by decide)
    have n035 := hno 0 3 5 (by decide) (by decide) (by decide)
    have n045 := hno 0 4 5 (by decide) (by decide) (by decide)
    have n123 := hno 1 2 3 (by decide) (by decide) (by decide)
    have n124 := hno 1 2 4 (by decide) (by decide) (by decide)
    have n125 := hno 1 2 5 (by decide) (by decide) (by decide)
    have n134 := hno 1 3 4 (by decide) (by decide) (by decide)
    have n135 := hno 1 3 5 (by decide) (by decide) (by decide)
    have n145 := hno 1 4 5 (by decide) (by decide) (by decide)
    have n234 := hno 2 3 4 (by decide) (by decide) (by decide)
    have n235 := hno 2 3 5 (by decide) (by decide) (by decide)
    have n245 := hno 2 4 5 (by decide) (by decide) (by decide)
    have n345 := hno 3 4 5 (by decide) (by decide) (by decide)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at hs
    norm_num [cap] at h0 h1 h2 h3 h4 h5
    omega

theorem twelve_gap_levels {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.card=12) (hD : (shadow F).card≤9)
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
  have hGsum := all_gap_budget F i hFn (G.erase 0) (by rfl)
  have hGsize := sum_le_sum (s:=G.erase 0) (f:=fun _=>1)
    (g:=fun t=>(fiber (shadow F) i t).card)
    (by intro t ht; exact gap_fiber_pos F i (mem_of_mem_erase ht))
  simp only [sum_const,smul_eq_mul,card_erase_of_mem hG0,mul_one] at hGsize
  change b+∑ t∈G.erase 0,(fiber (shadow F) i t).card≤(shadow F).card at hGsum
  have hBG : b+G.card≤10 := by omega
  have hb7 : b≤7 := by omega
  have hf : ∀ t∈L,(fiber F i t).card≤cap b :=
    fun t _=>small_shadow_bound_seven _ _ hb7 (card_le_card (shadow_fiber_subset F i t))
  have hp := fiber_profile F i hr _ hf
  dsimp only at hp
  change 1≤b ∧ r+b≤(shadow F).card+1 ∧ F.card≤r*cap b ∧
    2*F.card≤r*(b*((shadow F).card+2-r-b)+1) at hp
  have hpay := hp.2.2.2.trans (Nat.mul_le_mul_left r
    (Nat.add_le_add_right (Nat.mul_le_mul_left b (show (shadow F).card+2-r-b≤11-r-b by omega)) 1))
  have hprofile := profile_numeric r b hrr hp.1 (by omega) (by omega) (by omega)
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
    have hfb : ∀ t∈L,(fiber F i t).card≤b := fun t _=>by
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
      have hh := pair_count_lower F i b hfb ha hc hlt.ne'
      rw [hF] at hh
      change 12≤_+_+(r-2)*b at hh
      have hcross := cross_bound F i ha hc hlt
      rw [he] at hcross
      change _≤b*(fiber (shadow F) i g).card at hcross
      rcases hsmall with ⟨hr,hb⟩|⟨hr,hb⟩ <;> rw [hr,hb] at hh <;> rw [hb] at hcross <;> omega
    have hh := sum_le_sum (s:=G.erase 0) (f:=fun _=>2) hmin
    simp only [sum_const,smul_eq_mul,card_erase_of_mem hG0] at hh
    omega

  have hrb8 : r+b≥8 := by rcases hprofile with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
  by_cases hrb : r+b=8
  · have hp8 : (r=3 ∧ b=5) ∨ (r=4 ∧ b=4) ∨ (r=5 ∧ b=3) ∨ (r=6 ∧ b=2) := by
      rcases hprofile with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    let z (j : ℕ) : ℤ := if hj : j<r then ((L.orderIsoOfFin rfl) ⟨j,hj⟩).val else 0
    let s := hist F i
    have hz (j : ℕ) (hj : j<r) : z j∈L := by
      simpa only [z,dite_eq_left hj] using ((L.orderIsoOfFin rfl) ⟨j,hj⟩).property
    have hsz (j : ℕ) (hj : j<r) : s j=(fiber F i (z j)).card := by
      have he := hist_fiber F i (hz j hj)
      have h := rankIn_at L ⟨j,hj⟩
      change rankIn L (((L.orderIsoOfFin rfl) ⟨j,hj⟩).val)=j at h
      change hist F i (rankIn L (z j))=(fiber F i (z j)).card at he
      have h' : rankIn L (z j)=j := by simpa only [z,dite_eq_left hj] using h
      rwa [h'] at he
    have hmono (a c : ℕ) (hac : a<c) (hc : c<r) : z a<z c := by
      have ha : a<r := by omega
      simp only [z,dite_eq_left ha,dite_eq_left hc]
      exact (L.orderIsoOfFin rfl).strictMono (show (⟨a,ha⟩:Fin r)<⟨c,hc⟩ from hac)
    have hH (a c x y : ℕ) (hac : c<a) (hxy : y<x) (ha : a<r) (hx : x<r)
        (h1 : b+1<s a+s c) (h2 : b+1<s x+s y) : z a-z c=z x-z y := by
      have hc : c<r := by omega
      have hy : y<r := by omega
      apply unique_heavy_gap F i hFn (by change 9≤b+G.card; omega) hD
        (hz a ha) (hz c hc) (hz x hx) (hz y hy) (hmono c a hac ha) (hmono y x hxy hx)
      · rwa [←hsz a ha,←hsz c hc]
      · rwa [←hsz x hx,←hsz y hy]
    have hno (a c d : ℕ) (hac : a<c) (hcd : c<d) (hd : d<r) :
        ¬(b+1<s a+s d ∧ (b+1<s a+s c ∨ b+1<s c+s d)) := by
      rintro ⟨h1,h2|h2⟩
      · have h := hH d a c a (by omega) hac hd (by omega) (by omega) (by omega)
        have hh := hmono c d hcd hd
        omega
      · have h := hH d a d c (by omega) hcd hd hd (by omega) (by omega)
        have hh := hmono a c hac (by omega)
        omega
    have hnum := heavy_numeric r b s hp8 (by dsimp [s]; rw [hist_sum,hF])
      (by intro j hj; exact ⟨hist_positive F i hj,by rw [hsz j hj]; exact hf _ (hz j hj)⟩) hno
    obtain ⟨hr3,hb5,h01,h12⟩ := hnum
    have hap := hH 1 0 2 1 (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    have h01' := hmono 0 1 (by decide) (by omega)
    have h12' := hmono 1 2 (by decide) (by omega)
    have hLsub : ({z 0,z 1,z 2}:Finset ℤ)⊆L := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> apply hz <;> omega
    have hLc : ({z 0,z 1,z 2}:Finset ℤ).card=3 := by
      simp [show z 0≠z 1 by omega,show z 0≠z 2 by omega,show z 1≠z 2 by omega]
    have hLeq : ({z 0,z 1,z 2}:Finset ℤ)=L :=
      eq_of_subset_of_card_le hLsub (by rw [hLc]; exact hr3.le)
    have hGsub : G⊆{0,z 1-z 0,z 2-z 0} := by
      intro g hg
      obtain ⟨w,hw,hwi⟩ := mem_image.mp hg
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hw
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      have hxi : x i∈L := mem_image_of_mem _ hx
      have hyi : y i∈L := mem_image_of_mem _ hy
      rw [←hLeq,mem_insert,mem_insert,mem_singleton] at hxi hyi
      rw [←hwi]
      simp only [pos,Pi.sub_apply,mem_insert,mem_singleton]
      rcases hxi with hx|hx|hx <;> rcases hyi with hy|hy|hy <;> omega
    have hGc := card_le_card hGsub
    simp [show (0:ℤ)≠z 1-z 0 by omega,show (0:ℤ)≠z 2-z 0 by omega,
      show z 1-z 0≠z 2-z 0 by omega] at hGc
    omega
  have hrb9 : r+b=9 := by omega
  have huniq : ∀ a∈L,∀ t∈L,t<a→(fiber (shadow F) i (a-t)).card=1 := by
    intro a ha t ht hlt
    have hg : a-t∈G.erase 0 := mem_erase.mpr ⟨by omega,by
      simpa [max_eq_left (by omega : 0≤a-t)] using mem_gap F i ha ht⟩
    have hh := gap_budget_one F i hFn hg
    have hpos := gap_fiber_pos F i (mem_of_mem_erase hg)
    change b+_+G.card≤_ at hh
    omega
  have hpair : ∀ a∈L,∀ c∈L,a≠c→(fiber F i a).card+(fiber F i c).card≤b+1 := by
    intro a ha c hc hne
    wlog hlt : c<a generalizing a c
    · rw [add_comm]; exact this c hc a ha hne.symm (by omega)
    have hh := cross_bound F i ha hc hlt
    rw [huniq a ha c hc hlt,mul_one] at hh
    omega
  have hs := pair_sum_bound L (fun t=>(fiber F i t).card) (b+1) hr hpair
  have hsum : F.card=∑ t∈L,(fiber F i t).card := card_eq_sum_card_image _ _
  rw [←hsum,hF] at hs
  change 24≤r*(b+1) at hs
  have hp9 : (r=4 ∧ b=5) ∨ (r=5 ∧ b=4) ∨ (r=6 ∧ b=3) := by
    rcases hprofile with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
      obtain ⟨hr',hb'⟩ := h <;> rw [hr',hb'] at hs <;> omega
  have hstar (a : ℤ) (ha : a∈L) :
      12≤(fiber F i a).card+(r-1)*(b+1-(fiber F i a).card) := by
    have hle := sum_le_sum (s:=L.erase a) (f:=fun t=>(fiber F i t).card)
      (g:=fun _=>b+1-(fiber F i a).card)
      (by intro t ht; have := hpair a ha t (mem_of_mem_erase ht) (ne_of_mem_erase ht).symm; omega)
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem ha] at hle
    have he := sum_erase_add L (fun t=>(fiber F i t).card) ha
    rw [← hsum,hF] at he
    change _≤(r-1)*_ at hle
    omega
  have hmaxfib (c : ℕ) (hfc : ∀ a∈L,(fiber F i a).card≤c) : 12≤r*c := by
    have h := sum_le_sum (s:=L) (f:=fun a=>(fiber F i a).card) (g:=fun _=>c) hfc
    rw [←hsum,hF,sum_const,nsmul_eq_mul] at h
    exact h
  rcases hp9 with h|h|h
  · obtain ⟨hr4,hb5⟩ := h
    have hbound : ∀ a∈L,(fiber F i a).card≤3 := by
      intro a ha
      have h := hstar a ha
      rw [hr4,hb5] at h
      have h' := hf a ha
      rw [hb5] at h'
      norm_num [cap] at h'
      omega
    have heq : ∀ a∈L,(fiber F i a).card=3 := by
      intro a ha
      have hle := sum_le_sum (s:=L.erase a) (f:=fun t=>(fiber F i t).card)
        (g:=fun _=>3) (fun t ht=>hbound t (mem_of_mem_erase ht))
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem ha] at hle
      change _≤(r-1)*3 at hle
      rw [hr4] at hle
      have he := sum_erase_add L (fun t=>(fiber F i t).card) ha
      rw [←hsum,hF] at he
      have := hbound a ha
      omega
    have h := triple_stack_budget F i hFn hr (by change b≤5; omega) huniq heq
    change 2*r+1≤b at h
    omega
  · obtain ⟨hr5,hb4⟩ := h
    have hbound : ∀ a∈L,(fiber F i a).card≤2 := by
      intro a ha
      have h := hstar a ha
      rw [hr5,hb4] at h
      have h' := hf a ha
      rw [hb4] at h'
      norm_num [cap] at h'
      omega
    have h := hmaxfib 2 hbound
    omega
  · obtain ⟨hr6,hb3⟩ := h
    have hbound : ∀ a∈L,(fiber F i a).card≤2 := by
      intro a ha
      have h := hstar a ha
      rw [hr6,hb3] at h
      have h' := hf a ha
      rw [hb3] at h'
      norm_num [cap] at h'
      omega
    have heq : ∀ a∈L,(fiber F i a).card=2 := by
      intro a ha
      have hle := sum_le_sum (s:=L.erase a) (f:=fun t=>(fiber F i t).card)
        (g:=fun _=>2) (fun t ht=>hbound t (mem_of_mem_erase ht))
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem ha] at hle
      change _≤(r-1)*2 at hle
      rw [hr6] at hle
      have he := sum_erase_add L (fun t=>(fiber F i t).card) ha
      rw [←hsum,hF] at he
      have := hbound a ha
      omega
    have hsize : ∀ a∈L,b<2*(fiber F i a).card := by
      intro a ha; rw [heq a ha,hb3]; decide
    obtain ⟨a,ha⟩ := card_pos.mp (show 0<L.card by omega)
    have h := uniform_cross_budget F i hFn huniq hsize ha (by rw [heq a ha])
    change r+1≤b at h
    omega

#print axioms twelve_gap_levels
#print axioms gap_budget_two
#print axioms unique_heavy_gap
end
end Erdos539Twelve
