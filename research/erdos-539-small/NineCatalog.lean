/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import EightSpine
open scoped BigOperators Pointwise
open Finset Erdos539Small Erdos539Eight
namespace Erdos539Nine
noncomputable section
open Classical

lemma profile9_numeric (r b : ℕ) (hr : 2≤r) (hb : 1≤b)
    (hrb : r+b≤8) (hs : 9≤r*(if b=6 then 7 else if b=5 then 6 else b))
    (hp : 18≤r*(b*(9-r-b)+1)) :
    (r=2 ∧ b=5) ∨ (r=3 ∧ b=3) ∨ (r=3 ∧ b=4) ∨ (r=3 ∧ b=5) ∨
    (r=4 ∧ b=3) ∨ (r=4 ∧ b=4) ∨ (r=5 ∧ b=2) ∨ (r=5 ∧ b=3) ∨
    (r=6 ∧ b=2) := by
  have hr7 : r≤7 := by omega
  have hb6 : b≤6 := by omega
  interval_cases r <;> interval_cases b <;> simp_all

lemma small_shadow_bound_six {ι : Type*} (F : Finset (V ι)) (q : ℕ)
    (hq : q≤6) (hD : (shadow F).card≤q) :
    F.card≤ (if q=6 then 7 else if q=5 then 6 else q) := by
  by_cases he : q=6
  · subst q
    simp only [ite_true]
    by_contra! h
    obtain ⟨U,hUF,hU⟩ := exists_subset_card_eq (s:=F) (n:=8) (by omega)
    have hsub : shadow U ⊆ shadow F := by
      intro z hz
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
      exact mem_shadow (hUF (mem_product.mp hxy).1) (hUF (mem_product.mp hxy).2)
    have h := eight_shadow_bound U hU
    have h' := card_le_card hsub
    omega
  · simpa [he] using small_shadow_bound q (by omega) F hD

lemma profile9 {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.card=9) (hD : (shadow F).card≤7)
    (hr : 2≤(F.image (fun x=>x i)).card) :
    let r := (F.image (fun x=>x i)).card
    let b := (fiber (shadow F) i 0).card
    (r=2 ∧ b=5) ∨ (r=3 ∧ b=3) ∨ (r=3 ∧ b=4) ∨ (r=3 ∧ b=5) ∨
    (r=4 ∧ b=3) ∨ (r=4 ∧ b=4) ∨ (r=5 ∧ b=2) ∨ (r=5 ∧ b=3) ∨
    (r=6 ∧ b=2) := by
  dsimp only
  let L := F.image (fun x=>x i)
  let r := L.card
  let b := (fiber (shadow F) i 0).card
  have hrr : 2≤r := hr
  have hp := fiber_profile F i hr F.card (by intro t _; exact card_filter_le _ _)
  dsimp only at hp
  change 1≤b ∧ r+b≤(shadow F).card+1 ∧ _ ∧ _ at hp
  have hb6 : b≤6 := by omega
  have hf : ∀ t∈L, (fiber F i t).card≤(if b=6 then 7 else if b=5 then 6 else b) :=
    fun t _ => small_shadow_bound_six (fiber F i t) b hb6 (card_le_card (shadow_fiber_subset F i t))
  have hh := fiber_profile F i hr _ hf
  dsimp only at hh
  change 1≤b ∧ r+b≤(shadow F).card+1 ∧ F.card≤r*(if b=6 then 7 else if b=5 then 6 else b) ∧
    2*F.card≤r*(b*((shadow F).card+2-r-b)+1) at hh
  apply profile9_numeric r b hr hh.1 (by omega) (by omega)
  have he := Nat.mul_le_mul_left b (show (shadow F).card+2-r-b≤9-r-b by omega)
  have h2 := hh.2.2.2.trans (Nat.mul_le_mul_left r (Nat.add_le_add_right he 1))
  omega

def levels {ι : Type*} (F : Finset (V ι)) (i : ι) := F.image (fun x=>x i)
def gaps {ι : Type*} (F : Finset (V ι)) (i : ι) := (shadow F).image (fun x=>x i)

lemma mem_gap {ι : Type*} (F : Finset (V ι)) (i : ι) {a b : ℤ}
    (ha : a∈levels F i) (hb : b∈levels F i) :
    max (a-b) 0 ∈ gaps F i := by
  obtain ⟨x,hx,hxa⟩ := mem_image.mp ha
  obtain ⟨y,hy,hyb⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨pos (x-y),mem_shadow hx hy,by simp [pos,hxa,hyb]⟩

lemma gap_nonnegative {ι : Type*} (F : Finset (V ι)) (i : ι) {g : ℤ}
    (hg : g∈gaps F i) : 0≤g := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hz
  simp [pos]

lemma all_gap_budget {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.Nonempty) (S : Finset ℤ) (hS : S⊆(gaps F i).erase 0) :
    (fiber (shadow F) i 0).card + ∑ g∈S,(fiber (shadow F) i g).card ≤(shadow F).card := by
  have h0 : (0:ℤ)∈gaps F i := mem_image.mpr ⟨0,zero_mem_shadow hF,by simp⟩
  have hsum : (shadow F).card=∑ g∈gaps F i,(fiber (shadow F) i g).card :=
    card_eq_sum_card_image _ _
  have he := sum_erase_add (gaps F i) (fun t=>(fiber (shadow F) i t).card) h0
  have hle := sum_le_sum_of_subset_of_nonneg hS
    (f:=fun t=>(fiber (shadow F) i t).card) (by intro _ _ _; exact Nat.zero_le _)
  omega

lemma gap_fiber_pos {ι : Type*} (F : Finset (V ι)) (i : ι) {g : ℤ} (hg : g∈gaps F i) :
    1≤(fiber (shadow F) i g).card := by
  obtain ⟨z,hz,hzi⟩ := mem_image.mp hg
  exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,hzi⟩⟩

lemma gap_budget_one {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.Nonempty) {g : ℤ} (hg : g∈(gaps F i).erase 0) :
    (fiber (shadow F) i 0).card+(fiber (shadow F) i g).card+(gaps F i).card≤(shadow F).card+2 := by
  let G := gaps F i
  change g∈G.erase 0 at hg
  have hg' : g∈G := mem_of_mem_erase hg
  have h0 : (0:ℤ)∈G := mem_image.mpr ⟨0,zero_mem_shadow hF,by simp⟩
  have he := all_gap_budget F i hF (G.erase 0) (by rfl)
  have hs := sum_erase_add (G.erase 0) (fun t=>(fiber (shadow F) i t).card) hg
  have hl := sum_le_sum (s:=(G.erase 0).erase g) (f:=fun _=>1)
     (g:=fun t=>(fiber (shadow F) i t).card)
     (by intro t ht; exact gap_fiber_pos F i (mem_of_mem_erase (mem_of_mem_erase ht)))
  simp only [sum_const,smul_eq_mul,card_erase_of_mem hg,card_erase_of_mem h0,mul_one] at hl
  have hg2 : 2≤G.card := one_lt_card.mpr ⟨g,hg',0,h0,ne_of_mem_erase hg⟩
  change _+(∑ t∈G.erase 0, _ )≤_ at he
  change _+_+G.card≤_
  omega

lemma nine_gap_levels {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.card=9) (hD : (shadow F).card≤7)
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
  have hp := profile9 F i hF hD hr
  dsimp only at hp
  change (r=2 ∧ b=5) ∨ (r=3 ∧ b=3) ∨ (r=3 ∧ b=4) ∨ (r=3 ∧ b=5) ∨
    (r=4 ∧ b=3) ∨ (r=4 ∧ b=4) ∨ (r=5 ∧ b=2) ∨ (r=5 ∧ b=3) ∨ (r=6 ∧ b=2) at hp
  have hGsum := all_gap_budget F i hFn (G.erase 0) (by rfl)
  have hGsize := sum_le_sum (s:=G.erase 0) (f:=fun _=>1)
    (g:=fun t=>(fiber (shadow F) i t).card)
    (by intro t ht; exact gap_fiber_pos F i (mem_of_mem_erase ht))
  simp only [sum_const,smul_eq_mul,card_erase_of_mem hG0,mul_one] at hGsize
  change b+∑ t∈G.erase 0,(fiber (shadow F) i t).card≤(shadow F).card at hGsum
  have hBG : b+G.card≤8 := by omega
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
  by_cases h33 : r=3∧b=3
  · have hf : ∀ t∈L, (fiber F i t).card≤3 := fun t _ => by
      have h := small_shadow_bound b (by omega) (fiber F i t) (card_le_card (shadow_fiber_subset F i t))
      simpa [h33.2] using h
    have hsum : F.card=∑ t∈L,(fiber F i t).card := card_eq_sum_card_image _ _
    have h3 : ∀ t∈L,(fiber F i t).card=3 := by
      intro t ht
      have he := sum_erase_add L (fun t=>(fiber F i t).card) ht
      have hh := sum_le_sum (s:=L.erase t) (f:=fun t=>(fiber F i t).card) (g:=fun _=>3)
        (by intro u hu; exact hf u (mem_of_mem_erase hu))
      simp only [sum_const,smul_eq_mul,card_erase_of_mem ht,show L.card=3 from h33.1] at hh
      have := hf t ht
      omega
    -- Every positive gap comes from an ordered pair of distinct levels.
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
      have h := cross_bound F i ha hc hlt
      rw [h3 _ ha,h3 _ hc,he,show (fiber (shadow F) i 0).card=3 from h33.2] at h
      omega
    have hh := sum_le_sum (s:=G.erase 0) (f:=fun _=>2) hmin
    simp only [sum_const,smul_eq_mul,card_erase_of_mem hG0] at hh
    omega
  -- All other numeric profiles with too many projection levels have a
  -- singleton fiber at every positive gap.
  have hrb : r+b≥7 := by rcases hp with h|h|h|h|h|h|h|h|h <;> omega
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
  change 18≤r*(b+1) at hh
  rcases hp with h|h|h|h|h|h|h|h|h <;> obtain ⟨hr',hb'⟩ := h <;> rw [hr',hb'] at hh <;> omega


def rankIn (S : Finset ℤ) (x : ℤ) : ℕ :=
    if h : x∈S then ((S.orderIsoOfFin rfl).symm ⟨x,h⟩).val else 0

lemma rankIn_lt {S : Finset ℤ} {x y : ℤ} (hx : x∈S) (hy : y∈S) :
    rankIn S x < rankIn S y ↔ x<y := by
  simp only [rankIn,dite_eq_left hx,dite_eq_left hy,← Fin.lt_def,OrderIso.lt_iff_lt,Subtype.mk_lt_mk]

lemma rankIn_bound {S : Finset ℤ} {x : ℤ} (hx : x∈S) : rankIn S x<S.card := by
  simp only [rankIn,dite_eq_left hx]
  exact Fin.isLt _

lemma rankIn_at (S : Finset ℤ) (a : Fin S.card) :
    rankIn S ((S.orderIsoOfFin rfl) a).val=a.val := by
  simp only [rankIn,dite_eq_left ((S.orderIsoOfFin rfl) a).property]
  exact congrArg Fin.val ((S.orderIsoOfFin rfl).symm_apply_apply a)

lemma rankIn_zero (S : Finset ℤ) (h0 : 0∈S) (hn : ∀ t∈S,0≤t) :
    rankIn S 0=0 := by
  have hc : 0<S.card := card_pos.mpr ⟨0,h0⟩
  let a : Fin S.card := ⟨0,hc⟩
  let x := ((S.orderIsoOfFin rfl) a).val
  have hx := ((S.orderIsoOfFin rfl) a).property
  have he := rankIn_at S a
  change rankIn S x=0 at he
  have h := hn x hx
  by_contra! hb
  have hlt : rankIn S x<rankIn S 0 := by omega
  exact (not_lt_of_ge h) ((rankIn_lt hx h0).mp hlt)

lemma mono_rank_distance {r : ℕ} (f : Fin r→ℕ) (a b : Fin r) (hab : a≤b)
    (hf : ∀ i j : Fin r, a ≤ i → i < j → f i < f j) :
    f a+(b.val-a.val)≤f b := by
  generalize hd : b.val-a.val=d
  induction d using Nat.strong_induction_on generalizing b with
  | ind d ih =>
    by_cases he : a=b
    · subst b; omega
    · have hlt : a<b := lt_of_le_of_ne hab he
      let c : Fin r := ⟨b.val-1,by omega⟩
      have hcb : c<b := by change b.val-1<b.val; omega
      have hac : a≤c := by change a.val≤b.val-1; omega
      have hdc : c.val-a.val<d := by change b.val-1-a.val<d; omega
      have h1 := ih (c.val-a.val) hdc c hac rfl
      have h2 := hf c b hac hcb
      rw [← hd]
      change f a+(b.val-1-a.val)≤f c at h1
      omega

lemma anti_rank_distance {r : ℕ} (f : Fin r→ℕ) (a b : Fin r) (hab : a≤b)
    (hf : ∀ i j : Fin r, j ≤ b → i < j → f j < f i) :
    f b+(b.val-a.val)≤f a := by
  generalize hd : b.val-a.val=d
  induction d using Nat.strong_induction_on generalizing a with
  | ind d ih =>
    by_cases he : a=b
    · subst a; omega
    · have hlt : a<b := lt_of_le_of_ne hab he
      let c : Fin r := ⟨a.val+1,by omega⟩
      have hac : a<c := by change a.val<a.val+1; omega
      have hcb : c≤b := by change a.val+1≤b.val; omega
      have hdc : b.val-c.val<d := by change b.val-(a.val+1)<d; omega
      have h1 := ih (b.val-c.val) hdc c hcb rfl
      have h2 := hf a c hcb hac
      rw [← hd]
      change f b+(b.val-(a.val+1))≤f c at h1
      omega

/-- Minimal number of projected gaps forces normalized differences to be exact
differences of coordinate ranks. No bound on the unnormalized spacings. -/
theorem normalized_gap {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.Nonempty) (he : (gaps F i).card=(levels F i).card)
    {x y : ℤ} (hx : x∈levels F i) (hy : y∈levels F i) :
    rankIn (gaps F i) (max (x-y) 0)=rankIn (levels F i) x-rankIn (levels F i) y := by
  let L := levels F i
  let G := gaps F i
  let r := L.card
  let o := L.orderIsoOfFin rfl
  let a := o.symm ⟨x,hx⟩
  let b := o.symm ⟨y,hy⟩
  have hxa : (o a).val=x := congrArg Subtype.val (o.apply_symm_apply ⟨x,hx⟩)
  have hyb : (o b).val=y := congrArg Subtype.val (o.apply_symm_apply ⟨y,hy⟩)
  have hxL : x∈L := hx
  have hyL : y∈L := hy
  have hxr : rankIn L x=a.val := by simp [rankIn,hxL,a,o]
  have hyr : rankIn L y=b.val := by simp [rankIn,hyL,b,o]
  let d (u v : Fin r) := rankIn G (max ((o u).val-(o v).val) 0)
  have hdmem (u v : Fin r) : max ((o u).val-(o v).val) 0∈G :=
    mem_gap F i (o u).property (o v).property
  have hdbound (u v : Fin r) : d u v<r := by
    have h := rankIn_bound (hdmem u v)
    change G.card=r at he
    change rankIn G (max ((o u).val-(o v).val) 0)<r
    omega
  have hzG : (0:ℤ)∈G := mem_image.mpr ⟨0,zero_mem_shadow hF,by simp⟩
  have hz := rankIn_zero G hzG (fun t ht=>gap_nonnegative F i ht)
  have hdiag (u : Fin r) : d u u=0 := by simp [d,hz]
  have hmono (u v w : Fin r) (hvu : v≤u) (huw : u<w) : d u v<d w v := by
    have hvu' : (o v).val≤(o u).val := o.monotone hvu
    have huw' : (o u).val<(o w).val := o.strictMono huw
    exact (rankIn_lt (hdmem u v) (hdmem w v)).mpr (by omega)
  have hanti (u v w : Fin r) (hwu : w≤u) (hvw : v<w) : d u w<d u v := by
    have hwu' : (o w).val≤(o u).val := o.monotone hwu
    have hvw' : (o v).val<(o w).val := o.strictMono hvw
    exact (rankIn_lt (hdmem u w) (hdmem u v)).mpr (by omega)
  change rankIn G (max (x-y) 0)=rankIn L x-rankIn L y
  rw [hxr,hyr,← hxa,← hyb]
  change d a b=a.val-b.val
  by_cases hab : b≤a
  · have h1 := mono_rank_distance (fun u=>d u b) b a hab (fun u w h1 h2=>hmono u b w h1 h2)
    rw [hdiag] at h1
    have hr0 : 0<r := Nat.zero_lt_of_lt a.isLt
    let z : Fin r := ⟨0,hr0⟩
    let t : Fin r := ⟨r-1,by omega⟩
    have h2 := anti_rank_distance (fun v=>d a v) z b (by change 0≤b.val; omega)
      (fun v w hbw hlt=>hanti a v w (hbw.trans hab) hlt)
    have h3 := mono_rank_distance (fun u=>d u z) a t (by change a.val≤r-1; omega)
      (fun u w _ hlt=>hmono u z w (by change 0≤u.val; omega) hlt)
    have h4 := hdbound t z
    change d a b+(b.val-0)≤d a z at h2
    change d a z+((r-1)-a.val)≤d t z at h3
    omega
  · have hlt : a<b := lt_of_not_ge hab
    have hle : (o a).val≤(o b).val := o.monotone hlt.le
    have hzero : d a b=0 := by simp [d,max_eq_right (by omega : (o a).val-(o b).val≤0),hz]
    omega


def hist {ι : Type*} (F : Finset (V ι)) (i : ι) (n : ℕ) : ℕ :=
  (F.filter (fun x=>rankIn (levels F i) (x i)=n)).card
def gapHist {ι : Type*} (F : Finset (V ι)) (i : ι) (n : ℕ) : ℕ :=
  ((shadow F).filter (fun x=>rankIn (gaps F i) (x i)=n)).card

lemma rankIn_eq {S : Finset ℤ} {x y : ℤ} (hx : x∈S) (hy : y∈S) :
    rankIn S x=rankIn S y ↔ x=y := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hh|hh
    · have h' := (rankIn_lt hx hy).mpr hh; omega
    · have h' := (rankIn_lt hy hx).mpr hh; omega
  · rintro rfl; rfl

lemma hist_fiber {ι : Type*} (F : Finset (V ι)) (i : ι) {x : ℤ}
    (hx : x∈levels F i) : hist F i (rankIn (levels F i) x)=(fiber F i x).card := by
  unfold hist
  congr 1
  ext z
  simp only [mem_filter,fiber]
  constructor
  · rintro ⟨hz,h⟩
    exact ⟨hz,(rankIn_eq (mem_image_of_mem _ hz) hx).mp h⟩
  · rintro ⟨hz,h⟩
    exact ⟨hz,by rw [h]⟩

lemma gapHist_fiber {ι : Type*} (F : Finset (V ι)) (i : ι) {x : ℤ}
    (hx : x∈gaps F i) : gapHist F i (rankIn (gaps F i) x)=(fiber (shadow F) i x).card := by
  unfold gapHist
  congr 1
  ext z
  simp only [mem_filter,fiber]
  constructor
  · rintro ⟨hz,h⟩
    exact ⟨hz,(rankIn_eq (mem_image_of_mem _ hz) hx).mp h⟩
  · rintro ⟨hz,h⟩
    exact ⟨hz,by rw [h]⟩

lemma rank_image_range {ι : Type*} (F : Finset (V ι)) (i : ι) :
    F.image (fun x=>rankIn (levels F i) (x i))=Finset.range (levels F i).card := by
  ext n
  constructor
  · intro hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (rankIn_bound (mem_image_of_mem _ hx))
  · intro hn
    let L := levels F i
    let a := (L.orderIsoOfFin rfl) ⟨n,mem_range.mp hn⟩
    have ha := a.property
    obtain ⟨x,hx,hx'⟩ := mem_image.mp ha
    refine mem_image.mpr ⟨x,hx,?_⟩
    rw [hx']
    exact rankIn_at L _

lemma hist_sum {ι : Type*} (F : Finset (V ι)) (i : ι) :
    ∑ t∈Finset.range (levels F i).card,hist F i t = F.card := by
  have h := card_eq_sum_card_image (fun x=>rankIn (levels F i) (x i)) F
  rw [rank_image_range F i] at h
  exact h.symm

lemma gapHist_sum {ι : Type*} (F : Finset (V ι)) (i : ι) :
    ∑ t∈Finset.range (gaps F i).card,gapHist F i t = (shadow F).card :=
  hist_sum (shadow F) i

lemma hist_positive {ι : Type*} (F : Finset (V ι)) (i : ι) {t : ℕ}
    (ht : t<(levels F i).card) : 1≤hist F i t := by
  let L := levels F i
  let a := (L.orderIsoOfFin rfl) ⟨t,ht⟩
  have ha := a.property
  obtain ⟨x,hx,hx'⟩ := mem_image.mp ha
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by rw [hx']; exact rankIn_at L _⟩⟩

lemma hist_upper {ι : Type*} (F : Finset (V ι)) (i : ι) {t : ℕ}
    (ht : t<(levels F i).card) (hb : (fiber (shadow F) i 0).card≤6) :
    hist F i t≤(if (fiber (shadow F) i 0).card=6 then 7
      else if (fiber (shadow F) i 0).card=5 then 6 else (fiber (shadow F) i 0).card) := by
  let L := levels F i
  let a := (L.orderIsoOfFin rfl) ⟨t,ht⟩
  have ha := a.property
  have he := hist_fiber F i ha
  rw [rankIn_at L ⟨t,ht⟩] at he
  rw [he]
  exact small_shadow_bound_six _ _ hb (card_le_card (shadow_fiber_subset F i a.val))

lemma gapHist_zero {ι : Type*} (F : Finset (V ι)) (i : ι) (hF : F.Nonempty) :
    gapHist F i 0=(fiber (shadow F) i 0).card := by
  have h0 : (0:ℤ)∈gaps F i := mem_image.mpr ⟨0,zero_mem_shadow hF,by simp⟩
  have hr := rankIn_zero _ h0 (fun _ ht=>gap_nonnegative F i ht)
  simpa [hr] using gapHist_fiber F i h0

lemma hist_cross {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.Nonempty) (he : (gaps F i).card=(levels F i).card)
    {a c : ℕ} (ha : a<(levels F i).card) (hc : c<a) :
    hist F i a+hist F i c-1≤(fiber (shadow F) i 0).card*gapHist F i (a-c) := by
  let L := levels F i
  let x := (L.orderIsoOfFin rfl) ⟨a,ha⟩
  let y := (L.orderIsoOfFin rfl) ⟨c,hc.trans ha⟩
  have hxy : y.val<x.val := (L.orderIsoOfFin rfl).strictMono (by exact hc)
  have hg : x.val-y.val∈gaps F i := by
    simpa [max_eq_left (by omega : 0≤x.val-y.val)] using mem_gap F i x.property y.property
  have hx := hist_fiber F i x.property
  have hy := hist_fiber F i y.property
  rw [rankIn_at L ⟨a,ha⟩] at hx
  rw [rankIn_at L ⟨c,hc.trans ha⟩] at hy
  have hg' := gapHist_fiber F i hg
  have hn := normalized_gap F i hF he x.property y.property
  rw [max_eq_left (by omega : 0≤x.val-y.val),rankIn_at L ⟨a,ha⟩,rankIn_at L ⟨c,hc.trans ha⟩] at hn
  rw [hn] at hg'
  rw [hx,hy,hg']
  exact cross_bound F i x.property y.property hxy

def catalog : List (List ℕ × ℕ) := [
  ([4,5], 5),
  ([5,4], 5),
  ([3,3,3], 3),
  ([3,3,3], 5),
  ([1,4,4], 4),
  ([2,4,3], 4),
  ([3,4,2], 4),
  ([4,1,4], 4),
  ([4,4,1], 4),
  ([2,2,2,3], 4),
  ([2,2,3,2], 4),
  ([2,3,2,2], 4),
  ([3,2,2,2], 4),
  ([1,2,2,2,2], 3),
  ([2,1,2,2,2], 3),
  ([2,2,1,2,2], 3),
  ([2,2,2,1,2], 3),
  ([2,2,2,2,1], 3),
  ([3,6], 5),
  ([6,3], 5)
]

set_option maxHeartbeats 0 in
theorem catalog_numeric (r b : ℕ) (s g : ℕ→ℕ)
    (hp : (r=2 ∧ b=5) ∨ (r=3 ∧ b=3) ∨ (r=3 ∧ b=4) ∨ (r=3 ∧ b=5) ∨
    (r=4 ∧ b=3) ∨ (r=4 ∧ b=4) ∨ (r=5 ∧ b=2) ∨ (r=5 ∧ b=3) ∨ (r=6 ∧ b=2))
    (hs : ∑ j∈Finset.range r,s j=9)
    (hg : ∑ j∈Finset.range r,g j≤7)
    (hg0 : g 0=b)
    (hpos : ∀ j<r,1≤s j ∧ s j≤(if b=5 then 6 else b) ∧ 1≤g j)
    (hcross : ∀ a<r,∀ c<a,s a+s c-1≤b*g (a-c)) :
    ((List.range r).map s,b)∈catalog := by
  rcases hp with h|h|h|h|h|h|h|h|h
  · obtain ⟨rfl,rfl⟩ := h
    have hp0 := hpos 0 (by decide)
    have hp1 := hpos 1 (by decide)
    have hc10 := hcross 1 (by decide) 0 (by decide)
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at hs hg
    norm_num at hp0 hp1 hc10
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
    norm_num at hp0 hp1 hp2 hc10 hc20 hc21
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
    norm_num at hp0 hp1 hp2 hc10 hc20 hc21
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
    norm_num at hp0 hp1 hp2 hc10 hc20 hc21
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
    norm_num at hp0 hp1 hp2 hp3 hc10 hc20 hc21 hc30 hc31 hc32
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
    norm_num at hp0 hp1 hp2 hp3 hc10 hc20 hc21 hc30 hc31 hc32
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
    norm_num at hp0 hp1 hp2 hp3 hp4 hc10 hc20 hc21 hc30 hc31 hc32 hc40 hc41 hc42 hc43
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
    norm_num at hp0 hp1 hp2 hp3 hp4 hc10 hc20 hc21 hc30 hc31 hc32 hc40 hc41 hc42 hc43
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
    norm_num at hp0 hp1 hp2 hp3 hp4 hp5 hc10 hc20 hc21 hc30 hc31 hc32 hc40 hc41 hc42 hc43 hc50 hc51 hc52 hc53 hc54
    simp [catalog,List.range_succ]
    omega

theorem coordinate_catalog {ι : Type*} (F : Finset (V ι)) (i : ι)
    (hF : F.card=9) (hD : (shadow F).card≤7)
    (hr : 2≤(levels F i).card) :
    ((List.range (levels F i).card).map (hist F i),(fiber (shadow F) i 0).card)∈catalog := by
  have hFn : F.Nonempty := card_pos.mp (by omega)
  have he := nine_gap_levels F i hF hD hr
  have hp := profile9 F i hF hD hr
  dsimp only at hp
  have hb : (fiber (shadow F) i 0).card≤5 := by
    rcases hp with h|h|h|h|h|h|h|h|h <;> omega
  apply catalog_numeric _ _ (hist F i) (gapHist F i) hp
  · change (∑ j∈Finset.range (levels F i).card,hist F i j)=9
    rw [hist_sum,hF]
  · change (∑ j∈Finset.range (levels F i).card,gapHist F i j)≤7
    rw [← he,gapHist_sum]; exact hD
  · exact gapHist_zero F i hFn
  · intro j hj
    have h1 := hist_positive F i hj
    have h2 := hist_upper F i hj (by omega)
    have h3 : 1≤gapHist F i j := hist_positive (shadow F) i (by change j<(gaps F i).card; rw [he]; exact hj)
    simpa [show (fiber (shadow F) i 0).card≠6 by omega] using And.intro h1 (And.intro h2 h3)
  · intro a ha c hc
    exact hist_cross F i hFn he ha hc

#print axioms coordinate_catalog

#print axioms normalized_gap
#print axioms profile9
#print axioms nine_gap_levels
end
end Erdos539Nine
