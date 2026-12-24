module
/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
public import LayerBook

@[expose] public section


/-! Private ink pays twice: deletion shrinks the palette and rebates the
two degree-wallet capacities. -/
namespace Trifference.ThreeBlock
open Finset
open scoped Classical
set_option maxHeartbeats 4000000

private theorem rebate_exceeds (Q h m : ℕ)
    (hh : h+1<Q) (hm : Q≤m+1) : Q*h < (h+1)*m := by
  have k := Nat.mul_le_mul_left (h+1) hm
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul] at k
  rw [Nat.mul_comm h Q] at k
  omega

private theorem choose_shifts_left (p d Q h m n : ℕ)
    (hp : 2≤p) (hd : 2≤d) (H : p+d+1=Q) (hl : d≤p)
    (hq : 6≤Q) (hh : 2≤h) (hhq : h+1<Q)
    (hm : Q≤m+1) (hn : Q≤n+1)
    (wp : Q≤p*(p+1)) (wd : Q≤d*(d+1)) :
    ∃ i j, i+j=h ∧ (i=0∨2≤i) ∧ (j=0∨2≤j) ∧
      Q≤p*(p+1)-rebate i ∧ Q≤d*(d+1)-rebate j ∧
      Q*h < rebate i*m+rebate j*n := by
  by_cases big : 4≤p
  · have k := Nat.mul_le_mul_left p (show 5≤p+1 by omega)
    have cap : Q+h+1≤p*(p+1) := by omega
    refine ⟨h,0,by omega,.inr hh,.inl rfl,?_,?_,?_⟩
    · simp [rebate,show h≠0 by omega]; omega
    · simpa [rebate] using wd
    · simpa [rebate,show h≠0 by omega] using rebate_exceeds Q h m hhq hm
  have pe : p=3 := by omega
  subst p
  by_cases special : Q=7 ∧ h=5
  · have de : d=3 := by omega
    subst d
    obtain ⟨rfl,rfl⟩ := special
    refine ⟨2,3,by decide,.inr (by decide),.inr (by decide),?_,?_,?_⟩
    all_goals simp [rebate]
    omega
  · have cap : Q+h+1≤12 := by omega
    refine ⟨h,0,by omega,.inr hh,.inl rfl,?_,?_,?_⟩
    · simp [rebate,show h≠0 by omega]; omega
    · simpa [rebate] using wd
    · simpa [rebate,show h≠0 by omega] using rebate_exceeds Q h m hhq hm

theorem choose_shifts (p d Q h m n : ℕ)
    (hp : 2≤p) (hd : 2≤d) (H : p+d+1=Q)
    (hq : 6≤Q) (hh : 2≤h) (hhq : h+1<Q)
    (hm : Q≤m+1) (hn : Q≤n+1)
    (wp : Q≤p*(p+1)) (wd : Q≤d*(d+1)) :
    ∃ i j, i+j=h ∧ (i=0∨2≤i) ∧ (j=0∨2≤j) ∧
      Q≤p*(p+1)-rebate i ∧ Q≤d*(d+1)-rebate j ∧
      Q*h < rebate i*m+rebate j*n := by
  by_cases hl : d≤p
  · exact choose_shifts_left p d Q h m n hp hd H hl hq hh hhq hm hn wp wd
  · obtain ⟨i,j,ij,hi,hj,wi,wj,pay⟩ :=
      choose_shifts_left d p Q h n m hd hp (by omega) (by omega) hq hh hhq hn hm wd wp
    exact ⟨j,i,by omega,hj,hi,wj,wi,by omega⟩

variable {W A B C : Type*} {s : Finset W} {a : W → A} {b : W → B}
variable {c : W → C}

private theorem collision4 [Fintype A] [Fintype B] [Fintype C]
    (h : Separates s a b c) (f : Faithful s a b c) (hc : Fintype.card C=4)
    (ha : 2≤Fintype.card A) (hb : 2≤Fintype.card B)
    {x y : W} (hx : x∈s) (hy : y∈s) (ne : x≠y)
    (ea : a x=a y) (eb : b x=b y) :
    s.card ≤ Fintype.card A+Fintype.card B := by
  let e := Fintype.equivFinOfCardEq hc
  let ink := e ∘ c
  have sh : Separates s a b ink := by
    intro x hx y hy z hz xy xz yz
    rcases h x hx y hy z hz xy xz yz with u|u|u
    · exact .inl u
    · exact .inr (.inl u)
    · exact .inr (.inr ⟨fun p => u.1 (e.injective p),
        fun p => u.2.1 (e.injective p),fun p => u.2.2 (e.injective p)⟩)
  have sf : Faithful s a b ink := fun x hx y hy u v w =>
    f x hx y hy u v (e.injective w)
  exact doubled_cell sh sf ha hb hx hy ne ea eb

/-- Private inks used by multiply-occupied cells pay back strictly more
than the cost of deleting them, provided each alphabet has at least q
symbols. -/
theorem collision_rebate [Fintype A] [Fintype B] [Fintype C]
    (h : Separates s a b c) (f : Faithful s a b c)
    (r d : ℕ) (hr : 2≤r) (hd : 2≤d)
    (sum : r+d = Fintype.card C+1)
    (wr : r+d≤r*(r-1)) (wd : r+d≤d*(d+1))
    (hm : Fintype.card C≤Fintype.card A) (hn : Fintype.card C≤Fintype.card B)
    {x y : W} (hx : x∈s) (hy : y∈s) (ne : x≠y)
    (ea : a x=a y) (eb : b x=b y) :
    s.card*(r+d) < Fintype.card A*(r*(r-1))+
      Fintype.card B*(d*(d+1)) := by
  have hr3 : 3≤r := by
    by_contra! h'
    have : r=2 := by omega
    subst r
    simp at wr
    omega
  by_cases low : Fintype.card C=4
  · have er : r=3 := by omega
    have ed : d=2 := by omega
    have cap := collision4 h f low (by omega) (by omega) hx hy ne ea eb
    subst r
    subst d
    omega
  have hq : 6≤r+d := by omega
  let bad := s.filter fun x => ∃ y ∈ s, x ≠ y ∧ a x=a y ∧ b x=b y
  let good := s \ bad
  let k := bad.card
  have hb : bad ⊆ s := filter_subset _ _
  have sub : good ⊆ s := sdiff_subset
  have eq : good.card+k=s.card := card_sdiff_add_card_eq_card hb
  have bx : x∈bad := mem_filter.mpr ⟨hx,y,hy,ne,ea,eb⟩
  have by' : y∈bad := mem_filter.mpr ⟨hy,x,hx,ne.symm,ea.symm,eb.symm⟩
  have k2 : 2≤k := by
    have hs : {x,y} ⊆ bad := by intro z hz; simp only [mem_insert,mem_singleton] at hz; grind
    have t := card_le_card hs
    rw [card_pair ne] at t
    exact t
  have injInk : Set.InjOn c ↑bad := by
    intro x hx y hy ec
    by_contra ne
    obtain ⟨z,hz,xz,ua,ub⟩ := (mem_filter.mp hx).2
    exact private_of_collision h f (hb hx) hz xz ua ub ⟨y,hb hy,ne,ec⟩
  have ik : (bad.image c).card=k := card_image_of_injOn injInk
  have kq : k≤Fintype.card C := by rw [←ik]; exact card_le_univ _
  by_cases empty : good=∅
  · have gs : s.card=k := by rw [empty,card_empty,zero_add] at eq; exact eq.symm
    have u := Nat.mul_le_mul_right (Fintype.card A) wr
    have v := Nat.mul_le_mul_right (Fintype.card B) wd
    have a := Nat.mul_le_mul_right (r+d) (show s.card≤Fintype.card A by omega)
    have b : 0<Fintype.card B*(d*(d+1)) := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
    simp only [Nat.mul_comm (r+d) (Fintype.card A),Nat.mul_comm (r*(r-1)) (Fintype.card A)] at u
    omega
  obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr empty
  have noInk (w : W) (hw : w∈good) : c w ∉ bad.image c := by
    intro e
    obtain ⟨v,hv,ec⟩ := mem_image.mp e
    have ne' : v≠w := by intro p; subst v; exact (mem_sdiff.mp hw).2 hv
    obtain ⟨u,hu,vu,pa,pb⟩ := (mem_filter.mp hv).2
    exact private_of_collision h f (hb hv) hu vu pa pb ⟨w,sub hw,ne',ec⟩
  let P := {i : C // i ∉ bad.image c}
  have pc : Fintype.card P=Fintype.card C-k := by
    change Fintype.card {i : C // i ∉ bad.image c}=_
    have ch : Fintype.card {i : C // i ∈ bad.image c}=k :=
      (Fintype.subtype_card (bad.image c) (fun _ => Iff.rfl)).trans ik
    rw [Fintype.card_subtype_compl,ch]
  let i0 : P := ⟨c z,noInk z hz⟩
  have ppos : 0<Fintype.card P := Fintype.card_pos_iff.mpr ⟨i0⟩
  have kk : k+1<r+d := by omega
  let ink : W → P := fun w => if hw : w∈good then ⟨c w,noInk w hw⟩ else i0
  have ec (w : W) (hw : w∈good) : (ink w).val=c w := by simp [ink,hw]
  have lift (x : W) (hx : x∈good) (y : W) (hy : y∈good) (e : ink x=ink y) :
      c x=c y := by simpa only [ec x hx,ec y hy] using congrArg Subtype.val e
  have sh : Separates good a b ink := by
    intro x hx y hy z hz xy xz yz
    rcases h x (sub hx) y (sub hy) z (sub hz) xy xz yz with u|u|u
    · exact .inl u
    · exact .inr (.inl u)
    · exact .inr (.inr ⟨fun e => u.1 (lift x hx y hy e),
        fun e => u.2.1 (lift x hx z hz e),fun e => u.2.2 (lift y hy z hz e)⟩)
  have sf : Faithful good a b ink := fun x hx y hy u v w =>
    f x (sub hx) y (sub hy) u v (lift x hx y hy w)
  have simple : ∀ x∈good, ∀ y∈good, a x=a y → b x=b y → x=y := by
    intro x hx y hy u v
    by_contra ne
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨sub hx,y,sub hy,ne,u,v⟩)
  have ep : r-1+1=r := by omega
  have wp : r+d≤(r-1)*((r-1)+1) := by rw [ep,Nat.mul_comm]; exact wr
  obtain ⟨i,j,ij,hi,hj,wi,wj,loss⟩ :=
    choose_shifts (r-1) d (r+d) k (Fintype.card A) (Fintype.card B)
      (by omega) hd (by omega) hq k2 kk (by omega) (by omega) wp wd
  let L := r*(r-1)-rebate i
  let M := d*(d+1)-rebate j
  have wL : r+d≤L := by simpa [L,ep,Nat.mul_comm] using wi
  have wM : r+d≤M := wj
  have row (t : ℕ) : t*(2*(r-1)+1-i-t)≤L := by
    have a := shifted_wallet (r-1) i t (by omega) hi (by omega)
    have b := Nat.mul_le_mul_left t (show 2*(r-1)+1-i-t≤2*(r-1)+1-i-t+(if t=1 then 1 else 0) by omega)
    rw [ep,Nat.mul_comm (r-1) r] at a
    exact b.trans a
  have col (t : ℕ) : t*(2*d+1-j-t+(if t=1 then 1 else 0))≤M :=
    shifted_wallet d j t hd hj (by omega)
  have pay (u v : ℕ) (hu : 0<u) (hv : 0<v) (hc : u+v≤Fintype.card P+1) :
      r+d+(if v=1 then 1 else 0) ≤
        (2*(r-1)+1-i-u)+(2*d+1-j-v+(if v=1 then 1 else 0)) := by omega
  have cap := tariff_cap (t := core good a b) (filter_subset _ _)
    (fun _ hx => hx) (fun _ hx _ _ _ => .inl hx) sh sf simple
    (r+d) L M (fun t => 2*(r-1)+1-i-t)
    (fun t => 2*d+1-j-t+(if t=1 then 1 else 0)) wL wM row col pay
  have splitL : L+rebate i=r*(r-1) := by unfold L; omega
  have splitM : M+rebate j=d*(d+1) := by unfold M; omega
  have totalL := congrArg (Fintype.card A * ·) splitL
  have totalM := congrArg (Fintype.card B * ·) splitM
  have size := congrArg (· * (r+d)) eq
  rw [Nat.add_mul] at size
  rw [Nat.mul_add] at totalL totalM
  rw [Nat.mul_comm (rebate i) (Fintype.card A),Nat.mul_comm (rebate j) (Fintype.card B),
    Nat.mul_comm (r+d) k] at loss
  omega

/-- Unrestricted supporting line for every adjacent layer with sufficiently
large row and column alphabets. A collision is necessarily suboptimal. -/
theorem adjacent_exact_cap [Fintype A] [Fintype B] [Fintype C]
    (h : Separates s a b c) (f : Faithful s a b c)
    (r d : ℕ) (hr : 2≤r) (hd : 2≤d)
    (sum : r+d = Fintype.card C+1)
    (wr : r+d≤r*(r-1)) (wd : r+d≤d*(d+1))
    (hm : Fintype.card C≤Fintype.card A) (hn : Fintype.card C≤Fintype.card B) :
    s.card*(r+d) ≤ Fintype.card A*(r*(r-1))+
      Fintype.card B*(d*(d+1)) := by
  by_cases simple : ∀ x∈s, ∀ y∈s, a x=a y → b x=b y → x=y
  · exact adjacent_simple_cap h f simple r d hr hd sum wr wd
  push Not at simple
  obtain ⟨x,hx,y,hy,ea,eb,ne⟩ := simple
  exact (collision_rebate h f r d hr hd sum wr wd hm hn hx hy ne ea eb).le

namespace LayerBook

private theorem interior_choose (q k : ℕ) (hk : 0<k) (h : k<q) :
    q≤q.choose k := by
  induction q generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases e : k=1
    · subst k; simp
    by_cases e' : k=n
    · subst k
      rw [←Nat.choose_symm (show n≤n+1 by omega),show n+1-n=1 by omega]
      simp
    have a := ih k hk (by omega)
    have b : 0<n.choose (k-1) := Nat.choose_pos (by omega)
    rw [Nat.choose_succ_left _ _ hk]
    omega

private theorem mix_min (q a b u v : ℕ) (ha : q≤a) (hb : q≤b) (h : 0<u+v) :
    q≤u*a+v*b := by
  by_cases z : u=0
  · have k := Nat.mul_le_mul_right b (show 1≤v by omega)
    simp only [one_mul] at k
    omega
  · have k := Nat.mul_le_mul_right a (show 1≤u by omega)
    simp only [one_mul] at k
    omega

/-- The unrestricted exact maximum: the same two Boolean layers attain
the sharp bill, and every multiply occupied cell loses strictly. -/
theorem exact_adjacent_mixture [Fintype C] (r d u v : ℕ)
    (hr : 2≤r) (hd : 2≤d) (hs : r+d=Fintype.card C+1)
    (wr : r+d≤r*(r-1)) (wd : r+d≤d*(d+1)) (mix : 0<u+v) :
    IsGreatest {N : ℕ | ∃ (a : Fin N → MixRows C d u v)
      (b : Fin N → MixCols C r u v) (c : Fin N → C),
      Separates univ a b c ∧ Faithful univ a b c}
      (Fintype.card (MixWords C d u v)) := by
  obtain ⟨a,b,c,h,f,s,eq⟩ := adjacent_layers (C := C) r d u v hr (by omega) hs
  have hr3 : 3≤r := by
    by_contra! h'
    have : r=2 := by omega
    subst r; simp at wr; omega
  have hm : Fintype.card C≤Fintype.card (MixRows C d u v) := by
    have a : Fintype.card C≤Fintype.card (Layer C (d-1)) := by
      rw [layer_card]; exact interior_choose _ _ (by omega) (by omega)
    have b : Fintype.card C≤Fintype.card (Layer C (d+1-1)) := by
      rw [layer_card]; exact interior_choose _ _ (by omega) (by omega)
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    exact mix_min _ _ _ _ _ a b mix
  have hn : Fintype.card C≤Fintype.card (MixCols C r u v) := by
    have a : Fintype.card C≤Fintype.card (Layer C (r-1)) := by
      rw [layer_card]; exact interior_choose _ _ (by omega) (by omega)
    have b : Fintype.card C≤Fintype.card (Layer C (r-1-1)) := by
      rw [layer_card]; exact interior_choose _ _ (by omega) (by omega)
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    exact mix_min _ _ _ _ _ a b mix
  let e := (Fintype.equivFin (MixWords C d u v)).symm
  refine ⟨⟨a ∘ e,b ∘ e,c ∘ e,?_,?_⟩,?_⟩
  · intro x _ y _ z _ xy xz yz
    exact h _ (mem_univ _) _ (mem_univ _) _ (mem_univ _)
      (mt (fun q => e.injective q) xy) (mt (fun q => e.injective q) xz)
      (mt (fun q => e.injective q) yz)
  · intro x _ y _ p q w
    exact e.injective (f _ (mem_univ _) _ (mem_univ _) p q w)
  · rintro N ⟨a',b',c',h',f'⟩
    have cap := adjacent_exact_cap h' f' r d hr hd hs wr wd hm hn
    simp only [card_univ,Fintype.card_fin] at cap
    rw [←eq] at cap
    exact Nat.le_of_mul_le_mul_right cap (by omega)

#print axioms exact_adjacent_mixture

/-- The adjacent-layer maximum in closed form: with `q = Fintype.card C` and
`r + d = q + 1`, the mixture of `u` copies of the `(r,d)` layer and `v` copies of the
`(r-1,d+1)` layer has exactly `u·r·C(q,d-1) + v·(r-1)·C(q,d)` words at the maximum. -/
theorem mixWords_card [Fintype C] (r d u v : ℕ) (hd : 1≤d)
    (hs : r+d=Fintype.card C+1) :
    Fintype.card (MixWords C d u v) =
      u*(r*(Fintype.card C).choose (d-1))+
        v*((r-1)*(Fintype.card C).choose d) := by
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,incidence_card]
  have e1 : Fintype.card C-(d-1) = r := by omega
  have e2 : d+1-1 = d := by omega
  have e3 : Fintype.card C-d = r-1 := by omega
  rw [e1,e2,e3,Nat.mul_comm _ r,Nat.mul_comm _ (r-1)]

theorem exact_mixture_closed [Fintype C] (r d u v : ℕ)
    (hr : 2≤r) (hd : 2≤d) (hs : r+d=Fintype.card C+1)
    (wr : r+d≤r*(r-1)) (wd : r+d≤d*(d+1)) (mix : 0<u+v) :
    IsGreatest {N : ℕ | ∃ (a : Fin N → MixRows C d u v)
      (b : Fin N → MixCols C r u v) (c : Fin N → C),
      Separates univ a b c ∧ Faithful univ a b c}
      (u*(r*(Fintype.card C).choose (d-1))+
        v*((r-1)*(Fintype.card C).choose d)) := by
  rw [← mixWords_card r d u v (by omega) hs]
  exact exact_adjacent_mixture r d u v hr hd hs wr wd mix

#print axioms mixWords_card
#print axioms exact_mixture_closed
end LayerBook

#print axioms choose_shifts
#print axioms collision_rebate
#print axioms adjacent_exact_cap
end Trifference.ThreeBlock
