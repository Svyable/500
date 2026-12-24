/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import HeavyFibreBudget
open scoped Pointwise
open Finset Erdos539Small Erdos539Eight
namespace Erdos539Stack
noncomputable section
open Classical

/-- An increasing path of distinct large fibres whose consecutive
positive-gap buckets are singletons must pay one zero shadow per
vertex, plus one. Nonconsecutive gaps may have arbitrary size.
The proof transports a varying coordinate along the path, orders
its fibre minima in reverse, then injects them into the zero bucket. -/
theorem singleton_gap_path_budget {ι : Type*} (F : Finset (V ι)) (i : ι)
    (r : ℕ) (hr : 0<r) (t : ℕ→ℤ)
    (ht : ∀ k<r,t k∈F.image (fun x=>x i))
    (hmono : ∀ k,k+1<r→t k<t (k+1))
    (hgap : ∀ k,k+1<r→(fiber (shadow F) i (t (k+1)-t k)).card=1)
    (hsize : ∀ k<r,(fiber (shadow F) i 0).card<2*(fiber F i (t k)).card)
    (hfirst : 2≤(fiber F i (t 0)).card) :
    r+1≤(fiber (shadow F) i 0).card := by
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1<(fiber F i (t 0)).card by omega)
  obtain ⟨j,hj⟩ : ∃ j,x j≠y j := by
    by_contra! h
    exact hxy (funext h)
  have hv (k : ℕ) (hk : k<r) : ∃ x∈fiber F i (t k),∃ y∈fiber F i (t k),x j≠y j := by
    induction k with
    | zero => exact ⟨x,hx,y,hy,hj⟩
    | succ k ih =>
      obtain ⟨u,hu,v,hv',hne⟩ := ih (by omega)
      by_contra! hconst
      have hlow := constant_fiber_double_cost (fiber F i (t k)) (fiber F i (t (k+1))) j hu hv' hne hconst
      have hhigh := cross_diff_card F i (hmono k hk)
      rw [hgap k hk, mul_one, ←cross_diff_symm] at hhigh
      have hs := hsize (k+1) hk
      omega
  let J (k : ℕ) := (fiber F i (t k)).image (fun x=>x j)
  have hJ (k : ℕ) (hk : k<r) : (J k).Nonempty :=
    (level_nonempty F i (ht k hk)).image _
  let m (k : ℕ) := if hk : k<r then (J k).min' (hJ k hk) else 0
  have hm (k : ℕ) (hk : k<r) : m k∈J k := by
    simp only [m,dite_eq_left hk]
    exact min'_mem _ _
  have hmin (k : ℕ) (hk : k<r) (z : ℤ) (hz : z∈J k) : m k≤z := by
    simp only [m,dite_eq_left hk]
    exact min'_le _ _ hz
  have hgt (k : ℕ) (hk : k<r) : ∃ w∈fiber F i (t k), m k<w j := by
    obtain ⟨u,hu,v,hv',hne⟩ := hv k hk
    have hu' := hmin k hk (u j) (mem_image_of_mem _ hu)
    have hv'' := hmin k hk (v j) (mem_image_of_mem _ hv')
    by_cases hu0 : m k<u j
    · exact ⟨u,hu,hu0⟩
    · exact ⟨v,hv',by omega⟩
  have hanti (k : ℕ) (hk : k+1<r) : m (k+1)<m k := by
    obtain ⟨u,hu,hu'⟩ := hgt (k+1) hk
    obtain ⟨v,hv',hveq⟩ := mem_image.mp (hm k (by omega))
    have h := unique_shadow_stack F i j (hmono k hk) (hgap k hk) (hv (k+1) hk) hu hv'
    omega
  have hseq : ∀ k<r, t 0≤t k ∧ m k≤m 0 := by
    intro k hk
    induction k with
    | zero => exact ⟨le_rfl,le_rfl⟩
    | succ k ih =>
      have h := ih (by omega)
      exact ⟨h.1.trans (hmono k hk).le, (hanti k hk).le.trans h.2⟩
  have hstrict : ∀ a b : ℕ, a<b→b<r→m b<m a := by
    intro a b
    induction b with
    | zero => omega
    | succ b ih =>
      intro hab hb
      by_cases he : a=b
      · subst a
        exact hanti b hb
      · exact (hanti b hb).trans (ih (by omega) (by omega))
  obtain ⟨w,hw,hwgt⟩ := hgt 0 hr
  let Y (k : ℕ) : V ι := if hk : k<r then (mem_image.mp (hm k hk)).choose else w
  have hY (k : ℕ) (hk : k<r) : Y k∈fiber F i (t k) ∧ (Y k) j=m k := by
    simp only [Y,dite_eq_left hk]
    exact (mem_image.mp (hm k hk)).choose_spec
  have hwF := (mem_filter.mp hw).1
  have hwi := (mem_filter.mp hw).2
  let Z := (fiber (shadow F) i 0).erase 0
  have hcard : (range r).card≤Z.card := by
    apply card_le_card_of_injOn (fun k=>pos (w-Y k))
    · intro k hk
      have hk' := mem_range.mp hk
      have hy := hY k hk'
      have hys := hseq k hk'
      have hyi := (mem_filter.mp hy.1).2
      have hjpos : 0<w j-(Y k) j := by rw [hy.2]; omega
      refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_shadow hwF (mem_filter.mp hy.1).1,?_⟩⟩
      · intro hzero
        have h := congrFun hzero j
        change max (w j-(Y k) j) 0=0 at h
        omega
      · simp [pos,hwi,hyi,max_eq_right (sub_nonpos.mpr hys.1)]
    · intro a ha b hb he
      have ha' := mem_range.mp ha
      have hb' := mem_range.mp hb
      have haY := (hY a ha').2
      have hbY := (hY b hb').2
      have h1 := hseq a ha'
      have h2 := hseq b hb'
      have hp := congrFun he j
      change max (w j-(Y a) j) 0=max (w j-(Y b) j) 0 at hp
      rw [haY,hbY] at hp
      have hmab : m a=m b := by omega
      by_contra hn
      rcases lt_or_gt_of_ne hn with hlt|hlt
      · exact (ne_of_lt (hstrict a b hlt hb')) hmab.symm
      · exact (ne_of_lt (hstrict b a hlt ha')) hmab
  have hzero : (0:V ι)∈fiber (shadow F) i 0 := by
    exact mem_filter.mpr ⟨zero_mem_shadow ⟨w,hwF⟩,rfl⟩
  rw [card_range] at hcard
  change r≤((fiber (shadow F) i 0).erase 0).card at hcard
  rw [card_erase_of_mem hzero] at hcard
  omega

#print axioms singleton_gap_path_budget
end
end Erdos539Stack
