module

/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ScaledTilt
noncomputable section

abbrev Point := ℝ × ℝ
abbrev Grid (k : ℕ) := Fin k × Fin k

def box (L : ℝ) (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ L ∧ 0 ≤ p.2 ∧ p.2 ≤ L

def aligned (a p : Point) : Prop :=
  a.1 < p.1 ∧ p.1 < a.1 + 1 ∧ a.2 < p.2 ∧ p.2 < a.2 + 1

def halfOpen (a p : Point) : Prop :=
  a.1 ≤ p.1 ∧ p.1 < a.1 + 1 ∧ a.2 ≤ p.2 ∧ p.2 < a.2 + 1

def tilted (b c s : ℝ) (o p : Point) : Prop :=
  |c * (p.1 - o.1) + s * (p.2 - o.2)| < b/2 ∧
  |-s * (p.1 - o.1) + c * (p.2 - o.2)| < b/2

def tiltedClosed (b c s : ℝ) (o p : Point) : Prop :=
  |c * (p.1 - o.1) + s * (p.2 - o.2)| ≤ b/2 ∧
  |-s * (p.1 - o.1) + c * (p.2 - o.2)| ≤ b/2

structure Packing (k : ℕ) (b c s L : ℝ) where
  a : Grid k → Point
  o : Point
  aligned_box : ∀ i, 0 ≤ (a i).1 ∧ (a i).1 + 1 ≤ L ∧ 0 ≤ (a i).2 ∧ (a i).2 + 1 ≤ L
  aligned_disjoint : ∀ i j, i ≠ j → ∀ p, aligned (a i) p → ¬ aligned (a j) p
  tilted_box : ∀ p, tiltedClosed b c s o p → box L p
  tilted_disjoint : ∀ i p, aligned (a i) p → ¬ tilted b c s o p

private theorem probe_aligned (k : ℕ) (t a : ℝ)
    (lo : t - 1 < a) (hi : a ≤ (k : ℝ) - 1 + t) :
    ∃ i : Fin k, a ≤ (i.val : ℝ) + t ∧ (i.val : ℝ) + t < a + 1 := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero] at hi
    linarith
  | succ k ih =>
    rw [Nat.cast_succ] at hi
    by_cases h : a ≤ (k : ℝ) - 1 + t
    · obtain ⟨i, h₁, h₂⟩ := ih h
      exact ⟨i.castSucc, h₁, h₂⟩
    · exact ⟨Fin.last k, by change a ≤ (k : ℝ) + t; linarith,
        by change (k : ℝ) + t < a + 1; linarith⟩

private theorem probe_near_succ (k : ℕ) (g h x : ℝ)
    (hg : g < 1) (hh : g < 2*h) (hpos : 0 < h)
    (lo : g - h < x) (hi : x < ((k+1 : ℕ) : ℝ) + h) :
    ∃ i : Fin (k+1), ∃ t : ℝ, g < t ∧ t < 1 ∧ |(i.val : ℝ) + t - x| < h := by
  induction k with
  | zero =>
    let l := max g (x - h)
    let r := min 1 (x + h)
    have h₀ : l < r := by
      dsimp [l, r]
      simp only [max_lt_iff, lt_min_iff]
      simp only [Nat.zero_add, Nat.cast_one] at hi
      exact ⟨⟨hg, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hl : l < (l+r)/2 := by linarith
    have hr : (l+r)/2 < r := by linarith
    refine ⟨0, (l+r)/2, ?_, ?_, ?_⟩
    · exact lt_of_le_of_lt (le_max_left _ _) hl
    · exact lt_of_lt_of_le hr (min_le_left _ _)
    · rw [Fin.val_zero, Nat.cast_zero]
      exact abs_lt.mpr ⟨by have := lt_of_le_of_lt (le_max_right g (x-h)) hl; linarith,
        by have := lt_of_lt_of_le hr (min_le_right 1 (x+h)); linarith⟩
  | succ k ih =>
    by_cases hp : x < ((k+1 : ℕ) : ℝ)+h
    · obtain ⟨i,t,ht,ht',hx⟩ := ih hp
      exact ⟨i.castSucc,t,ht,ht',hx⟩
    · let y := x - ((k+1 : ℕ) : ℝ)
      have hy₁ : g-h < y := by dsimp [y]; linarith
      have hy₂ : y < 1+h := by
        dsimp [y]
        rw [Nat.cast_succ] at hi
        linarith
      let l := max g (y-h)
      let r := min 1 (y+h)
      have h₀ : l < r := by
        dsimp [l, r]
        simp only [max_lt_iff, lt_min_iff]
        exact ⟨⟨hg, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hl : l < (l+r)/2 := by linarith
      have hr : (l+r)/2 < r := by linarith
      refine ⟨Fin.last (k+1), (l+r)/2, ?_, ?_, ?_⟩
      · exact lt_of_le_of_lt (le_max_left _ _) hl
      · exact lt_of_lt_of_le hr (min_le_left _ _)
      · change |((k+1 : ℕ) : ℝ) + (l+r)/2 - x| < h
        exact abs_lt.mpr ⟨by have := lt_of_le_of_lt (le_max_right g (y-h)) hl; dsimp [y] at this; linarith,
          by have := lt_of_lt_of_le hr (min_le_right 1 (y+h)); dsimp [y] at this; linarith⟩

private theorem aligned_inside_halfopen (a p : Point) {d : ℝ}
    (hp : halfOpen a p) (hd : 0 < d) (hx : d < a.1+1-p.1) (hy : d < a.2+1-p.2) :
    aligned a (p.1+d,p.2+d) := by
  rcases hp with ⟨h₁,h₂,h₃,h₄⟩
  refine ⟨?_,?_,?_,?_⟩ <;> dsimp <;> linarith

private theorem halfopen_overlap {a b p : Point} (ha : halfOpen a p) (hb : halfOpen b p) :
    ∃ z, aligned a z ∧ aligned b z := by
  let m := min (min (a.1+1-p.1) (a.2+1-p.2)) (min (b.1+1-p.1) (b.2+1-p.2))
  have hm : 0 < m := by
    dsimp [m]
    simp only [lt_min_iff]
    exact ⟨⟨by linarith [ha.2.1], by linarith [ha.2.2.2]⟩,
      ⟨by linarith [hb.2.1], by linarith [hb.2.2.2]⟩⟩
  have hd : m/2 < m := by linarith
  refine ⟨(p.1+m/2,p.2+m/2),
    aligned_inside_halfopen a p ha (by linarith) (lt_of_lt_of_le hd ?_) (lt_of_lt_of_le hd ?_),
    aligned_inside_halfopen b p hb (by linarith) (lt_of_lt_of_le hd ?_) (lt_of_lt_of_le hd ?_)⟩
  · exact le_trans (min_le_left _ _) (min_le_left _ _)
  · exact le_trans (min_le_left _ _) (min_le_right _ _)
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)

private theorem probe_full {k : ℕ} {b c s L u v : ℝ} (P : Packing k b c s L)
    (hu : L-k < u) (hu' : u < 1) (hv : L-k < v) (hv' : v < 1)
    (j : Grid k) :
    ∃ i, halfOpen (P.a i) ((j.1.val : ℝ)+u,(j.2.val : ℝ)+v) := by
  classical
  have hf : ∀ i, ∃ j : Grid k, halfOpen (P.a i) ((j.1.val : ℝ)+u,(j.2.val : ℝ)+v) := by
    intro i
    rcases P.aligned_box i with ⟨h₁,h₂,h₃,h₄⟩
    obtain ⟨a,ha,ha'⟩ := probe_aligned k u (P.a i).1 (by linarith) (by linarith)
    obtain ⟨b,hb,hb'⟩ := probe_aligned k v (P.a i).2 (by linarith) (by linarith)
    exact ⟨(a,b),ha,ha',hb,hb'⟩
  choose f hf using hf
  have hinj : Function.Injective f := by
    intro i l h
    by_contra hne
    have hl := hf l
    rw [← h] at hl
    obtain ⟨z,hz,hz'⟩ := halfopen_overlap (hf i) hl
    exact P.aligned_disjoint i l hne z hz hz'
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hinj j
  exact ⟨i,hi ▸ hf i⟩


private theorem angle_bounds {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hu : c^2+s^2=1) : c ≤ 1 ∧ s ≤ 1 ∧ 1 ≤ c+s := by
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have ht := mul_pos (show 0 < c-1 by linarith) (show 0 < c+1 by linarith)
    nlinarith [sq_nonneg s]
  · by_contra! h
    have ht := mul_pos (show 0 < s-1 by linarith) (show 0 < s+1 by linarith)
    nlinarith [sq_nonneg c]
  · by_contra! h
    have ht := mul_pos (show 0 < 1-(c+s) by linarith) (show 0 < 1+(c+s) by linarith)
    nlinarith [mul_nonneg hc hs]

private theorem abs_two {c s x y : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    |c*x+s*y| ≤ c*|x|+s*|y| := by
  calc
    _ ≤ |c*x| + |s*y| := abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hs]

private theorem inscribed {b c s h : ℝ} {o p : Point} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hcs : 0 < c+s) (hh : (c+s)*h = b/2)
    (hx : |p.1-o.1| < h) (hy : |p.2-o.2| < h) : tilted b c s o p := by
  let m := max |p.1-o.1| |p.2-o.2|
  have hm : m < h := max_lt_iff.mpr ⟨hx,hy⟩
  have ha : |p.1-o.1| ≤ m := le_max_left _ _
  have hb : |p.2-o.2| ≤ m := le_max_right _ _
  have ht : (c+s)*m < b/2 := by rw [← hh]; exact mul_lt_mul_of_pos_left hm hcs
  constructor
  · calc
      _ ≤ c*|p.1-o.1|+s*|p.2-o.2| := abs_two hc hs
      _ ≤ (c+s)*m := by
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left ha hc) (mul_le_mul_of_nonneg_left hb hs)
      _ < _ := ht
  · have hneg : |-(p.1-o.1)| ≤ m := by simpa only [abs_neg] using ha
    calc
      _ = |s * (-(p.1-o.1)) + c*(p.2-o.2)| := by ring_nf
      _ ≤ s*|-(p.1-o.1)|+c*|p.2-o.2| := abs_two hs hc
      _ ≤ (c+s)*m := by
        rw [add_mul, add_comm (c*m)]
        exact add_le_add (mul_le_mul_of_nonneg_left hneg hs) (mul_le_mul_of_nonneg_left hb hc)
      _ < _ := ht

private theorem center_margin {k : ℕ} {b c s L : ℝ} (P : Packing k b c s L)
    (hb : 0 < b) (hc : 0 ≤ c) (hs : 0 ≤ s) (hc' : c ≤ 1) (hs' : s ≤ 1) :
    b/2 ≤ P.o.1 ∧ P.o.1 ≤ L-b/2 ∧ b/2 ≤ P.o.2 ∧ P.o.2 ≤ L-b/2 := by
  have hbox (x y : ℝ) (hx : |x| ≤ b/2) (hy : |y| ≤ b/2)
      (h0 : x = 0 ∨ y = 0) : box L (P.o.1+x,P.o.2+y) := by
    apply P.tilted_box
    unfold tiltedClosed
    dsimp
    rw [add_sub_cancel_left, add_sub_cancel_left]
    rcases h0 with rfl | rfl <;>
      simp only [mul_zero, zero_add, add_zero, neg_mul, abs_neg, abs_mul,
        abs_of_nonneg hc, abs_of_nonneg hs]
    · exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hy hs, mul_le_mul_of_nonneg_right hs' (show 0 ≤ b/2 by linarith)],
        by nlinarith [mul_le_mul_of_nonneg_left hy hc, mul_le_mul_of_nonneg_right hc' (show 0 ≤ b/2 by linarith)]⟩
    · exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hx hc, mul_le_mul_of_nonneg_right hc' (show 0 ≤ b/2 by linarith)],
        by nlinarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_right hs' (show 0 ≤ b/2 by linarith)]⟩
  have hx₁ := hbox (-(b/2)) 0 (by rw [abs_neg,abs_of_nonneg (show 0 ≤ b/2 by linarith)]) (by simp; linarith) (Or.inr rfl)
  have hx₂ := hbox (b/2) 0 (by rw [abs_of_nonneg (show 0 ≤ b/2 by linarith)]) (by simp; linarith) (Or.inr rfl)
  have hy₁ := hbox 0 (-(b/2)) (by simp; linarith) (by simp only [abs_neg]; rw [abs_of_nonneg (show 0 ≤ b/2 by linarith)]) (Or.inl rfl)
  have hy₂ := hbox 0 (b/2) (by simp; linarith) (by rw [abs_of_nonneg (show 0 ≤ b/2 by linarith)]) (Or.inl rfl)
  exact ⟨by linarith [hx₁.1], by linarith [hx₂.2.1],
    by linarith [hy₁.2.2.1], by linarith [hy₂.2.2.2]⟩

/-- Every packing with exactly one freely placed square at the specified angle
with side b obeys the sharp constraint when b ≤ c+s. The pairs (c,s) are cosine/sine on the first quadrant. -/
theorem lower_truncated {k : ℕ} {b c s L : ℝ} (hk : 0 < k) (hb : 0 < b) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hu : c^2+s^2=1) (P : Packing k b c s L) :
    (k : ℝ) + min 1 (b/(c+s)) ≤ L := by
  obtain ⟨hc',hs',hcs⟩ := angle_bounds hc hs hu
  have hsum : 0 < c+s := by linarith
  let g := L-(k : ℝ)
  let h := (b/2)/(c+s)
  have hpos : 0 < h := div_pos (by linarith) hsum
  have hh : (c+s)*h = b/2 := by
    dsimp [h]
    rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hsum)]
  have hhalf : h ≤ b/2 := (div_le_iff₀ hsum).2 (by nlinarith [mul_nonneg hb.le (show 0 ≤ c+s-1 by linarith)])
  by_contra! hfail
  have h2 : 2*h = b/(c+s) := by dsimp [h]; rw [← mul_div_assoc]; ring
  have ha := min_le_right (1 : ℝ) (b/(c+s))
  have hb' := min_le_left (1 : ℝ) (b/(c+s))
  have hg : g < 2*h := by dsimp [g]; rw [h2]; linarith
  have hg1 : g < 1 := by dsimp [g]; linarith
  obtain ⟨hx₁,hx₂,hy₁,hy₂⟩ := center_margin P hb hc hs hc' hs'
  have near (x : ℝ) (h₁ : b/2 ≤ x) (h₂ : x ≤ L-b/2) :
      ∃ i : Fin k, ∃ t : ℝ, g < t ∧ t < 1 ∧ |(i.val : ℝ)+t-x| < h := by
    have hlo : g-h < x := by linarith
    have hhi : x < (k : ℝ)+h := by dsimp [g] at hg; linarith
    cases k with
    | zero => omega
    | succ k => exact probe_near_succ k g h x hg1 hg hpos hlo hhi
  obtain ⟨a,u,hu₁,hu₂,hx⟩ := near P.o.1 hx₁ hx₂
  obtain ⟨b,v,hv₁,hv₂,hy⟩ := near P.o.2 hy₁ hy₂
  obtain ⟨i,hi⟩ := probe_full P hu₁ hu₂ hv₁ hv₂ (a,b)
  let p : Point := ((a.val : ℝ)+u,(b.val : ℝ)+v)
  change halfOpen (P.a i) p at hi
  change |p.1-P.o.1| < h at hx
  change |p.2-P.o.2| < h at hy
  let m := min (min ((P.a i).1+1-p.1) ((P.a i).2+1-p.2))
    (min (h-(p.1-P.o.1)) (h-(p.2-P.o.2)))
  have hm : 0 < m := by
    dsimp [m]
    simp only [lt_min_iff]
    exact ⟨⟨by linarith [hi.2.1], by linarith [hi.2.2.2]⟩,
      ⟨by linarith [(abs_lt.mp hx).2], by linarith [(abs_lt.mp hy).2]⟩⟩
  have hd : m/2 < m := by linarith
  let z : Point := (p.1+m/2,p.2+m/2)
  have hal : aligned (P.a i) z :=
    aligned_inside_halfopen _ _ hi (by linarith)
      (lt_of_lt_of_le hd (le_trans (min_le_left _ _) (min_le_left _ _)))
      (lt_of_lt_of_le hd (le_trans (min_le_left _ _) (min_le_right _ _)))
  apply P.tilted_disjoint i z hal
  apply inscribed hc hs hsum hh
  · rw [abs_lt]
    have hdm := lt_of_lt_of_le hd (le_trans (min_le_right _ _) (min_le_left _ _))
    dsimp only [z]
    exact ⟨by linarith [(abs_lt.mp hx).1], by linarith⟩
  · rw [abs_lt]
    have hdm := lt_of_lt_of_le hd (le_trans (min_le_right _ _) (min_le_right _ _))
    dsimp only [z]
    exact ⟨by linarith [(abs_lt.mp hy).1], by linarith⟩


private def strip {k : ℕ} (g : ℝ) (i : Fin k) : ℝ :=
  (i.val : ℝ) + if i.val = 0 then 0 else g

private theorem strip_separated {k : ℕ} {g : ℝ} (hg : 0 ≤ g) {i j : Fin k}
    (h : i.val < j.val) : strip g i + 1 ≤ strip g j := by
  have hj : j.val ≠ 0 := by omega
  have hij : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast h
  unfold strip
  rw [ite_eq_right hj]
  split <;> linarith

private theorem strip_corner {k : ℕ} {g x : ℝ} {i : Fin k}
    (h₁ : strip g i < x) (h₂ : x < strip g i+1) :
    x-(1+g/2) ≤ -g/2 ∨ g/2 ≤ x-(1+g/2) := by
  by_cases hi : i.val = 0
  · left
    simp [strip,hi] at h₂
    linarith
  · right
    have hi' : (1 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast (show 1 ≤ i.val by omega)
    simp only [strip,ite_eq_right hi] at h₁
    linarith

private theorem no_corner {b c s g x y : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hg : (c+s)*g=b)
    (hx : x ≤ -g/2 ∨ g/2 ≤ x) (hy : y ≤ -g/2 ∨ g/2 ≤ y) :
    ¬ (|c*x+s*y| < b/2 ∧ |-s*x+c*y| < b/2) := by
  rintro ⟨ha,hb⟩
  rw [abs_lt] at ha hb
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · nlinarith [mul_le_mul_of_nonneg_left hx hc, mul_le_mul_of_nonneg_left hy hs, ha.1]
  · nlinarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy hc, hb.2]
  · nlinarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy hc, hb.1]
  · nlinarith [mul_le_mul_of_nonneg_left hx hc, mul_le_mul_of_nonneg_left hy hs, ha.2]

/-- A single central crossing in the aligned grid attains the lower bound. -/
theorem attainment {k : ℕ} {b c s : ℝ} (hk : 2 ≤ k) (hb : 0 < b) (hbcs : b ≤ c+s) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hu : c^2+s^2=1) : Nonempty (Packing k b c s ((k : ℝ)+b/(c+s))) := by
  refine ⟨?_⟩
  obtain ⟨hc',hs',hcs⟩ := angle_bounds hc hs hu
  let g := b/(c+s)
  have hsum : 0 < c+s := by linarith
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hprod : (c+s)*g = b := by
    dsimp [g]
    rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hsum)]
  have hextent : (c+s)*(b/2) ≤ 1 := by
    have hsq : (c+s)^2 ≤ 2 := by nlinarith [sq_nonneg (c-s)]
    nlinarith [mul_le_mul_of_nonneg_left hbcs (le_of_lt hsum)]
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine ⟨fun i => (strip g i.1,strip g i.2), (1+g/2,1+g/2), ?_, ?_, ?_, ?_⟩
  · have strip_box (i : Fin k) : 0 ≤ strip g i ∧ strip g i+1 ≤ (k : ℝ)+g := by
      have hi : (i.val : ℝ)+1 ≤ (k : ℝ) := by exact_mod_cast i.isLt
      have hi₀ : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
      unfold strip
      split <;> constructor <;> linarith
    intro i
    exact ⟨(strip_box i.1).1,(strip_box i.1).2,(strip_box i.2).1,(strip_box i.2).2⟩
  · intro i j hij p hi hj
    change _ < p.1 ∧ p.1 < _ ∧ _ < p.2 ∧ p.2 < _ at hi hj
    have same (a b : Fin k) (t : ℝ) (ha : strip g a < t) (ha' : t < strip g a+1)
         (hb : strip g b < t) (hb' : t < strip g b+1) : a = b := by
      apply Fin.ext
      rcases lt_trichotomy a.val b.val with h|h|h
      · linarith [strip_separated hg h]
      · exact h
      · linarith [strip_separated hg h]
    exact hij (Prod.ext (same _ _ _ hi.1 hi.2.1 hj.1 hj.2.1)
      (same _ _ _ hi.2.2.1 hi.2.2.2 hj.2.2.1 hj.2.2.2))
  · intro p hp
    let x := p.1-(1+g/2)
    let y := p.2-(1+g/2)
    let U := c*x+s*y
    let V := -s*x+c*y
    change |U| ≤ b/2 ∧ |V| ≤ b/2 at hp
    have hx : x = c*U-s*V := by dsimp [U,V]; linear_combination -x*hu
    have hy : y = s*U+c*V := by dsimp [U,V]; linear_combination -y*hu
    have hx' : |x| ≤ 1 := by
      rw [hx, sub_eq_add_neg, ← mul_neg]
      have ht := abs_two hc hs (x := U) (y := -V)
      rw [abs_neg] at ht
      nlinarith [mul_le_mul_of_nonneg_left hp.1 hc, mul_le_mul_of_nonneg_left hp.2 hs]
    have hy' : |y| ≤ 1 := by
      rw [hy]
      have ht := abs_two hs hc (x := U) (y := V)
      nlinarith [mul_le_mul_of_nonneg_left hp.1 hs, mul_le_mul_of_nonneg_left hp.2 hc]
    have hhx := abs_le.mp hx'
    have hhy := abs_le.mp hy'
    dsimp [x] at hhx
    dsimp [y] at hhy
    exact ⟨by linarith [hhx.1], by linarith [hhx.2],
      by linarith [hhy.1], by linarith [hhy.2]⟩
  · intro i p hp
    rcases hp with ⟨h₁,h₂,h₃,h₄⟩
    exact no_corner hc hs hprod (strip_corner h₁ h₂) (strip_corner h₃ h₄)

theorem lower {k : ℕ} {b c s L : ℝ} (hk : 0 < k) (hb : 0 < b) (hbcs : b ≤ c+s)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hu : c^2+s^2=1) (P : Packing k b c s L) :
    (k : ℝ) + b/(c+s) ≤ L := by
  obtain ⟨_,_,hcs⟩ := angle_bounds hc hs hu
  have h := lower_truncated hk hb hc hs hu P
  rwa [min_eq_right ((div_le_iff₀ (by linarith : 0 < c+s)).2 (by linarith))] at h

/-- Exact optimum at every prescribed angle and every grid size k ≥ 2. -/
theorem optimum {k : ℕ} {b c s : ℝ} (hk : 2 ≤ k) (hb : 0 < b) (hbcs : b ≤ c+s) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hu : c^2+s^2=1) :
    IsLeast {L : ℝ | Nonempty (Packing k b c s L)} ((k : ℝ)+b/(c+s)) :=
  ⟨attainment hk hb hbcs hc hs hu, fun _ ⟨P⟩ => lower (by omega) hb hbcs hc hs hu P⟩


/-- Free angle: a 45° placement attains the minimum whenever 0 < b ≤ √2.
The positive parameter r satisfies r=1/√2. -/
theorem optimum_free {k : ℕ} {r b : ℝ} (hk : 2 ≤ k)
    (hr : 0 < r) (hr₂ : 2*r^2=1) (hb : 0 < b) (hbr : b ≤ r+r) :
    IsLeast {L : ℝ | ∃ c s : ℝ, 0 ≤ c ∧ 0 ≤ s ∧ c^2+s^2=1 ∧
      Nonempty (Packing k b c s L)} ((k : ℝ)+b*r) := by
  have hrr : r^2+r^2=1 := by linarith
  have hInv : b/(r+r)=b*r := (div_eq_iff (by positivity)).2 (by
    calc
      b = b*(2*r^2) := by rw [hr₂,mul_one]
      _ = b*r*(r+r) := by ring)
  refine ⟨⟨r,r,hr.le,hr.le,hrr,?_⟩,?_⟩
  · have P := attainment hk hb hbr hr.le hr.le hrr
    rw [hInv] at P
    exact P
  · rintro L ⟨c,s,hc,hs,hunit,⟨P⟩⟩
    have hcs : 0 < c+s := by obtain ⟨_,_,h⟩ := angle_bounds hc hs hunit; linarith
    have hsq : (c+s)^2 ≤ 2 := by nlinarith [sq_nonneg (c-s)]
    have hprod : r*(c+s) ≤ 1 := by
      have hq : (r*(c+s))^2 ≤ 1 := by
        calc
          _ = r^2*(c+s)^2 := by ring
          _ ≤ r^2*2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg r)
          _ = _ := by linarith
      by_contra! ht
      nlinarith [mul_pos (show 0 < r*(c+s)-1 by linarith)
        (show 0 < r*(c+s)+1 by linarith)]
    have hle : b*r ≤ b/(c+s) := (le_div_iff₀ hcs).2 (by
      calc
        b*r*(c+s) = b*(r*(c+s)) := by ring
        _ ≤ b*1 := mul_le_mul_of_nonneg_left hprod hb.le
        _ = b := mul_one b)
    have hle' : b*r ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hbr hr.le]
    have h := lower_truncated (by omega) hb hc hs hunit P
    have hmin := le_min hle' hle
    linarith

#print axioms ScaledTilt.lower_truncated
#print axioms ScaledTilt.optimum_free
#print axioms ScaledTilt.lower
#print axioms ScaledTilt.attainment
#print axioms ScaledTilt.optimum
end
end ScaledTilt
