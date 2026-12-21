import Mathlib
import Edge

open Filter Finset
open scoped Topology
namespace Height327
open scoped Classical

noncomputable def best (N : ℕ) (valid : Finset ℕ → Prop) :=
  ((Icc 1 N).powerset.filter valid).sup Finset.card

def free (k : ℕ) (A : Finset ℕ) :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ x+y ∣ k*x*y

def short (k B : ℕ) (A : Finset ℕ) :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → height x y ≤ B → ¬ x+y ∣ k*x*y

def covers (k B N : ℕ) (C : Finset ℕ) :=
  ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, x ≠ y → x+y ∣ k*x*y →
    B < height x y → x ∈ C ∨ y ∈ C

theorem compare {k B L N : ℕ} {C : Finset ℕ} (h : covers k B N C) (hb : B ≤ L) :
    best N (free k) ≤ best N (short k L) ∧ best N (short k L) ≤ best N (free k) + C.card := by
  unfold best
  constructor
  · apply Finset.sup_le_iff.mpr
    intro A ha
    obtain ⟨hs,hf⟩ := mem_filter.mp ha
    exact Finset.le_sup (b := A) (mem_filter.mpr ⟨hs,fun x hx y hy ne _ => hf x hx y hy ne⟩)
  · apply Finset.sup_le_iff.mpr
    intro A ha
    obtain ⟨hs,hf⟩ := mem_filter.mp ha
    have sub := mem_powerset.mp hs
    have ok : free k (A \ C) := by
      intro x hx y hy ne hd
      obtain ⟨ax,cx⟩ := mem_sdiff.mp hx
      obtain ⟨ay,cy⟩ := mem_sdiff.mp hy
      have lt := lt_of_not_ge (fun le => hf x ax y ay ne le hd)
      exact (h x (sub ax) y (sub ay) ne hd (hb.trans_lt lt)).elim cx cy
    refine card_le_card_sdiff_add_card.trans (Nat.add_le_add_right ?_ C.card)
    exact Finset.le_sup (b := A \ C) (mem_filter.mpr
      ⟨mem_powerset.mpr ((sdiff_subset _ _).trans sub),ok⟩)

noncomputable def ratio (p : Finset ℕ → Prop) (N : ℕ) : ℝ := (best N p : ℝ) / N

def sparse (k : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ᶠ N in atTop,
    ∃ C : Finset ℕ, covers k B N C ∧ (C.card : ℝ) / N < ε

/-- The two inputs are the fixed-height limit and a uniform long-edge cover. -/
theorem limit_of_covers {k : ℕ} {d : ℕ → ℝ} (tail : sparse k)
    (fixed : ∀ B, Tendsto (ratio (short k B)) atTop (𝓝 (d B))) :
    Tendsto (ratio (free k)) atTop (𝓝 (⨅ B, d B)) := by
  have nn (B) : 0 ≤ d B := by
    apply le_of_tendsto (fixed B)
    filter_upwards with N
    unfold ratio
    positivity
  have bdd : BddBelow (Set.range d) := ⟨0,by rintro _ ⟨i,rfl⟩; exact nn i⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε/3 := by positivity
  obtain ⟨B,hB⟩ := tail (ε/3) hp
  obtain ⟨J,hJ⟩ : ∃ J, d J < (⨅ i, d i) + ε/3 := by
    by_contra! h
    have := le_ciInf h
    linarith
  let L := max B J
  have mono : d L ≤ d J := by
    apply le_of_tendsto_of_tendsto (fixed L) (fixed J)
    filter_upwards with N
    unfold ratio
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
    unfold best
    apply Finset.sup_le_iff.mpr
    intro A ha
    obtain ⟨hs,hf⟩ := mem_filter.mp ha
    exact Finset.le_sup (b := A) (mem_filter.mpr ⟨hs,fun x hx y hy ne le =>
      hf x hx y hy ne (le.trans (le_max_right B J))⟩)
  filter_upwards [hB, Metric.tendsto_nhds.mp (fixed L) (ε/3) hp] with N hc hl
  obtain ⟨C,cover,small⟩ := hc
  obtain ⟨h₁,h₂⟩ := compare cover (le_max_left B J)
  have low : ratio (short k L) N ≤ ratio (free k) N + (C.card : ℝ) / N := by
    unfold ratio
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h₂) (by positivity)
  have high : ratio (free k) N ≤ ratio (short k L) N :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h₁) (by positivity)
  rw [Real.dist_eq,abs_lt] at hl ⊢
  have := ciInf_le bdd L
  constructor <;> linarith

#print axioms coordinates
#print axioms compare
#print axioms limit_of_covers
end Height327
