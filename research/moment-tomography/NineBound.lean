import NineProbes
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-!
# At most six binary grids per report

The four fixed readings on rows and columns 0, 2 determine the grid once
its moments are known. The two row sums and two column sums of this small
panel each vary by at most one. The same holds for the grand total, because
adding the two signed columns produces another ternary moment switch.
These five restrictions leave at most six of the sixteen binary panels.
-/

namespace MomentTomography

open Finset

private abbrev Panel := Bool × Bool × Bool × Bool

private def panel (P : Grid 9 9) : Panel :=
  (P 0 0, P 0 2, P 2 0, P 2 2)

private def r0 (p : Panel) : ℤ := bit p.1 + bit p.2.1
private def r2 (p : Panel) : ℤ := bit p.2.2.1 + bit p.2.2.2
private def c0 (p : Panel) : ℤ := bit p.1 + bit p.2.2.1
private def c2 (p : Panel) : ℤ := bit p.2.1 + bit p.2.2.2
private def total (p : Panel) : ℤ := r0 p + r2 p

private abbrev band {n : ℕ} (a : Fin n) (x : ℤ) : Prop :=
  (a.val : ℤ) ≤ x ∧ x ≤ a.val + 1

private def candidates (a b c d : Fin 2) (e : Fin 4) : Finset Panel :=
  univ.filter fun p => band a (r0 p) ∧ band b (r2 p) ∧
    band c (c0 p) ∧ band d (c2 p) ∧ band e (total p)

/-- Four binary lower endpoints and one four-way endpoint give 64 cases. -/
private theorem candidates_bound :
    ∀ (a b c d : Fin 2) (e : Fin 4), (candidates a b c d e).card ≤ 6 := by
  decide +kernel

/-- Lower the minimum by one only when all observations hit the top endpoint. -/
private theorem common_band {α : Type} [Fintype α] {n : ℕ}
    (hn : 0 < n) (g : α → ℤ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ n)
    (hw : ∀ x y, g x - g y ≤ 1) : ∃ a : Fin n, ∀ x, band a (g x) := by
  by_cases h : (univ : Finset α).Nonempty
  · obtain ⟨x, _, hx⟩ := exists_min_image univ g h
    refine ⟨⟨min (g x).toNat (n - 1), by omega⟩, fun y => ?_⟩
    have hmin := hx y (mem_univ y)
    have hdist := hw y x
    have hy := hg y
    have hbase := hg x
    unfold band
    dsimp
    omega
  · exact ⟨⟨0, hn⟩, fun x => False.elim (h ⟨x, mem_univ x⟩)⟩

private theorem panel_bounds (p : Panel) :
    (0 ≤ r0 p ∧ r0 p ≤ 2) ∧ (0 ≤ r2 p ∧ r2 p ≤ 2) ∧
    (0 ≤ c0 p ∧ c0 p ≤ 2) ∧ (0 ≤ c2 p ∧ c2 p ≤ 2) ∧ (0 ≤ total p ∧ total p ≤ 4) := by
  revert p
  decide +kernel

private theorem zero_moments_add {n : ℕ} {u v : Fin n → ℤ}
    (hu : ZeroMoments u) (hv : ZeroMoments v) :
    ZeroMoments (fun i => u i + v i) := by
  have add (d : ℕ) : moment (fun i => u i + v i) d = moment u d + moment v d := by
    simp [moment, add_mul, sum_add_distrib]
  simp [ZeroMoments, add, hu.1, hv.1, hu.2.1, hv.2.1, hu.2.2, hv.2.2]

private theorem panel_width {P Q : Grid 9 9} (h : SameReports P Q) :
    r0 (panel P) - r0 (panel Q) ≤ 1 ∧ r2 (panel P) - r2 (panel Q) ≤ 1 ∧
    c0 (panel P) - c0 (panel Q) ≤ 1 ∧ c2 (panel P) - c2 (panel Q) ≤ 1 ∧
    total (panel P) - total (panel Q) ≤ 1 := by
  have row (i : Fin 9) := axis_width9 (diff P Q i) (diff_ternary P Q i) (h.1 i)
  have col (j : Fin 9) := axis_width9 (fun i => diff P Q i j)
    (fun i => diff_ternary P Q i j) (h.2 j)
  -- The row bound makes the sum of the two signed columns ternary.
  have ht := axis_width9 (fun i => diff P Q i 0 + diff P Q i 2) row
    (zero_moments_add (h.2 0) (h.2 2))
  have hr0 := row 0
  have hr2 := row 2
  have hc0 := col 0
  have hc2 := col 2
  simp only [diff, total, r0, r2, c0, c2, panel] at ht hr0 hr2 hc0 hc2 ⊢
  omega

/-- Any finite family of distinct 9×9 binary grids with common moments of
orders zero through two on every row and column has at most six members. -/
theorem fibre_bound9 {α : Type} [Fintype α] (f : α → Grid 9 9)
    (hf : Function.Injective f) (hr : ∀ x y, SameReports (f x) (f y)) :
    Fintype.card α ≤ 6 := by
  let g := fun x => panel (f x)
  have hginj : Function.Injective g := by
    intro x y hxy
    simp only [g, panel, Prod.mk.injEq] at hxy
    exact hf (four_fixed (hr x y) hxy.1 hxy.2.1 hxy.2.2.1 hxy.2.2.2)
  have bound (x : α) := panel_bounds (g x)
  have width (x y : α) := panel_width (hr x y)
  obtain ⟨a, ha⟩ := common_band (n := 2) (by decide) (r0 ∘ g)
    (fun x => (bound x).1) (fun x y => (width x y).1)
  obtain ⟨b, hb⟩ := common_band (n := 2) (by decide) (r2 ∘ g)
    (fun x => (bound x).2.1) (fun x y => (width x y).2.1)
  obtain ⟨c, hc⟩ := common_band (n := 2) (by decide) (c0 ∘ g)
    (fun x => (bound x).2.2.1) (fun x y => (width x y).2.2.1)
  obtain ⟨d, hd⟩ := common_band (n := 2) (by decide) (c2 ∘ g)
    (fun x => (bound x).2.2.2.1) (fun x y => (width x y).2.2.2.1)
  obtain ⟨e, he⟩ := common_band (n := 4) (by decide) (total ∘ g)
    (fun x => (bound x).2.2.2.2) (fun x y => (width x y).2.2.2.2)
  calc
    Fintype.card α = (univ.image g).card := by rw [card_image_of_injective _ hginj, card_univ]
    _ ≤ (candidates a b c d e).card := by
      apply card_le_card
      intro p hp
      obtain ⟨x, _, rfl⟩ := mem_image.mp hp
      exact mem_filter.mpr ⟨mem_univ _, ha x, hb x, hc x, hd x, he x⟩
    _ ≤ 6 := candidates_bound a b c d e

#print axioms fibre_bound9

end MomentTomography
