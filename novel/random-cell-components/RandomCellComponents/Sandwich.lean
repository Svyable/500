import RandomCellComponents.Components

/-!
# Cell sandwich for the number of components of a point graph

Points `P` carry a graph `H` (for example the Euclidean threshold graph at radius `r`), and a cell
map `f : P → V` puts each point in a cell.  Two cell graphs bracket `H`:

* `Glo` (inner graph): points sharing a cell are `H`-adjacent, and points in `Glo`-adjacent cells
  are `H`-adjacent.  (Euclidean case: cell diameter `≤ r`, and `Glo`-adjacent means the largest
  distance between the two cells is `≤ r`.)
* `Ghi` (outer graph): `H`-adjacent points lie in the same cell or in `Ghi`-adjacent cells.
  (Euclidean case: `Ghi`-adjacent means the smallest distance between the two cells is `≤ r`.)

Then, with `O = f(P)` the occupied cells,
`numClusters Ghi O ≤ #components(H) ≤ numClusters Glo O` (`cell_sandwich`).
Both outer quantities are the occupied-cluster counts whose exact expectations are computed in
`Basic.lean`.
-/

open Finset
open scoped Classical

namespace RandomCellComponents

noncomputable section

variable {P V : Type*} [Fintype P] [Fintype V]

/-- A function that agrees across every edge is constant along walks. -/
lemma walk_const {W β : Type*} {K : SimpleGraph W} (g : W → β)
    (hg : ∀ x y, K.Adj x y → g x = g y) : ∀ {x y : W}, K.Walk x y → g x = g y
  | _, _, .nil => rfl
  | _, _, .cons h p => (hg _ _ h).trans (walk_const g hg p)

/-- Outer bound: components of `H` cover the clusters of `Ghi`. -/
theorem card_cc_outer_le (H : SimpleGraph P) (Ghi : SimpleGraph V) (f : P → V)
    (hhi : ∀ x y, H.Adj x y → f x = f y ∨ Ghi.Adj (f x) (f y)) :
    numClusters Ghi (univ.image f) ≤ Fintype.card H.ConnectedComponent := by
  rw [numClusters_eq_card_connectedComponent]
  set O := univ.image f
  let toO : P → (O : Set V) := fun x => ⟨f x, by simp [O]⟩
  let g : P → (occGraph Ghi O).ConnectedComponent :=
    fun x => (occGraph Ghi O).connectedComponentMk (toO x)
  have hg : ∀ x y, H.Adj x y → g x = g y := by
    intro x y hxy
    rcases hhi x y hxy with h | h
    · simp only [g, toO, h]
    · apply SimpleGraph.ConnectedComponent.eq.mpr
      apply SimpleGraph.Adj.reachable
      simpa [toO] using h
  let Φ : H.ConnectedComponent → (occGraph Ghi O).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift g fun v w p _ => walk_const g hg p
  apply Fintype.card_le_of_surjective Φ
  intro c
  obtain ⟨⟨v, hv⟩, hvc⟩ := c.exists_rep
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
  exact ⟨H.connectedComponentMk x, hvc⟩

/-- Inner bound: every component of `H` contains a whole cluster of `Glo`. -/
theorem card_cc_le_inner (H : SimpleGraph P) (Glo : SimpleGraph V) (f : P → V)
    (hsame : ∀ x y, f x = f y → x ≠ y → H.Adj x y)
    (hlo : ∀ x y, Glo.Adj (f x) (f y) → H.Adj x y) :
    Fintype.card H.ConnectedComponent ≤ numClusters Glo (univ.image f) := by
  rw [numClusters_eq_card_connectedComponent]
  set O := univ.image f
  have hpt : ∀ c : (O : Set V), ∃ x : P, f x = c := by
    rintro ⟨c, hc⟩
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    exact ⟨x, hx⟩
  let pt : ↥(O : Set V) → P := fun c => (hpt c).choose
  have hpt' : ∀ c, f (pt c) = c := fun c => (hpt c).choose_spec
  let g : ↥(O : Set V) → H.ConnectedComponent := fun c => H.connectedComponentMk (pt c)
  have hg : ∀ c d, (occGraph Glo O).Adj c d → g c = g d := by
    intro c d hcd
    apply SimpleGraph.ConnectedComponent.eq.mpr
    apply SimpleGraph.Adj.reachable
    apply hlo
    rw [hpt', hpt']
    simpa using hcd
  let Ψ : (occGraph Glo O).ConnectedComponent → H.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift g fun v w p _ => walk_const g hg p
  apply Fintype.card_le_of_surjective Ψ
  intro C
  obtain ⟨x, hxC⟩ := C.exists_rep
  let c : (O : Set V) := ⟨f x, by simp [O]⟩
  refine ⟨(occGraph Glo O).connectedComponentMk c, ?_⟩
  show H.connectedComponentMk (pt c) = C
  rw [← hxC]
  apply SimpleGraph.ConnectedComponent.eq.mpr
  by_cases h : pt c = x
  · rw [h]
  · exact (hsame _ _ (by rw [hpt']) h).reachable

/-- **Cell sandwich.**  Under the inner/outer hypotheses, the number of components of the point
graph lies between the two occupied-cluster counts:
`numClusters Ghi O ≤ #components(H) ≤ numClusters Glo O`, `O = f(P)`. -/
theorem cell_sandwich (H : SimpleGraph P) (Glo Ghi : SimpleGraph V) (f : P → V)
    (hsame : ∀ x y, f x = f y → x ≠ y → H.Adj x y)
    (hlo : ∀ x y, Glo.Adj (f x) (f y) → H.Adj x y)
    (hhi : ∀ x y, H.Adj x y → f x = f y ∨ Ghi.Adj (f x) (f y)) :
    numClusters Ghi (univ.image f) ≤ Fintype.card H.ConnectedComponent ∧
      Fintype.card H.ConnectedComponent ≤ numClusters Glo (univ.image f) :=
  ⟨card_cc_outer_le H Ghi f hhi, card_cc_le_inner H Glo f hsame hlo⟩

/-- Pointwise sandwich for `n` points in cells, in the notation of the `n`-point model:
`numClusters Ghi (occ n ω) ≤ #components(H) ≤ numClusters Glo (occ n ω)`. -/
theorem cell_sandwich_points (n : ℕ) (H : SimpleGraph (Fin n)) (Glo Ghi : SimpleGraph V)
    (ω : Fin n → V)
    (hsame : ∀ x y, ω x = ω y → x ≠ y → H.Adj x y)
    (hlo : ∀ x y, Glo.Adj (ω x) (ω y) → H.Adj x y)
    (hhi : ∀ x y, H.Adj x y → ω x = ω y ∨ Ghi.Adj (ω x) (ω y)) :
    numClusters Ghi (occ n ω) ≤ Fintype.card H.ConnectedComponent ∧
      Fintype.card H.ConnectedComponent ≤ numClusters Glo (occ n ω) := by
  convert cell_sandwich H Glo Ghi ω hsame hlo hhi using 3 <;> ext <;> simp [occ]

end

end RandomCellComponents
