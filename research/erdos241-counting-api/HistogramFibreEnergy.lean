import HistogramGlobalEnergy

open Finset
open scoped BigOperators

namespace B3Histogram

/-- A fibre count of a map on an arbitrary finite type. -/
def fibreCount {ι : Type*} [Fintype ι] (f : ι → ℤ) (x : ℤ) : ℕ :=
  ((univ : Finset ι).filter (fun p => f p = x)).card

theorem knot_one_eq_fibreCount {ι : Type*} [Fintype ι] (f : ι → ℤ) (x : ℤ) :
    knot f (fun _ => 1) x = (fibreCount f x:ℝ) := by
  classical
  rw [knot, ← Finset.sum_filter, fibreCount]
  simp

/-- Finite fibre-square identity, with an arbitrary covering set of
locations. Unlike the earlier integer-pair version, allows repeated
grid locations via a finite index type. -/
theorem fibre_square_over_cover {ι : Type*} [Fintype ι] (f : ι → ℤ)
    (R : Finset ℤ) (hcover : ∀ i, f i ∈ R) :
    (∑ x ∈ R, (fibreCount f x)^2) =
      (((univ : Finset ι) ×ˢ univ).filter (fun pq => f pq.1 = f pq.2)).card := by
  classical
  unfold fibreCount
  have hmaps : Set.MapsTo (fun pq : ι×ι => f pq.1)
      ↑(((univ : Finset ι) ×ˢ univ).filter (fun pq => f pq.1 = f pq.2)) ↑R :=
    fun pq _ => hcover pq.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro x _
  have hs : (((univ : Finset ι) ×ˢ univ).filter
      (fun pq => f pq.1 = f pq.2)).filter (fun pq => f pq.1 = x) =
      ((univ : Finset ι).filter (fun i => f i = x)) ×ˢ
      ((univ : Finset ι).filter (fun i => f i = x)) := by
    ext pq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    omega
  rw [hs, Finset.card_product]
  ring

/-- Pair location for a finite smoothing index (original mark × interval
mark). The four-index regrouping below does not assume distinct summed
locations. -/
def smoothLoc {α β : Type*} (a : α → ℤ) (b : β → ℤ) (p : α×β) : ℤ :=
  a p.1 + b p.2

abbrev Quad (α : Type*) := α×α×α×α

def quadDifference {α : Type*} (a : α → ℤ) (p : Quad α) : ℤ :=
  a p.1+a p.2.1-a p.2.2.1-a p.2.2.2

def unswapQuad {α β : Type*} (p : ((α×β)×(α×β))×((α×β)×(α×β))) :
    Quad α × Quad β :=
  ((p.1.1.1,p.1.2.1,p.2.1.1,p.2.2.1),
   (p.1.1.2,p.1.2.2,p.2.1.2,p.2.2.2))

def swapQuad {α β : Type*} (p : Quad α × Quad β) :
    ((α×β)×(α×β))×((α×β)×(α×β)) :=
  (((p.1.1,p.2.1),(p.1.2.1,p.2.2.1)),
   ((p.1.2.2.1,p.2.2.2.1),(p.1.2.2.2,p.2.2.2.2)))

/-- Exact eight-index regrouping of smoothed histogram energy into
four-index differences on the original set and smoothing interval. -/
set_option maxHeartbeats 2000000 in
theorem smoothed_fibre_energy {α β : Type*} [Fintype α] [Fintype β]
    (a : α → ℤ) (b : β → ℤ) (R S : Finset ℤ)
    (hR : ∀ p, pairLoc (smoothLoc a b) p ∈ R)
    (hS : ∀ p, quadDifference a p ∈ S) :
    (∑ x ∈ R, (fibreCount (pairLoc (smoothLoc a b)) x)^2) =
      ∑ h ∈ S, fibreCount (quadDifference a) h * fibreCount (quadDifference b) (-h) := by
  classical
  rw [fibre_square_over_cover _ R hR]
  let Q : Finset (Quad α × Quad β) :=
    (univ : Finset (Quad α × Quad β)).filter
      (fun p => quadDifference a p.1 + quadDifference b p.2 = 0)
  have hregroup : (((univ : Finset ((α×β)×(α×β))) ×ˢ univ).filter
      (fun pq => pairLoc (smoothLoc a b) pq.1 = pairLoc (smoothLoc a b) pq.2)).card =
      Q.card := by
    refine Finset.card_nbij' unswapQuad swapQuad ?_ ?_ ?_ ?_
    · intro p hp
      have h := (Finset.mem_filter.mp (show p ∈
        (((univ : Finset ((α×β)×(α×β))) ×ˢ univ).filter
          (fun pq => pairLoc (smoothLoc a b) pq.1 = pairLoc (smoothLoc a b) pq.2)) from hp)).2
      change unswapQuad p ∈ Q
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      dsimp only [pairLoc, smoothLoc, unswapQuad, quadDifference] at h ⊢
      omega
    · intro p hp
      have h := (Finset.mem_filter.mp (show p ∈ Q from hp)).2
      change swapQuad p ∈ (((univ : Finset ((α×β)×(α×β))) ×ˢ univ).filter
        (fun pq => pairLoc (smoothLoc a b) pq.1 = pairLoc (smoothLoc a b) pq.2))
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,?_⟩
      dsimp only [pairLoc, smoothLoc, swapQuad, quadDifference] at h ⊢
      omega
    · intro p _
      obtain ⟨⟨⟨a₁,b₁⟩,⟨a₂,b₂⟩⟩,⟨⟨a₃,b₃⟩,⟨a₄,b₄⟩⟩⟩ := p
      rfl
    · intro p _
      obtain ⟨⟨a₁,a₂,a₃,a₄⟩,⟨b₁,b₂,b₃,b₄⟩⟩ := p
      rfl
  rw [hregroup]
  have hmaps : Set.MapsTo (fun p : Quad α × Quad β => quadDifference a p.1) ↑Q ↑S :=
    fun p _ => hS p.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro h _
  have he : Q.filter (fun p => quadDifference a p.1=h) =
      ((univ : Finset (Quad α)).filter (fun p => quadDifference a p=h)) ×ˢ
      ((univ : Finset (Quad β)).filter (fun p => quadDifference b p= -h)) := by
    ext p
    simp only [Q, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    omega
  simp only [he, Finset.card_product, fibreCount]

end B3Histogram

#print axioms B3Histogram.knot_one_eq_fibreCount
#print axioms B3Histogram.fibre_square_over_cover
#print axioms B3Histogram.smoothed_fibre_energy
