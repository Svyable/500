import RandomCellComponents

/-!
Audit: the headline statements restated with Mathlib's own `ConnectedComponent`, so a reader does
not have to trust the `IsCluster` encoding.  Each `example` is proved from the library, and
every library theorem used is listed in the axiom audit below.
-/

open Finset RandomCellComponents
open scoped Classical

variable {V : Type*} [Fintype V]

/-- `S` is the vertex set of a connected component of `G[O]` iff `IsCluster G O S`. -/
private theorem isComponentSet_iff (G : SimpleGraph V) (O S : Finset V) :
    (∃ c : (occGraph G O).ConnectedComponent, compSupp G O c = S) ↔ IsCluster G O S :=
  ⟨fun ⟨c, hc⟩ => hc ▸ isCluster_compSupp c, exists_compSupp_eq⟩

/-- Exact count, phrased with Mathlib components: the number of `n`-point configurations for
which the connected cell set `S` is the vertex set of a connected component of `G[range ω]`. -/
example (n : ℕ) (G : SimpleGraph V) (S : Finset V) (hS : (G.induce (S : Set V)).Connected) :
    ((univ.filter fun ω : Fin n → V =>
        ∃ c : (G.induce (univ.image ω : Set V)).ConnectedComponent,
          compSupp G (univ.image ω) c = S).card : ℤ)
      = ∑ j ∈ range (S.card + 1), (-1) ^ j * (S.card.choose j : ℤ)
          * ((Fintype.card V : ℤ) - (boundary G S).card - j) ^ n := by
  rw [← card_isCluster_points n G S hS]
  have e : ∀ ω : Fin n → V, (∃ c : (G.induce (univ.image ω : Set V)).ConnectedComponent,
      compSupp G (univ.image ω) c = S) ↔ IsCluster G (occ n ω) S := fun ω =>
    isComponentSet_iff G (occ n ω) S
  simp only [e]

/-- Expected number of Mathlib connected components of `G[range ω]`, summed over all `M^n`
configurations. -/
example (n : ℕ) (G : SimpleGraph V) :
    ((∑ ω : Fin n → V,
        Fintype.card (G.induce (univ.image ω : Set V)).ConnectedComponent : ℕ) : ℤ)
      = ∑ S ∈ univ.filter (fun S : Finset V => (G.induce (S : Set V)).Connected),
          ∑ j ∈ range (S.card + 1), (-1) ^ j * (S.card.choose j : ℤ)
            * ((Fintype.card V : ℤ) - (boundary G S).card - j) ^ n := by
  have e : ∀ ω : Fin n → V, numClusters G (occ n ω)
      = Fintype.card (G.induce (univ.image ω : Set V)).ConnectedComponent := fun ω => by
    rw [numClusters_eq_card_connectedComponent]; rfl
  simp only [← e]
  convert sum_numClusters_points n G using 8

/-- Bernoulli truncation over `ℝ`, phrased with Mathlib components. -/
example (G : SimpleGraph V) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ (∑ O : Finset V,
          (Fintype.card (G.induce (O : Set V)).ConnectedComponent : ℝ) * weight p O)
        - ∑ S ∈ univ.filter (fun S : Finset V =>
            (G.induce (S : Set V)).Connected ∧ S.card ≤ k),
            p ^ S.card * (1 - p) ^ (boundary G S).card
    ∧ (∑ O : Finset V,
          (Fintype.card (G.induce (O : Set V)).ConnectedComponent : ℝ) * weight p O)
        - ∑ S ∈ univ.filter (fun S : Finset V =>
            (G.induce (S : Set V)).Connected ∧ S.card ≤ k),
            p ^ S.card * (1 - p) ^ (boundary G S).card
      ≤ Fintype.card V * p / (k + 1) := by
  have h := truncation_bernoulli (𝕜 := ℝ) G hp0 hp1 k
  have e : ∀ O : Finset V, (numClusters G O : ℝ)
      = (Fintype.card (G.induce (O : Set V)).ConnectedComponent : ℝ) := fun O => by
    rw [numClusters_eq_card_connectedComponent]
  rw [Finset.sum_congr rfl (fun O _ => by rw [e O])] at h
  convert h using 8

#print axioms card_cover_avoid
#print axioms card_isCluster_points
#print axioms prob_isCluster_points
#print axioms sum_numClusters_points
#print axioms truncation_points
#print axioms prob_cylinder
#print axioms prob_isCluster_bernoulli
#print axioms expect_card
#print axioms expect_numClusters
#print axioms expect_numBigClusters_le
#print axioms truncation_bernoulli
#print axioms numClusters_eq_card_connectedComponent
#print axioms cell_sandwich
#print axioms cell_sandwich_points
#print axioms hasSum_poisson_prob_isCluster
#print axioms hasSum_poisson_expect_numClusters
#print axioms hasSum_poisson_eq_bernoulli
