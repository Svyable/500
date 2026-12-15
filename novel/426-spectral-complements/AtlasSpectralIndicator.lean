import AtlasUniqueCover

open scoped BigOperators
namespace Atlas426.Spectral

noncomputable def indicator (C : Set ℤ) (t : ℤ) : ℕ := by
  classical
  exact if t∈C then 1 else 0

/-- A fixed set has one fixed indicator across the entire family. -/
theorem indicator_cover (A : Finset ℤ) (C : Set ℤ)
    (h : Atlas426.UniqueCover A C) :
    ∀ t : ℤ, (∑ a ∈ A, indicator C (t-a))=1 := by
  classical
  intro t
  obtain ⟨u,hu,huq⟩ := h t
  rcases hu with ⟨huA,huC,hs⟩
  have he : t-u.1=u.2 := by omega
  rw [Finset.sum_eq_single u.1]
  · simp [indicator,he,huC]
  · intro b hb hne
    have hn : t-b∉C := by
      intro hc
      have heq : (b,t-b)=u := huq _ ⟨hb,hc,by omega⟩
      exact hne (congrArg Prod.fst heq)
    simp [indicator,hn]
  · intro hn
    exact (hn huA).elim

end Atlas426.Spectral
#print axioms Atlas426.Spectral.indicator_cover
