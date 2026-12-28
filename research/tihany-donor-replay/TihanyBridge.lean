import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic

/-!
# Edge-deletion obstruction to the (2,k−1) Tihany split
The reduction is independent of the existence of a double-critical counterexample.
The exact FC #628 signature at universe zero is retained in `FC628Statement`.
-/

namespace TihanyBridge
open SimpleGraph
variable {V : Type*} [Fintype V]

/-- A noncomplete graph whose every vertex deletion saves colors has no clique
as large as its chromatic number. -/
theorem cliqueFree_of_vertex_delete (G : SimpleGraph V) (k : ℕ)
    (hnc : G ≠ ⊤)
    (hdel : ∀ x : V, (G.induce ({x}ᶜ : Set V)).chromaticNumber < (k : ℕ∞)) :
    G.CliqueFree k := by
  classical
  intro s hs
  have hout : ∃ x : V, x ∉ s := by
    by_contra! hall
    have hset : (↑s : Set V) = Set.univ := by
      ext x
      simp [hall x]
    have hc := hs.isClique
    rw [hset] at hc
    exact hnc (SimpleGraph.isClique_univ.mp hc)
  obtain ⟨x, hx⟩ := hout
  let f : ↥s → ({x}ᶜ : Set V) := fun v =>
    ⟨v.val, by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      exact hx (h ▸ v.property)⟩
  have hn : k ≤ Nat.card ↥s := by
    simp [Nat.card_eq_fintype_card, hs.card_eq]
  have hf : Pairwise fun i j : ↥s => (G.induce ({x}ᶜ : Set V)).Adj (f i) (f j) := by
    intro i j hij
    change G.Adj i.val j.val
    exact hs.isClique i.property j.property (fun h => hij (Subtype.ext h))
  exact (not_lt_of_ge (SimpleGraph.le_chromaticNumber_of_pairwise_adj hn f hf)) (hdel x)

/-- If deleting any edge's endpoints leaves fewer than b colors, no partition
can have at least two colors on one side and b colors on the other. -/
theorem no_split_of_edge_delete (G : SimpleGraph V) (b : ℕ)
    (hdel : ∀ x y : V, G.Adj x y →
      (G.induce ({x, y}ᶜ : Set V)).chromaticNumber < (b : ℕ∞)) :
    ¬ ∃ s : Set V, (G.induce s).chromaticNumber ≥ (2 : ℕ∞) ∧
      (G.induce sᶜ).chromaticNumber ≥ (b : ℕ∞) := by
  rintro ⟨s, hs, ht⟩
  obtain ⟨x, y, hxy⟩ :=
    SimpleGraph.ne_bot_iff_exists_adj.mp
      (SimpleGraph.two_le_chromaticNumber_iff_ne_bot.mp hs)
  have hsub : sᶜ ⊆ ({x.val, y.val}ᶜ : Set V) := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, ?_⟩
    · intro he
      apply hz
      rw [he]
      exact x.property
    · intro he
      apply hz
      rw [he]
      exact y.property
  have hm := (G.induce sᶜ).chromaticNumber_mono_of_hom (G.induceHomOfLE hsub).toHom
  exact (not_lt_of_ge (ht.trans hm)) (hdel x.val y.val hxy)

/-- The exact positive conjecture signature from FormalConjectures/ErdosProblems/628.lean,
specialized to universe zero, without its unproved declaration. -/
def FC628Statement : Prop :=
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W) (k : ℕ),
    G.chromaticNumber = (k : ℕ∞) → G.CliqueFree k →
    ∀ (a b : ℕ), a ≥ 2 → b ≥ 2 → a + b = k + 1 →
      ∃ s : Set W, (G.induce s).chromaticNumber ≥ (a : ℕ∞) ∧
        (G.induce sᶜ).chromaticNumber ≥ (b : ℕ∞)

/-- Any one finite noncomplete vertex- and edge-deletion critical witness at
k≥3 refutes the exact conjecture. This theorem does not assert such a witness. -/
theorem fc628_neg_of_witness {W : Type} [Fintype W] (G : SimpleGraph W) (k : ℕ)
    (hk : 3 ≤ k) (hchrom : G.chromaticNumber = (k : ℕ∞)) (hnc : G ≠ ⊤)
    (hv : ∀ x : W, (G.induce ({x}ᶜ : Set W)).chromaticNumber < (k : ℕ∞))
    (he : ∀ x y : W, G.Adj x y →
      (G.induce ({x, y}ᶜ : Set W)).chromaticNumber < ((k-1 : ℕ) : ℕ∞)) :
    ¬ FC628Statement := by
  intro h
  have hsplit := h W G k hchrom (cliqueFree_of_vertex_delete G k hnc hv)
    2 (k - 1) (by omega) (by omega) (by omega)
  exact no_split_of_edge_delete G (k - 1) he (by simpa using hsplit)

#print axioms cliqueFree_of_vertex_delete
#print axioms no_split_of_edge_delete
#print axioms fc628_neg_of_witness
end TihanyBridge
