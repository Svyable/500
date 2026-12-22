module

public import Erdos589Adapter
public import LeanAportes.Furedi589.Solution
public import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Extremal

@[expose] public section

/-! Lower half of Phelps–Rödl. The geometric result and the linear-system
theorem are imported from Gonzalo Olivares Velázquez's lean-aportes.
The extremal parameter is imported directly from Formal Conjectures. -/

open Finset Filter Asymptotics LeanAportes.VerstraeteWilson
namespace Erdos589Adapter

/-- Fix the ambient type before choosing the constants. -/
theorem donorIndep : DonorIndep := by
  classical
  obtain ⟨c, hc, D, h⟩ := LeanAportes.Furedi589.linear_indep (V := ℕ)
  refine ⟨c, D, hc, ?_⟩
  intro n E hE d hd hdeg
  let f : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  let g : Finset (Fin n) ↪ Finset ℕ := ⟨Finset.map f, Finset.map_injective f⟩
  let H : USystem ℕ 3 := {
    verts := univ.map f
    edges := E.map g
    card_edge := by
      intro e he
      obtain ⟨a, ha, rfl⟩ := mem_map.mp he
      exact (card_map _).trans (hE.1 a ha)
    edge_sub := by
      intro e he
      obtain ⟨a, _, rfl⟩ := mem_map.mp he
      exact map_subset_map.mpr (subset_univ a) }
  have hl : H.IsLinear := by
    intro e he b hb hne
    obtain ⟨a, ha, rfl⟩ := mem_map.mp he
    obtain ⟨t, ht, rfl⟩ := mem_map.mp hb
    change (a.map f ∩ t.map f).card ≤ 1
    rw [← map_inter, card_map]
    exact hE.2 a ha t ht (fun heq => hne (congrArg g heq))
  have hb : ∀ v ∈ H.verts, (H.degree v : ℝ) ≤ d := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := mem_map.mp hv
    have heq : H.degree (f i) = degree E i := by
      change ((E.map g).filter (fun e => f i ∈ e)).card = _
      rw [filter_map, card_map]
      unfold degree
      congr 1
      apply filter_congr
      intro e _
      change f i ∈ e.map f ↔ i ∈ e
      simp
    rw [heq]
    exact hdeg i
  obtain ⟨I, hI, hsize⟩ := h H d hd hl hb
  obtain ⟨J, _, rfl⟩ := subset_map_iff.mp hI.1
  refine ⟨J, ?_, ?_⟩
  · intro e he hes
    exact hI.2 (g e) (mem_map.mpr ⟨e, he, rfl⟩) (map_subset_map.mpr hes)
  · simpa only [H, card_map, card_univ, Fintype.card_fin] using hsize

/-- FC maximizes the deficit. Even at zero vertices the empty family
is admissible, so the extremal value is attained by a linear system. -/
theorem worst_case (n : ℕ) :
    ∃ E : Finset (Finset (Fin n)), IsLinear E ∧
      Hypergraph.linearIndependenceNumber n = E.hypergraphIndependenceNumber := by
  classical
  let F := (((univ : Finset (Fin n)).powersetCard 3).powerset.filter
    Finset.IsLinearHypergraph)
  have hF : F.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    intro e he
    simp at he
  obtain ⟨E, he, heq⟩ := exists_mem_eq_sup F hF
    (fun E => n - E.hypergraphIndependenceNumber)
  obtain ⟨hsub, hlin⟩ := mem_filter.mp he
  refine ⟨E, ⟨fun e h => (mem_powersetCard.mp (mem_powerset.mp hsub h)).2,
    fun _ ha _ hb hne => hlin ha hb hne⟩, ?_⟩
  have hb : E.hypergraphIndependenceNumber ≤ n := by
    apply Finset.sup_le
    intro I _
    simpa using card_le_card (subset_univ I)
  unfold Hypergraph.linearIndependenceNumber
  rw [heq]
  omega

theorem erdos_1024_lower :
    (fun n : ℕ => Real.sqrt ((n : ℝ) * Real.log n)) =O[atTop]
      (fun n => (Hypergraph.linearIndependenceNumber n : ℝ)) := by
  classical
  obtain ⟨c, D, hc, h⟩ := donorIndep
  refine Asymptotics.IsBigO.of_bound (1 / c) ?_
  rw [Filter.eventually_atTop]
  refine ⟨⌈max D 1⌉₊, fun n hn => ?_⟩
  have ht : max D 1 ≤ (n : ℝ) := Nat.ceil_le.mp hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ht)
  obtain ⟨E, hE, hmin⟩ := worst_case n
  have hd : ∀ v, (degree E v : ℝ) ≤ n := by
    intro v
    have := two_mul_degree_le hE v
    exact_mod_cast (by omega : degree E v ≤ n)
  obtain ⟨I, hI, hcard⟩ := h E hE n ((le_max_left _ _).trans ht) hd
  have hi : I.card ≤ E.hypergraphIndependenceNumber :=
    Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ I), hI⟩)
  have hs : Real.sqrt (Real.log n / n) * n = Real.sqrt (n * Real.log n) := by
    rw [show (n : ℝ) * Real.log n = Real.log n / n * n ^ 2 by field_simp]
    rw [Real.sqrt_mul' _ (by positivity), Real.sqrt_sq hn0.le]
  rw [mul_assoc, hs] at hcard
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _),
    hmin, div_mul_eq_mul_div, one_mul, le_div_iff₀ hc, mul_comm]
  exact hcard.trans (by exact_mod_cast hi)

#print axioms Erdos589.erdos_589.variants.furedi_lower_bound
#print axioms donorIndep
#print axioms worst_case
#print axioms erdos_1024_lower

/-- Every admissible family has an independent set attaining the guarantee. -/
theorem guaranteed {n : ℕ} {E : Finset (Finset (Fin n))} (hE : IsLinear E) :
    ∃ I, IsIndep E I ∧ I.card = Hypergraph.linearIndependenceNumber n := by
  classical
  have he : E ∈ (((univ : Finset (Fin n)).powersetCard 3).powerset.filter
      Finset.IsLinearHypergraph) := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
    · exact fun e h => mem_powersetCard.mpr ⟨subset_univ _, hE.1 e h⟩
    · exact fun _ ha _ hb hne => hE.2 _ ha _ hb hne
  have hl : Hypergraph.linearIndependenceNumber n ≤ E.hypergraphIndependenceNumber := by
    unfold Hypergraph.linearIndependenceNumber
    have := Finset.le_sup (f := fun H => n - H.hypergraphIndependenceNumber) he
    omega
  let A := (univ : Finset (Fin n)).powerset.filter E.IsHypergraphIndependent
  have ha : A.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    intro e h hsub
    have := card_le_card hsub
    rw [hE.1 e h, card_empty] at this
    omega
  obtain ⟨I, hi, hm⟩ := exists_mem_eq_sup A ha Finset.card
  obtain ⟨J, hj, hjc⟩ := exists_subset_card_eq (hl.trans_eq hm)
  exact ⟨J, fun e h hes => (mem_filter.mp hi).2 e h (hes.trans hj), hjc⟩

open LeanAportes.Furedi589 in
/-- Exact comparison, including zero and all small orders. -/
theorem linear_le_planar (n : ℕ) :
    Hypergraph.linearIndependenceNumber n ≤ Erdos589.g n := by
  classical
  apply le_csSup (s := {m | m ≤ n ∧ ∀ S : Finset Pt, S.card = n →
    EuclideanGeometry.NonCollinearFor 4 (S : Set Pt) →
    ∃ T ⊆ S, T.card = m ∧ EuclideanGeometry.NonCollinearFor 3 (T : Set Pt)})
    ⟨n, fun _ h => h.1⟩
  refine ⟨Nat.sub_le _ _, ?_⟩
  intro S hS h4
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_eq_finset
    ((Fintype.card_fin n).trans hS.symm)
  let E := (univ : Finset (Finset (Fin n))).filter (fun e => e.map f ∈ (colSys S).edges)
  have hl : IsLinear E := by
    constructor
    · intro e he
      simpa using (colSys S).card_edge _ (mem_filter.mp he).2
    · intro e he t ht hne
      have h := colSys_linear (S := S) h4 _ (mem_filter.mp he).2 _ (mem_filter.mp ht).2
        (fun heq => hne (map_injective f heq))
      rwa [← map_inter, card_map] at h
  obtain ⟨I, hi, hc⟩ := guaranteed hl
  have hs : I.map f ⊆ S := hf ▸ map_subset_map.mpr (subset_univ I)
  refine ⟨I.map f, hs, (card_map _).trans hc, ?_⟩
  intro A ha hfin h3 hcol
  have hsub : hfin.toFinset ⊆ I.map f :=
    fun x hx => mem_coe.mp (ha ((Set.Finite.mem_toFinset hfin).mp hx))
  obtain ⟨J, hj, heq⟩ := subset_map_iff.mp hsub
  apply hi J (mem_filter.mpr ⟨mem_univ _, ?_⟩) hj
  rw [← heq, mem_colSys_edges]
  exact ⟨⟨hsub.trans hs, by rwa [← Set.ncard_eq_toFinset_card A hfin]⟩,
    by rwa [Set.Finite.coe_toFinset]⟩

#print axioms guaranteed
#print axioms linear_le_planar

/-- The exact remaining construction for the full Phelps–Rödl estimate. -/
theorem erdos_1024_iff :
    ((fun n => (Hypergraph.linearIndependenceNumber n : ℝ)) =Θ[atTop]
      (fun n : ℕ => Real.sqrt ((n : ℝ) * Real.log n))) ↔
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ E : Finset (Finset (Fin n)), IsLinear E ∧
      ∀ I, IsIndep E I → (I.card : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log n) := by
  classical
  constructor
  · intro h
    obtain ⟨C, hC⟩ := h.1.bound
    refine ⟨C, ?_⟩
    filter_upwards [hC] with n hn
    obtain ⟨E, he, hm⟩ := worst_case n
    refine ⟨E, he, ?_⟩
    intro I hi
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      hm] at hn
    have hle : I.card ≤ E.hypergraphIndependenceNumber :=
      Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ I), hi⟩)
    exact (Nat.cast_le.mpr hle).trans hn
  · rintro ⟨C, hC⟩
    refine ⟨Asymptotics.IsBigO.of_bound C ?_, erdos_1024_lower⟩
    filter_upwards [hC] with n hn
    obtain ⟨E, he, hb⟩ := hn
    obtain ⟨I, hi, hc⟩ := guaranteed he
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← hc]
    exact hb I hi

#print axioms erdos_1024_iff

end Erdos589Adapter
