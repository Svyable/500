import Witness

namespace ProofAtlas500.Plane12.Eight
open Finset
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private def base : Finset ℕ := {0,2,3,4,5,6,12,13,14,20,21,22,23}

-- Lines on x that meet L are forced inside every flat containing x and L.
private def cone (L : Finset ℕ) (x : ℕ) :=
  ((star x).filter fun M => decide ((L ∩ M).Nonempty)).toFinset.biUnion id

private theorem test : ∀ L ∈ table, L ⊆ base →
    ∃ M ∈ table, Disjoint L M ∧ ∀ x ∈ M,
      (cone L x).card = 13 ∧
      (cone L x ∈ selected ∨ ∃ N ∈ table,
        2 ≤ (N ∩ cone L x).card ∧ ¬ N ⊆ cone L x) := by
  decide +kernel

theorem all_eight (A : Finset ℕ) : A ∈ selected ↔ exampleDesign.Flat A := by
  refine ⟨selected_eight.2.1 A,fun ha => ?_⟩
  have hb : base ∈ selected := by decide +kernel
  by_cases eq : A = base
  · exact eq.symm ▸ hb
  have hl := exampleDesign.flat_pair ha (selected_eight.2.1 _ hb) eq
  obtain ⟨M,hm,dis,good⟩ := test (A ∩ base) (List.mem_toFinset.mp hl) inter_subset_right
  have ml : M ∈ exampleDesign.lines := List.mem_toFinset.mpr hm
  obtain ⟨x,xm,xa⟩ : ∃ x ∈ M, x ∈ A := by
    rcases exampleDesign.flat_meets ha ml with one|sub
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (M ∩ A).card by omega)
      exact ⟨x,mem_inter.mp hx⟩
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < M.card by rw [exampleDesign.four M ml]; decide)
      exact ⟨x,hx,sub hx⟩
  have sub : cone (A ∩ base) x ⊆ A := by
    intro y hy
    obtain ⟨N,hn,yn⟩ := mem_biUnion.mp hy
    simp only [List.mem_toFinset,List.mem_filter,star,decide_eq_true_eq] at hn
    obtain ⟨⟨nt,xn⟩,z,hz⟩ := hn
    obtain ⟨zl,zn⟩ := mem_inter.mp hz
    have za := (mem_inter.mp zl).1
    have line : N ∈ exampleDesign.lines := List.mem_toFinset.mpr nt
    rcases exampleDesign.flat_meets ha line with one|s
    · have zx := card_le_one.mp one.le z (mem_inter.mpr ⟨zn,za⟩) x (mem_inter.mpr ⟨xn,xa⟩)
      exact (disjoint_left.mp dis zl (zx.symm ▸ xm)).elim
    · exact s yn
  obtain ⟨size,rest⟩ := good x xm
  have same := eq_of_subset_of_card_le sub (by rw [size,ha.2.1])
  rw [same] at rest
  rcases rest with ok|⟨N,hn,ge,bad⟩
  · exact ok
  · exact (bad (ha.2.2 N (List.mem_toFinset.mpr hn) ge)).elim

theorem eight_witness :
    ∃ (K : Design ℕ) (T : Finset (Finset ℕ)), T.card = 8 ∧
      (∀ A, A ∈ T ↔ K.Flat A) ∧ K.BoundedLines T ∧ ¬ K.PairExtension :=
  ⟨exampleDesign,selected,selected_eight.1,all_eight,selected_eight.2.2,no_pair_extension⟩

#print axioms all_eight
#print axioms eight_witness
end ProofAtlas500.Plane12.Eight
