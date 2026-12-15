import Ramsey
import Mathlib.Data.Fintype.Option

/-!
# Sharp local absorption threshold

Use a grid with t−1 rows, t−2 ordinary columns and one extra column.
All pairs of distinct ordinary points are red. An edge incident with the
extra column is red precisely within a row. Hence a blue clique projects
injectively to rows and a red clique touching the extra column projects
injectively to columns.
-/
namespace Erdos1015

open SimpleGraph Finset

/-- At equality in the local size test, the reserve can fail to absorb
even one vertex of a blue (t−1)-clique. -/
theorem crosses_sharp (t : ℕ) (ht : 3 ≤ t) :
    ∃ G : SimpleGraph (Fin (t-1) × Option (Fin (t-2))), ∃ A B,
      G.IsNClique ((t-1)*(t-2)) A ∧ Gᶜ.IsNClique (t-1) B ∧
      Disjoint A B ∧ A ∪ B = univ ∧
      ∀ K, G.IsNClique t K ∨ Gᶜ.IsNClique t K → Disjoint K B := by
  let V := Fin (t-1) × Option (Fin (t-2))
  let G : SimpleGraph V := {
    Adj := fun x y => x ≠ y ∧ (x.1 = y.1 ∨ (x.2 ≠ none ∧ y.2 ≠ none))
    symm := by
      constructor
      rintro x y ⟨h,he | he⟩
      · exact ⟨h.symm,Or.inl he.symm⟩
      · exact ⟨h.symm,Or.inr he.symm⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  let A : Finset V := univ ×ˢ univ.erase none
  let B : Finset V := univ ×ˢ {none}
  have ha (x : V) : x ∈ A ↔ x.2 ≠ none := by unfold A; rw [mem_product]; simp
  have hb (x : V) : x ∈ B ↔ x.2 = none := by unfold B; rw [mem_product]; simp
  refine ⟨G,A,B,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩
  · intro x hx y hy hxy
    exact ⟨hxy,Or.inr ⟨(ha x).mp hx,(ha y).mp hy⟩⟩
  · simp [A,card_erase_of_mem]
  · intro x hx y hy hxy
    refine (G.compl_adj _ _).mpr ⟨hxy,?_⟩
    rintro ⟨_,he | he⟩
    · exact hxy (Prod.ext he (((hb x).mp hx).trans ((hb y).mp hy).symm))
    · exact he.1 ((hb x).mp hx)
  · simp [B]
  · exact disjoint_left.mpr (fun {x} hx hy => (ha x).mp hx ((hb x).mp hy))
  · ext x
    rw [mem_union,ha,hb]
    exact iff_of_true (or_comm.mpr (Classical.em _)) (mem_univ _)
  intro K hc
  refine disjoint_left.mpr ?_
  intro x hx hxb
  rcases hc with hr | hc
  · have hrow (y : V) (hy : y ∈ K) : x.1 = y.1 := by
      by_cases hxy : x = y
      · exact congrArg Prod.fst hxy
      exact (hr.isClique hx hy hxy).2.resolve_right (fun h => h.1 ((hb x).mp hxb))
    have hle : K.card ≤ (univ : Finset (Option (Fin (t-2)))).card :=
      card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
        (fun y hy z hz e => Prod.ext ((hrow y hy).symm.trans (hrow z hz)) e)
    rw [hr.card_eq,card_univ,Fintype.card_option,Fintype.card_fin] at hle
    omega
  · have hle : K.card ≤ (univ : Finset (Fin (t-1))).card := by
      refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) ?_
      intro y hy z hz e
      by_contra hne
      exact ((G.compl_adj _ _).mp (hc.isClique hy hz hne)).2 ⟨hne,Or.inl e⟩
    rw [hc.card_eq,card_univ,Fintype.card_fin] at hle
    omega

end Erdos1015

#print axioms Erdos1015.crosses_sharp
