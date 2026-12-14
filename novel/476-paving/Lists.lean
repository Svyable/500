import RotaPaving

namespace Paving
open Finset
variable {α : Type*} {n : ℕ}

/-- A triangular schedule of forbidden entries. Indices start at zero. -/
def Schedule (F : Fin n → Fin n → Finset α) : Prop :=
  ∀ i j, F i j = ∅ ∨ (j.val < i.val ∧ (F i j).card + j.val + 3 ≤ n)

theorem scheduled [DecidableEq α] {S : Finset (Fin n)} {B : Fin n → Finset α}
    {G : Fin n → Finset α → Prop} {F : Fin n → Fin n → Finset α}
    (h : Schedule F) (H : Instance S B G) (big : 3 ≤ S.card)
    (tail : ∀ i ∈ S, n ≤ i.val + S.card) : Avoid S B G F := by
  induction S using Finset.strongInductionOn generalizing B G with
  | _ S ih =>
    by_cases eq : S.card = 3
    · obtain ⟨A,m,u,g⟩ := layouts H big
      refine ⟨A,m,u,g,?_⟩
      intro i _ j hj
      have t := tail j hj
      have z : F i j = ∅ := by
        rcases h i j with e|⟨_,le⟩
        · exact e
        exact card_eq_zero.mp (by omega)
      simp [z]
    obtain ⟨p,hp,least⟩ := exists_min_image S Fin.val (card_pos.mp (by omega))
    apply step_avoiding H hp F
    · intro j hj
      rcases h p j with e|⟨lt,_⟩
      · exact e
      exact (Nat.not_lt_of_ge (least j hj) lt).elim
    · intro i _
      have t := tail p hp
      rcases h i p with e|⟨_,le⟩
      · rw [e,card_empty]; omega
      omega
    · intro B' G' prev
      apply ih (S.erase p) (erase_ssubset hp) prev (by rw [card_erase_of_mem hp]; omega)
      intro i hi
      obtain ⟨ne,mem⟩ := mem_erase.mp hi
      have lt : p.val < i.val := lt_of_le_of_ne (least i mem) (fun e => ne (Fin.ext e.symm))
      have t := tail p hp
      rw [card_erase_of_mem hp]
      omega

theorem list_rota (hn : 3 ≤ n)
    (M : Fin n → Matroid α) (B : Fin n → Finset α)
    (size : ∀ i, (B i).card = n)
    (apart : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (ground : ∀ i j, (↑(B i) : Set α) ⊆ (M j).E)
    (bases : ∀ i, (M i).IsBase ↑(B i))
    (paving : ∀ i (X : Finset α), (↑X : Set α) ⊆ (M i).E →
      X.card < n → (M i).Indep ↑X) :
    ∀ F : Fin n → Fin n → Finset α, Schedule F →
    ∃ A : ∀ i, Fin n ≃ ↥(B i), (∀ i j, (A i j).val ∉ F i j) ∧
      ∀ j, (M j).IsBase (Set.range fun i => (A i j).val) := by
  classical
  intro F h
  have H : Instance univ B (fun i => accepts (M i)) := by
    constructor
    · intro i _; simp [size]
    · exact fun i _ j _ => apart i j
    · exact fun i _ => paving_flex _ n (paving i) (bases i) (size i)
    · exact fun i _ _ => bases i
  obtain ⟨A,mem,inj,good,avoid⟩ := scheduled h H (by simpa using hn)
    (by intro i _; simp)
  let f (i : Fin n) (j : Fin n) : ↥(B i) := ⟨A i j,mem i (mem_univ _) j (mem_univ _)⟩
  have bij (i : Fin n) : Function.Bijective (f i) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun _ _ e => inj i (mem_univ _) (mem_univ _) (mem_univ _) (congrArg Subtype.val e),?_⟩
    simp [size]
  refine ⟨fun i => Equiv.ofBijective (f i) (bij i), fun i j => avoid i (mem_univ _) j (mem_univ _), ?_⟩
  intro j
  change (M j).IsBase (Set.range fun i => A i j)
  have eq : (↑(univ.image fun i => A i j) : Set α) = Set.range (fun i => A i j) := by
    ext x; simp
  rw [← eq]
  apply good j (mem_univ _)
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact ground i j (mem i (mem_univ _) j (mem_univ _))

end Paving

#print axioms Paving.scheduled
#print axioms Paving.list_rota
