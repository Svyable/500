import Three
import Induction

/-! Rota's basis conjecture for paving matroids.
The multi-matroid statement and the induction idea are due to Geelen
and Humphries. See README.md for the source and the rank-three proof. -/
namespace Paving
open Finset
variable {α ι : Type*}

theorem layouts [DecidableEq α] [DecidableEq ι]
    {S : Finset ι} {B : ι → Finset α} {G : ι → Finset α → Prop}
    (H : Instance S B G) (big : 3 ≤ S.card) : Solved S B G := by
  induction S using Finset.strongInductionOn generalizing B G with
  | _ S ih =>
    by_cases n : S.card = 3
    · exact base_three H n
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < S.card by omega)
    apply step H (by omega) hp
    intro B' G' prev
    exact ih (S.erase p) (erase_ssubset hp) prev (by rw [card_erase_of_mem hp]; omega)

/-- Geelen–Humphries, Theorem 1.1. Input row i is a basis of M i.
Column j of the resulting array must be a basis of M j. The ambient
type may include elements outside the union of the rows. -/
theorem geelen_humphries {n : ℕ} (hn : 3 ≤ n)
    (M : Fin n → Matroid α) (B : Fin n → Finset α)
    (size : ∀ i, (B i).card = n)
    (apart : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (ground : ∀ i j, (↑(B i) : Set α) ⊆ (M j).E)
    (bases : ∀ i, (M i).IsBase ↑(B i))
    (paving : ∀ i (X : Finset α), (↑X : Set α) ⊆ (M i).E →
      X.card < n → (M i).Indep ↑X) :
    ∃ A : ∀ i, Fin n ≃ ↥(B i), ∀ j, (M j).IsBase (Set.range fun i => (A i j).val) := by
  classical
  have H : Instance univ B (fun i => accepts (M i)) := by
    constructor
    · intro i _; simp [size]
    · exact fun i _ j _ => apart i j
    · exact fun i _ => paving_flex _ n (paving i) (bases i) (size i)
    · exact fun i _ _ => bases i
  obtain ⟨A,mem,inj,good⟩ := layouts H (by simpa using hn)
  let f (i : Fin n) (j : Fin n) : ↥(B i) := ⟨A i j,mem i (mem_univ _) j (mem_univ _)⟩
  have bij (i : Fin n) : Function.Bijective (f i) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun _ _ e => inj i (mem_univ _) (mem_univ _) (mem_univ _) (congrArg Subtype.val e),?_⟩
    simp [size]
  refine ⟨fun i => Equiv.ofBijective (f i) (bij i), ?_⟩
  intro j
  change (M j).IsBase (Set.range fun i => A i j)
  have eq : (↑(univ.image fun i => A i j) : Set α) = Set.range (fun i => A i j) := by
    ext x; simp
  rw [← eq]
  apply good j (mem_univ _)
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact ground i j (mem i (mem_univ _) j (mem_univ _))

/-- The single-matroid version in the repository's labelled row model. -/
theorem rota_paving {n : ℕ} (hn : 3 ≤ n) (M : Matroid (Fin n × Fin n))
    (rows : ∀ i, M.IsBase (Set.range fun j => (i,j)))
    (paving : ∀ X : Finset (Fin n × Fin n), X.card < n → M.Indep ↑X) :
    ∃ p : Fin n → Equiv.Perm (Fin n), ∀ j, M.IsBase (Set.range fun i => (i,p i j)) := by
  let B (i : Fin n) := univ.image fun j : Fin n => (i,j)
  have eq (i : Fin n) : (↑(B i) : Set (Fin n × Fin n)) = Set.range (fun j => (i,j)) := by
    ext x; simp [B]
  have size (i : Fin n) : (B i).card = n := by
    have h : Function.Injective (fun j : Fin n => (i,j)) := fun _ _ e => congrArg Prod.snd e
    unfold B
    rw [card_image_of_injective _ h,card_univ,Fintype.card_fin]
  have base (i : Fin n) : M.IsBase ↑(B i) := by rw [eq]; exact rows i
  have apart (i j : Fin n) (ne : i ≠ j) : Disjoint (B i) (B j) := by
    apply disjoint_left.mpr
    intro x hi hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    obtain ⟨v,_,e⟩ := mem_image.mp hj
    exact ne (congrArg Prod.fst e.symm)
  obtain ⟨A,h⟩ := geelen_humphries hn (fun _ => M) B size apart
    (fun i _ => (base i).subset_ground) base (fun _ X _ => paving X)
  let f (i j : Fin n) := (A i j).val.2
  have point (i j : Fin n) : (A i j).val = (i,f i j) := by
    obtain ⟨k,_,hk⟩ := mem_image.mp (A i j).property
    unfold f
    rw [← hk]
  have inj (i : Fin n) : Function.Injective (f i) := by
    intro j k e
    apply (A i).injective
    apply Subtype.ext
    rw [point i j,point i k,e]
  refine ⟨fun i => Equiv.ofBijective (f i) (Finite.injective_iff_bijective.mp (inj i)),?_⟩
  intro j
  have e : (fun i => (A i j).val) = fun i => (i,f i j) := funext (fun i => point i j)
  have result := h j
  rw [e] at result
  exact result

theorem rota_six (M : Matroid (Fin 6 × Fin 6))
    (rows : ∀ i, M.IsBase (Set.range fun j => (i,j)))
    (paving : ∀ X : Finset (Fin 6 × Fin 6), X.card < 6 → M.Indep ↑X) :
    ∃ p : Fin 6 → Equiv.Perm (Fin 6), ∀ j, M.IsBase (Set.range fun i => (i,p i j)) :=
  rota_paving (by decide) M rows paving

#print axioms layouts
#print axioms geelen_humphries
#print axioms rota_paving
#print axioms rota_six
end Paving
