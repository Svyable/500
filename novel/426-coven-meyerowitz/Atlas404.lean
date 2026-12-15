import Atlas426
import IntegerWindow

open scoped BigOperators
open Polynomial

namespace Atlas426.Window

/-- A finite prescribed patch forces its own unique completion AND every mixed
cyclotomic divisor from T2. The second conclusion uses the verified global
theorem of Jitendra Prajapati via the repository's literal tiling adapter. -/
theorem finite_window_T2 (F : Finset ℤ) (hF : F.Nonempty)
    (C : Set ℤ) (s : ℤ) (n : ℕ) (hn : window (diam F hF) ≤ n)
    (h : ∀ t : ℤ, s ≤ t → t < s + n →
      ∃! u : ℤ × ℤ, u.1 ∈ F ∧ u.2 ∈ C ∧ u.1 + u.2 = t) :
    (∃! B : Set ℤ, UniqueCover F B ∧
      ∀ i : ℤ, s - F.max' hF ≤ i → i < s + n - F.min' hF → (i ∈ B ↔ i ∈ C)) ∧
    (∀ (S : Finset ℕ) (e : ℕ → ℕ), S.Nonempty →
      (∀ q ∈ S, q.Prime) → (∀ q ∈ S, 0 < e q) →
      (∀ q ∈ S, cyclotomic (q ^ e q) ℤ ∣
        ∑ a ∈ F, (X : ℤ[X]) ^ (a - F.min' hF).toNat) →
      cyclotomic (∏ q ∈ S, q ^ e q) ℤ ∣
        ∑ a ∈ F, (X : ℤ[X]) ^ (a - F.min' hF).toNat) := by
  have he := unique_patch_extension F hF C s n hn h
  refine ⟨he, ?_⟩
  obtain ⟨B,⟨hB,_⟩,_⟩ := he
  exact Atlas426.exact_atlas426 F hF B hB

/-- Recover ProofAtlas #404 (previously #426) by restricting the given
representations to one interval. -/
theorem atlas404 (F : Finset ℤ) (hF : F.Nonempty) (C : Set ℤ)
    (htile : ∀ t : ℤ, ∃! u : ℤ × ℤ,
      u.1 ∈ F ∧ u.2 ∈ C ∧ u.1 + u.2 = t)
    (S : Finset ℕ) (e : ℕ → ℕ) (hS : S.Nonempty)
    (hp : ∀ q ∈ S, q.Prime) (he : ∀ q ∈ S, 0 < e q)
    (hprimary : ∀ q ∈ S, cyclotomic (q ^ e q) ℤ ∣
      ∑ a ∈ F, (X : ℤ[X]) ^ (a - F.min' hF).toNat) :
    cyclotomic (∏ q ∈ S, q ^ e q) ℤ ∣
      ∑ a ∈ F, (X : ℤ[X]) ^ (a - F.min' hF).toNat :=
  (finite_window_T2 F hF C 0 _ le_rfl (fun t _ _ => htile t)).2 S e hS hp he hprimary

end Atlas426.Window
#print axioms Atlas426.Window.finite_window_T2
#print axioms Atlas426.Window.atlas404
