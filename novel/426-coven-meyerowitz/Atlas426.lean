import FullCovenMeyerowitz
import AtlasUniqueCover

open scoped BigOperators
open Polynomial

namespace Atlas426

/-- Exact Atlas 426 necessity statement. Finset prime labels encode a
nonempty family of distinct primes, with independently chosen positive levels.
All integers (including negative tile points), all complements, all levels
and all family sizes are quantified. -/
theorem exact_atlas426
    (F : Finset ℤ) (hF : F.Nonempty) (C : Set ℤ)
    (htile : ∀ t : ℤ, ∃! u : ℤ × ℤ,
      u.1 ∈ F ∧ u.2 ∈ C ∧ u.1 + u.2 = t)
    (S : Finset ℕ) (e : ℕ → ℕ) (hS : S.Nonempty)
    (hp : ∀ q ∈ S, q.Prime) (he : ∀ q ∈ S, 0 < e q)
    (hprimary : ∀ q ∈ S, cyclotomic (q ^ e q) ℤ ∣
      ∑ a ∈ F, (X : ℤ[X]) ^ (a - F.min' hF).toNat) :
    cyclotomic (∏ q ∈ S, q ^ e q) ℤ ∣
      ∑ a ∈ F, (X : ℤ[X]) ^ (a - F.min' hF).toNat := by
  obtain ⟨c, hc⟩ := uniqueCover_sum F C htile
  have h := FullCovenMeyerowitz.finite_integer_tiling_T2 F hF c hc
  unfold T2Induction.PolynomialT2 at h
  simpa only [T2Induction.selectedOrder] using h S e hS hp he hprimary

end Atlas426

#print axioms Atlas426.exact_atlas426

namespace Atlas426

/-- The exact open statement with no externally supplied nonemptiness witness.
The tiling itself yields nonemptiness, hence a minimum-normalized mask. -/
theorem exact_atlas426_of_cover (F : Finset ℤ)
    (htile : ∃ C : Set ℤ, ∀ t : ℤ, ∃! u : ℤ × ℤ,
      u.1 ∈ F ∧ u.2 ∈ C ∧ u.1 + u.2 = t) :
    ∃ hF : F.Nonempty,
      ∀ (S : Finset ℕ) (e : ℕ → ℕ), S.Nonempty →
        (∀ q ∈ S, q.Prime) → (∀ q ∈ S, 0 < e q) →
        (∀ q ∈ S, cyclotomic (q ^ e q) ℤ ∣
          ∑ a ∈ F, (X : ℤ[X]) ^ (a - F.min' hF).toNat) →
        cyclotomic (∏ q ∈ S, q ^ e q) ℤ ∣
          ∑ a ∈ F, (X : ℤ[X]) ^ (a - F.min' hF).toNat := by
  obtain ⟨C, hC⟩ := htile
  obtain ⟨c, hc⟩ := uniqueCover_sum F C hC
  refine ⟨convolution_nonempty F c hc, ?_⟩
  intro S e hS hp he hprimary
  exact exact_atlas426 F _ C hC S e hS hp he hprimary

end Atlas426

#print axioms Atlas426.exact_atlas426_of_cover
