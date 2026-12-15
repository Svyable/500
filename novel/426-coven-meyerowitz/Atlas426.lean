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

namespace Atlas426

/-- The integer specialization of FormalConjectures' Tiles predicate.
The proof below uses the literal bijection so it needs no FC imports. -/
theorem cover_of_bijective (F : Finset ℤ) (C : Set ℤ)
    (h : Function.Bijective (fun p : ↥F × C => (p.1 : ℤ) + (p.2 : ℤ))) :
    ∀ t : ℤ, ∃! u : ℤ × ℤ, u.1 ∈ F ∧ u.2 ∈ C ∧ u.1 + u.2 = t := by
  intro t
  obtain ⟨p, hp⟩ := h.2 t
  refine ⟨(p.1.val, p.2.val), ⟨p.1.property, p.2.property, hp⟩, ?_⟩
  rintro ⟨a,b⟩ ⟨ha,hb,hab⟩
  have eq : ((⟨a,ha⟩, ⟨b,hb⟩) : ↥F × C) = p := h.1 (hab.trans hp.symm)
  exact congrArg (fun v : ↥F × C => (v.1.val, v.2.val)) eq

/-- ProofAtlas v36 #404, all integer tiles, using the FC addition map.
The mixed divisor follows from Prajapati's full T2 theorem. -/
theorem t2_of_tiles
    (F : Finset ℤ) (hF : F.Nonempty) (C : Set ℤ)
    (htile : Function.Bijective (fun p : ↥F × C => (p.1 : ℤ) + (p.2 : ℤ)))
    (S : Finset ℕ) (e : ℕ → ℕ) (hS : S.Nonempty)
    (hp : ∀ q ∈ S, q.Prime) (he : ∀ q ∈ S, 0 < e q)
    (hprimary : ∀ q ∈ S, cyclotomic (q ^ e q) ℤ ∣
      ∑ a ∈ F, (X : ℤ[X]) ^ (a - F.min' hF).toNat) :
    cyclotomic (∏ q ∈ S, q ^ e q) ℤ ∣
      ∑ a ∈ F, (X : ℤ[X]) ^ (a - F.min' hF).toNat := by
  exact exact_atlas426 F hF C (cover_of_bijective F C htile) S e hS hp he hprimary

end Atlas426

#print axioms Atlas426.cover_of_bijective
#print axioms Atlas426.t2_of_tiles
