import CMCharacterizationSufficiency
import AtlasSpectralIndicator

open scoped BigOperators
open Polynomial CMCharacterization CanonicalMaskPolynomial

noncomputable section
namespace Atlas426.Spectral

/-- Exact normalized integer cover; its natural multiplicities are forced
to be Boolean by the actual covering equation. -/
def Cover (A : Finset ℕ) (c : ℤ → ℕ) : Prop :=
  ∀ t : ℤ, (∑ a ∈ A, c (t - (a : ℤ))) = 1

def Spectrum (A : Finset ℕ) : Finset ℕ :=
  primaryDivisors (mask A)

/-- A common cyclic complement determines primary ownership for every
positive prime-power order, including orders outside the period. -/
theorem common_cyclic_primary {N : ℕ} [NeZero N]
    (A D B : AddMonoidAlgebra ℤ (ZMod N))
    (hA : A * B = StripeCollapse.constantMask 1)
    (hD : D * B = StripeCollapse.constantMask 1)
    (q k : ℕ) (hq : q.Prime) :
    cyclotomic (q ^ (k+1)) ℤ ∣ maskPolynomial A ↔
    cyclotomic (q ^ (k+1)) ℤ ∣ maskPolynomial D := by
  constructor
  · intro h
    have hperiod := PrimaryAllocation.primary_divisor_within_period A B hA hq h
    have hn := (PrimaryAllocation.primary_owner_iff_not A B hA hq hperiod).mp h
    exact (PrimaryAllocation.primary_owner_iff_not D B hD hq hperiod).mpr hn
  · intro h
    have hperiod := PrimaryAllocation.primary_divisor_within_period D B hD hq h
    have hn := (PrimaryAllocation.primary_owner_iff_not D B hD hq hperiod).mp h
    exact (PrimaryAllocation.primary_owner_iff_not A B hA hq hperiod).mpr hn

/-- The same integer complement admits one positive period larger than
both tile supports. No common-period hypothesis is supplied. -/
theorem common_period (A D : Finset ℕ) (c : ℤ → ℕ)
    (hA0 : 0 ∈ A) (hD0 : 0 ∈ D) (ht : Cover A c) :
    ∃ N : ℕ, 0 < N ∧ Function.Periodic c (N : ℤ) ∧
      (∀ a ∈ A, a < N) ∧ (∀ d ∈ D, d < N) := by
  let L := A.max' ⟨0,hA0⟩
  let M := D.max' ⟨0,hD0⟩
  obtain ⟨P,hP,hper⟩ := IntegerCyclicReduction.period_above_support A c L
    hA0 (Finset.max'_mem A _) (fun a ha => Finset.le_max' A a ha) ht
  have hPpos : 0 < P := by omega
  have h1 : P ≤ (M+1)*P := by
    simpa using Nat.mul_le_mul_right P (show 1 ≤ M+1 by omega)
  have h2 : M+1 ≤ (M+1)*P := by
    simpa using Nat.mul_le_mul_left (M+1) (show 1 ≤ P by omega)
  refine ⟨(M+1)*P,by omega,?_,?_,?_⟩
  · simpa only [Nat.cast_mul] using hper.nat_mul (M+1)
  · intro a ha
    have haL : a ≤ L := Finset.le_max' A a ha
    omega
  · intro d hd
    have hdM : d ≤ M := Finset.le_max' D d hd
    omega

/-- Necessity of spectral equality for two actual normalized tiles with
the same complement. The common period is constructed above. -/
theorem common_cover_spectrum (A D : Finset ℕ) (c : ℤ → ℕ)
    (hA0 : 0∈A) (hD0 : 0∈D) (hA : Cover A c) (hD : Cover D c) :
    Spectrum A = Spectrum D := by
  classical
  obtain ⟨N,hN,hper,hAb,hDb⟩ := common_period A D c hA0 hD0 hA
  letI : NeZero N := ⟨hN.ne'⟩
  let B : AddMonoidAlgebra ℤ (ZMod N) := IntegerCyclicReduction.complementMask c
  let U : AddMonoidAlgebra ℤ (ZMod N) := IntegerCyclicReduction.tileMask A
  let V : AddMonoidAlgebra ℤ (ZMod N) := IntegerCyclicReduction.tileMask D
  have htU : U * B = StripeCollapse.constantMask 1 :=
    IntegerCyclicReduction.cyclic_convolution_of_periodic_tiling A c hper hA
  have htV : V * B = StripeCollapse.constantMask 1 :=
    IntegerCyclicReduction.cyclic_convolution_of_periodic_tiling D c hper hD
  have hpU : maskPolynomial U = mask A :=
    IntegerCyclicReduction.tileMask_polynomial A hAb
  have hpV : maskPolynomial V = mask D :=
    IntegerCyclicReduction.tileMask_polynomial D hDb
  have hmaskA : mask A ≠ 0 := mask_ne_zero A ⟨0,hA0⟩
  have hmaskD : mask D ≠ 0 := mask_ne_zero D ⟨0,hD0⟩
  ext s
  change s ∈ primaryDivisors (mask A) ↔ s ∈ primaryDivisors (mask D)
  rw [mem_primaryDivisors_iff _ hmaskA,mem_primaryDivisors_iff _ hmaskD]
  constructor
  · rintro ⟨⟨q,k,hq,hk,rfl⟩,hd⟩
    refine ⟨⟨q,k,hq,hk,rfl⟩,?_⟩
    cases k with
    | zero => omega
    | succ k =>
      have he := common_cyclic_primary U V B htU htV q k hq
      rw [hpU,hpV] at he
      exact he.mp hd
  · rintro ⟨⟨q,k,hq,hk,rfl⟩,hd⟩
    refine ⟨⟨q,k,hq,hk,rfl⟩,?_⟩
    cases k with
    | zero => omega
    | succ k =>
      have he := common_cyclic_primary U V B htU htV q k hq
      rw [hpU,hpV] at he
      exact he.mpr hd

/-- Same primary spectrum means the same missing-digit indices at any
fixed positive cyclic period. -/
theorem same_missing_levels (A D : Finset ℕ)
    (hA : A.Nonempty) (hD : D.Nonempty) (hs : Spectrum A = Spectrum D)
    (N : ℕ) : missingLevels (mask A) N = missingLevels (mask D) N := by
  classical
  have hmaskA := mask_ne_zero A hA
  have hmaskD := mask_ne_zero D hD
  ext v
  rw [mem_missingLevels_iff,mem_missingLevels_iff]
  constructor
  · rintro ⟨hq,hk,hn⟩
    refine ⟨hq,hk,?_⟩
    intro hd
    have hmem : v.1 ^ (v.2+1) ∈ Spectrum D :=
      (mem_primaryDivisors_iff _ hmaskD _).mpr
        ⟨⟨v.1,v.2+1,Nat.prime_of_mem_primeFactors hq,by omega,rfl⟩,hd⟩
    rw [← hs] at hmem
    exact hn ((mem_primaryDivisors_iff _ hmaskA _).mp hmem).2
  · rintro ⟨hq,hk,hn⟩
    refine ⟨hq,hk,?_⟩
    intro hd
    have hmem : v.1 ^ (v.2+1) ∈ Spectrum A :=
      (mem_primaryDivisors_iff _ hmaskA _).mpr
        ⟨⟨v.1,v.2+1,Nat.prime_of_mem_primeFactors hq,by omega,rfl⟩,hd⟩
    rw [hs] at hmem
    exact hn ((mem_primaryDivisors_iff _ hmaskD _).mp hmem).2

/-- The canonical complement depends only on the primary spectrum, not
on the actual tile or the choice of its original complement. -/
theorem same_standard_complement (A D : Finset ℕ)
    (hA : A.Nonempty) (hD : D.Nonempty) (hs : Spectrum A = Spectrum D)
    (N : ℕ) [NeZero N] :
    standardComplement (N:=N) (mask A) = standardComplement (N:=N) (mask D) := by
  unfold standardComplement
  rw [same_missing_levels A D hA hD hs N]

/-- Fixed-period constructive sufficiency with the actual common witness
exposed. The period is allowed to depend on the spectrum, not on A. -/
theorem cover_standard_at_period (A : Finset ℕ) (hA : A.Nonempty)
    (N : ℕ) [NeZero N] (hN : ∀ s ∈ Spectrum A, s ∣ N)
    (hT1 : T1 (mask A)) (hT2 : T2 (mask A)) :
    Cover A (integerComplementOfMask (standardComplement (N:=N) (mask A))) := by
  apply integer_tiling_of_cyclic_convolution
  · exact standardComplement_nonnegative _
  · apply cyclic_tiling_of_mass_and_root_coverage
    · rw [tileMask_mass]
      rw [standardComplement_mass]
      exact T1_missing_level_mass (mask A) (mask_ne_zero A hA) hT1 N (NeZero.ne N) hN
    · intro z hz hne
      rw [tileMask_evaluate_eq_aeval A hz]
      exact standardComplement_root_coverage (mask A) hT2 hz hne

/-- All tiles with one primary spectrum share the same explicit
canonical complement. No common-period assumption and no finiteness
assumption on the family. -/
theorem common_spectrum_family_iff (D : Set (Finset ℕ))
    (hD : D.Nonempty) (hzero : ∀ A∈D, 0∈A) :
    (∃ c : ℤ → ℕ, ∀ A∈D, Cover A c) ↔
      ((∀ A∈D, ∃ c : ℤ → ℕ, Cover A c) ∧
        ∀ A∈D, ∀ B∈D, Spectrum A = Spectrum B) := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨fun A hA => ⟨c,hc A hA⟩,fun A hA B hB =>
      common_cover_spectrum A B c (hzero A hA) (hzero B hB) (hc A hA) (hc B hB)⟩
  · rintro ⟨htile,hspec⟩
    obtain ⟨B,hB⟩ := hD
    let N := primaryPeriod (mask B)
    letI : NeZero N := ⟨(primaryPeriod_pos (mask B)).ne'⟩
    refine ⟨integerComplementOfMask (standardComplement (N:=N) (mask B)),?_⟩
    intro A hA
    have hAn : A.Nonempty := ⟨0,hzero A hA⟩
    have hBn : B.Nonempty := ⟨0,hzero B hB⟩
    have hs := hspec A hA B hB
    obtain ⟨c,hc⟩ := htile A hA
    have hT1 := normalized_integer_tiling_T1 A c (hzero A hA) hc
    have hT2 : T2 (mask A) := IntegerT2Completion.normalized_integer_tiling_T2 A c (hzero A hA) hc
    have hN : ∀ s ∈ Spectrum A, s ∣ N := by
      intro s hmem
      rw [hs] at hmem
      exact primary_dvd_primaryPeriod (mask B) hmem
    rw [← same_standard_complement A B hAn hBn hs N]
    exact cover_standard_at_period A hAn N hN hT1 hT2

/-- Pairwise compatibility already implies global compatibility for any
nonempty family of normalized finite tiles of arbitrary cardinality. -/
theorem pairwise_common_family_iff (D : Set (Finset ℕ))
    (hD : D.Nonempty) (hzero : ∀ A∈D, 0∈A) :
    (∀ A∈D, ∀ B∈D, ∃ c : ℤ → ℕ, Cover A c ∧ Cover B c) ↔
      ∃ c : ℤ → ℕ, ∀ A∈D, Cover A c := by
  constructor
  · intro h
    apply (common_spectrum_family_iff D hD hzero).mpr
    constructor
    · intro A hA
      obtain ⟨c,hc,_⟩ := h A hA A hA
      exact ⟨c,hc⟩
    · intro A hA B hB
      obtain ⟨c,hcA,hcB⟩ := h A hA B hB
      exact common_cover_spectrum A B c (hzero A hA) (hzero B hB) hcA hcB
  · rintro ⟨c,hc⟩ A hA B hB
    exact ⟨c,hc A hA,hc B hB⟩

end Atlas426.Spectral

#print axioms Atlas426.Spectral.common_cyclic_primary
#print axioms Atlas426.Spectral.common_period
#print axioms Atlas426.Spectral.common_cover_spectrum
#print axioms Atlas426.Spectral.same_missing_levels
#print axioms Atlas426.Spectral.same_standard_complement
#print axioms Atlas426.Spectral.cover_standard_at_period
#print axioms Atlas426.Spectral.common_spectrum_family_iff
#print axioms Atlas426.Spectral.pairwise_common_family_iff

namespace Atlas426.Spectral

/-- Normalize a nonempty signed tile by its minimum, totalized at the empty
set. This normalization preserves the SAME complement, not merely existence
of a possibly tile-dependent translated complement. -/
def normalize (A : Finset ℤ) : Finset ℕ :=
  if h : A.Nonempty then IntegerSetNormalization.normalizedSet A (A.min' h) else ∅

def SignedCover (A : Finset ℤ) (c : ℤ → ℕ) : Prop :=
  ∀ t : ℤ, (∑ a ∈ A, c (t-a)) = 1

def SignedSpectrum (A : Finset ℤ) : Finset ℕ := Spectrum (normalize A)

theorem normalize_zero (A : Finset ℤ) (hA : A.Nonempty) : 0 ∈ normalize A := by
  unfold normalize
  rw [dif_pos hA]
  exact IntegerSetNormalization.zero_mem_normalizedSet A _ (Finset.min'_mem A hA)

theorem normalize_cover_iff (A : Finset ℤ) (hA : A.Nonempty) (c : ℤ → ℕ) :
    SignedCover A c ↔ Cover (normalize A) c := by
  unfold normalize
  rw [dif_pos hA]
  let m := A.min' hA
  have hmin : ∀ a ∈ A, m ≤ a := fun a ha => Finset.min'_le A a ha
  constructor
  · intro h t
    have hh := IntegerSetNormalization.normalized_tiling_equation A c m hmin h (t+m)
    calc
      (∑ e ∈ IntegerSetNormalization.normalizedSet A m, c (t-(e:ℤ))) =
        ∑ e ∈ IntegerSetNormalization.normalizedSet A m,
          IntegerSetNormalization.shiftedComplement c m (t+m-(e:ℤ)) := by
            apply Finset.sum_congr rfl
            intro e he
            unfold IntegerSetNormalization.shiftedComplement
            congr 1
            omega
      _ = 1 := hh
  · intro h t
    have hh := integer_tiling_of_normalized_tiling A m hmin c h (t-m)
    calc
      (∑ a ∈ A,c (t-a)) = ∑ a ∈ A,c (t-m-a+m) := by
        apply Finset.sum_congr rfl
        intro a ha
        congr 1
        omega
      _ = 1 := hh

/-- Arbitrary signed finite tiles, all cardinalities, with nonemptiness
explicit. Individual translations of tiles preserve the common complement. -/
theorem common_signed_spectrum_iff (D : Set (Finset ℤ))
    (hD : D.Nonempty) (hne : ∀ A∈D,A.Nonempty) :
    (∃ c : ℤ → ℕ, ∀ A∈D,SignedCover A c) ↔
      ((∀ A∈D,∃ c : ℤ → ℕ,SignedCover A c) ∧
        ∀ A∈D,∀ B∈D,SignedSpectrum A=SignedSpectrum B) := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨fun A hA => ⟨c,hc A hA⟩,?_⟩
    intro A hA B hB
    exact common_cover_spectrum (normalize A) (normalize B) c
      (normalize_zero A (hne A hA)) (normalize_zero B (hne B hB))
      ((normalize_cover_iff A (hne A hA) c).mp (hc A hA))
      ((normalize_cover_iff B (hne B hB) c).mp (hc B hB))
  · rintro ⟨htile,hspec⟩
    let E : Set (Finset ℕ) := normalize '' D
    have hE : E.Nonempty := by
      obtain ⟨A,hA⟩ := hD
      exact ⟨normalize A,⟨A,hA,rfl⟩⟩
    have hz : ∀ U∈E,0∈U := by
      rintro U ⟨A,hA,rfl⟩
      exact normalize_zero A (hne A hA)
    have htiles : ∀ U∈E,∃ c : ℤ → ℕ,Cover U c := by
      rintro U ⟨A,hA,rfl⟩
      obtain ⟨c,hc⟩ := htile A hA
      exact ⟨c,(normalize_cover_iff A (hne A hA) c).mp hc⟩
    have hs : ∀ U∈E,∀ V∈E,Spectrum U=Spectrum V := by
      rintro U ⟨A,hA,rfl⟩ V ⟨B,hB,rfl⟩
      exact hspec A hA B hB
    obtain ⟨c,hc⟩ := (common_spectrum_family_iff E hE hz).mpr ⟨htiles,hs⟩
    refine ⟨c,?_⟩
    intro A hA
    exact (normalize_cover_iff A (hne A hA) c).mpr (hc (normalize A) ⟨A,hA,rfl⟩)

end Atlas426.Spectral

#print axioms Atlas426.Spectral.normalize_cover_iff
#print axioms Atlas426.Spectral.common_signed_spectrum_iff

namespace Atlas426.Spectral

/-- No nonemptiness assumption on each input tile: actual tilability
derives it. All complements are literal subsets of Z and all representations
are unique signed pairs, using the earlier independently checked bridge. -/
theorem common_literal_spectrum_iff (D : Set (Finset ℤ)) (hD : D.Nonempty) :
    (∃ C : Set ℤ,∀ A∈D,Atlas426.UniqueCover A C) ↔
    ((∀ A∈D,∃ C : Set ℤ,Atlas426.UniqueCover A C) ∧
      ∀ A∈D,∀ B∈D,SignedSpectrum A=SignedSpectrum B) := by
  constructor
  · rintro ⟨C,hC⟩
    have hne : ∀ A∈D,A.Nonempty := fun A hA =>
      Atlas426.convolution_nonempty A (indicator C) (indicator_cover A C (hC A hA))
    have hc : ∀ A∈D,SignedCover A (indicator C) := fun A hA =>
      indicator_cover A C (hC A hA)
    have hspec := ((common_signed_spectrum_iff D hD hne).mp ⟨indicator C,hc⟩).2
    exact ⟨fun A hA => ⟨C,hC A hA⟩,hspec⟩
  · rintro ⟨hTile,hSpec⟩
    have htiles : ∀ A∈D,∃ c : ℤ → ℕ,SignedCover A c := by
      intro A hA
      obtain ⟨C,hC⟩ := hTile A hA
      exact ⟨indicator C,indicator_cover A C hC⟩
    have hne : ∀ A∈D,A.Nonempty := by
      intro A hA
      obtain ⟨c,hc⟩ := htiles A hA
      exact Atlas426.convolution_nonempty A c hc
    obtain ⟨c,hc⟩ := (common_signed_spectrum_iff D hD hne).mpr ⟨htiles,hSpec⟩
    exact ⟨{t | c t=1},fun A hA => Atlas426.convolution_uniqueCover A c (hc A hA)⟩

/-- Full pairwise-to-global theorem for arbitrary (possibly infinite)
families of signed finite integer tiles, with NO size, prime count or
period restriction. Self-pairs ensure each member really tiles. -/
theorem literal_pairwise_global_iff (D : Set (Finset ℤ)) (hD : D.Nonempty) :
    (∀ A∈D,∀ B∈D,∃ C : Set ℤ,Atlas426.UniqueCover A C ∧ Atlas426.UniqueCover B C) ↔
      ∃ C : Set ℤ,∀ A∈D,Atlas426.UniqueCover A C := by
  constructor
  · intro h
    apply (common_literal_spectrum_iff D hD).mpr
    constructor
    · intro A hA
      obtain ⟨C,hC,_⟩ := h A hA A hA
      exact ⟨C,hC⟩
    · intro A hA B hB
      obtain ⟨C,hCA,hCB⟩ := h A hA B hB
      have hcA := indicator_cover A C hCA
      have hcB := indicator_cover B C hCB
      have hnA := Atlas426.convolution_nonempty A (indicator C) hcA
      have hnB := Atlas426.convolution_nonempty B (indicator C) hcB
      exact common_cover_spectrum (normalize A) (normalize B) (indicator C)
        (normalize_zero A hnA) (normalize_zero B hnB)
        ((normalize_cover_iff A hnA (indicator C)).mp hcA)
        ((normalize_cover_iff B hnB (indicator C)).mp hcB)
  · rintro ⟨C,hC⟩ A hA B hB
    exact ⟨C,hC A hA,hC B hB⟩

end Atlas426.Spectral

#print axioms Atlas426.Spectral.common_literal_spectrum_iff
#print axioms Atlas426.Spectral.literal_pairwise_global_iff

namespace Atlas426.Spectral

/-- Same primary spectrum also forces equal sizes for individually tiled
sets, by T1. Useful as a cheap necessary check. -/
theorem spectrum_equal_card (A B : Finset ℕ) (hA0 : 0∈A) (hB0 : 0∈B)
    (c d : ℤ → ℕ) (hA : Cover A c) (hB : Cover B d)
    (hS : Spectrum A=Spectrum B) : A.card=B.card := by
  have ha := normalized_integer_tiling_T1 A c hA0 hA
  have hb := normalized_integer_tiling_T1 B d hB0 hB
  change (mask A).eval 1 = ∏ s ∈ Spectrum A, (cyclotomic s ℤ).eval 1 at ha
  change (mask B).eval 1 = ∏ s ∈ Spectrum B, (cyclotomic s ℤ).eval 1 at hb
  rw [mask_eval_one,hS] at ha
  rw [mask_eval_one] at hb
  exact_mod_cast ha.trans hb.symm

def sampleComplement (t : ℤ) : ℕ :=
  if t%8=0 ∨ t%8=2 then 1 else 0

/-- Two distinct four-point tile geometries sharing one complement;
the primary spectrum equality is derived by the new necessity theorem. -/
theorem sample_same_spectrum :
    Spectrum ({0,1,4,5}:Finset ℕ)=Spectrum ({0,3,4,7}:Finset ℕ) := by
  apply common_cover_spectrum _ _ sampleComplement (by decide) (by decide)
  · intro t
    have h0 : (0:ℕ)∉({1,4,5}:Finset ℕ) := by decide
    have h1 : (1:ℕ)∉({4,5}:Finset ℕ) := by decide
    have h4 : (4:ℕ)∉({5}:Finset ℕ) := by decide
    change (∑ a ∈ ({0,1,4,5}:Finset ℕ),sampleComplement (t-(a:ℤ)))=1
    rw [Finset.sum_insert h0,Finset.sum_insert h1,Finset.sum_insert h4,Finset.sum_singleton]
    unfold sampleComplement
    split <;> split <;> split <;> split <;> omega
  · intro t
    have h0 : (0:ℕ)∉({3,4,7}:Finset ℕ) := by decide
    have h3 : (3:ℕ)∉({4,7}:Finset ℕ) := by decide
    have h4 : (4:ℕ)∉({7}:Finset ℕ) := by decide
    change (∑ a ∈ ({0,3,4,7}:Finset ℕ),sampleComplement (t-(a:ℤ)))=1
    rw [Finset.sum_insert h0,Finset.sum_insert h3,Finset.sum_insert h4,Finset.sum_singleton]
    unfold sampleComplement
    split <;> split <;> split <;> split <;> omega

end Atlas426.Spectral

#print axioms Atlas426.Spectral.spectrum_equal_card
#print axioms Atlas426.Spectral.sample_same_spectrum
