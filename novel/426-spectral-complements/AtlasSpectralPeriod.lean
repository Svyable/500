import CMCharacterizationSufficiency
import Mathlib.Algebra.GCDMonoid.Finset
import AtlasSpectral

open scoped BigOperators
open Polynomial CMCharacterization CanonicalMaskPolynomial

noncomputable section
namespace Atlas426.Spectral

/-- The spectral LCM, with value one when the spectrum is empty. -/
def optimalPeriod (A : Finset ℕ) : ℕ := (Spectrum A).lcm id

def signedOptimalPeriod (A : Finset ℤ) : ℕ := optimalPeriod (normalize A)

theorem optimalPeriod_pos (A : Finset ℕ) (hA : A.Nonempty) :
    0 < optimalPeriod A := by
  apply Nat.pos_of_ne_zero
  unfold optimalPeriod
  apply Finset.lcm_ne_zero_iff.mpr
  intro s hs
  obtain ⟨⟨q,k,hq,hk,rfl⟩,_⟩ :=
    (mem_primaryDivisors_iff _ (mask_ne_zero A hA) s).mp hs
  exact pow_ne_zero _ hq.ne_zero

theorem spectral_order_dvd_optimal (A : Finset ℕ) {s : ℕ}
    (hs : s ∈ Spectrum A) : s ∣ optimalPeriod A :=
  Finset.dvd_lcm (f := id) hs

theorem optimalPeriod_dvd_iff (A : Finset ℕ) (N : ℕ) :
    optimalPeriod A ∣ N ↔ ∀ s ∈ Spectrum A, s ∣ N :=
  Finset.lcm_dvd_iff

/-- Primary orders divide any period exceeding the support. -/
theorem primary_dvd_large_period (A : Finset ℕ) (hA : A.Nonempty)
    (c : ℤ → ℕ) (ht : Cover A c) (N : ℕ) [NeZero N]
    (hp : Function.Periodic c (N:ℤ)) (hb : ∀ a ∈ A, a < N)
    {s : ℕ} (hs : s∈Spectrum A) : s∣N := by
  let U : AddMonoidAlgebra ℤ (ZMod N) := IntegerCyclicReduction.tileMask A
  let V : AddMonoidAlgebra ℤ (ZMod N) := IntegerCyclicReduction.complementMask c
  have htile : U * V = StripeCollapse.constantMask 1 :=
    IntegerCyclicReduction.cyclic_convolution_of_periodic_tiling A c hp ht
  have hpoly : maskPolynomial U = mask A :=
    IntegerCyclicReduction.tileMask_polynomial A hb
  obtain ⟨⟨q,k,hq,hk,rfl⟩,hd⟩ :=
    (mem_primaryDivisors_iff _ (mask_ne_zero A hA) s).mp hs
  rw [← hpoly] at hd
  exact PrimaryAllocation.primary_divisor_within_period_pos U V htile hq hk hd

/-- Primary orders divide EVERY positive period, even if the period is
smaller than the diameter. Inflate by two consecutive multipliers,
then subtract their divisibility certificates. -/
theorem primary_dvd_period (A : Finset ℕ) (hA : A.Nonempty)
    (c : ℤ → ℕ) (ht : Cover A c) (N : ℕ) (hN : 0<N)
    (hp : Function.Periodic c (N:ℤ)) {s : ℕ} (hs : s∈Spectrum A) :
    s∣N := by
  let L := A.max' hA
  have hlarge (m : ℕ) (hm : L<m) : s∣m*N := by
    have hpos : 0<m*N := Nat.mul_pos (by omega) hN
    letI : NeZero (m*N) := ⟨hpos.ne'⟩
    have hper : Function.Periodic c ((m*N:ℕ):ℤ) := by
      simpa only [Nat.cast_mul] using hp.nat_mul m
    have hbound : ∀ a∈A,a<m*N := by
      intro a ha
      have haL : a≤L := Finset.le_max' A a ha
      have hle : m≤m*N := by
        simpa using Nat.mul_le_mul_left m (show 1≤N by omega)
      omega
    exact primary_dvd_large_period A hA c ht (m*N) hper hbound hs
  have h1 := hlarge (L+1) (by omega)
  have h2 := hlarge (L+2) (by omega)
  have h := Nat.dvd_sub h2 h1
  have he : (L+2)*N-(L+1)*N=N := by
    rw [show L+2=(L+1)+1 by omega,Nat.add_mul,one_mul]
    omega
  rwa [he] at h

theorem every_period_multiple (A : Finset ℕ) (hA : A.Nonempty)
    (c : ℤ → ℕ) (ht : Cover A c) (N : ℕ) (hN : 0<N)
    (hp : Function.Periodic c (N:ℤ)) :
    optimalPeriod A∣N :=
  (optimalPeriod_dvd_iff A N).mpr
    (fun s hs => primary_dvd_period A hA c ht N hN hp hs)

theorem cyclic_complement_periodic (N : ℕ) [NeZero N]
    (B : AddMonoidAlgebra ℤ (ZMod N)) :
    Function.Periodic (integerComplementOfMask B) (N:ℤ) := by
  intro t
  simp [integerComplementOfMask]

/-- Any positive multiple of the spectral LCM is attainable by a
canonical periodic complement. This gives the exact period set. -/
theorem normalized_period_iff (A : Finset ℕ) (hzero : 0∈A)
    (c : ℤ → ℕ) (ht : Cover A c) (N : ℕ) (hN : 0<N) :
    (∃ d : ℤ → ℕ, Cover A d ∧ Function.Periodic d (N:ℤ)) ↔
    optimalPeriod A∣N := by
  constructor
  · rintro ⟨d,hd,hper⟩
    exact every_period_multiple A ⟨0,hzero⟩ d hd N hN hper
  · intro h
    letI : NeZero N := ⟨hN.ne'⟩
    let B : AddMonoidAlgebra ℤ (ZMod N) := standardComplement (mask A)
    have hT1 := normalized_integer_tiling_T1 A c hzero ht
    have hT2 : T2 (mask A) := IntegerT2Completion.normalized_integer_tiling_T2 A c hzero ht
    exact ⟨integerComplementOfMask B,
      cover_standard_at_period A ⟨0,hzero⟩ N ((optimalPeriod_dvd_iff A N).mp h) hT1 hT2,
      cyclic_complement_periodic N B⟩

/-- A shared spectrum gives the same explicit complement at ANY permitted
period, not just at the product of its primary orders. -/
theorem common_cover_at_period (D : Set (Finset ℕ)) (B : Finset ℕ) (hB : B∈D)
    (hzero : ∀ A∈D,0∈A)
    (htiles : ∀ A∈D,∃ c : ℤ → ℕ,Cover A c)
    (hspec : ∀ A∈D,Spectrum A=Spectrum B)
    (N : ℕ) (hN : 0<N) (hdvd : optimalPeriod B∣N) :
    ∃ c : ℤ → ℕ,Function.Periodic c (N:ℤ) ∧ ∀ A∈D,Cover A c := by
  letI : NeZero N := ⟨hN.ne'⟩
  let V : AddMonoidAlgebra ℤ (ZMod N) := standardComplement (mask B)
  refine ⟨integerComplementOfMask V,cyclic_complement_periodic N V,?_⟩
  intro A hA
  obtain ⟨c,hc⟩ := htiles A hA
  have hs := hspec A hA
  have hT1 := normalized_integer_tiling_T1 A c (hzero A hA) hc
  have hT2 : T2 (mask A) := IntegerT2Completion.normalized_integer_tiling_T2 A c (hzero A hA) hc
  have hdiv : ∀ s∈Spectrum A,s∣N := by
    intro s hsA
    rw [hs] at hsA
    exact ((optimalPeriod_dvd_iff B N).mp hdvd) s hsA
  change Cover A (integerComplementOfMask (standardComplement (N:=N) (mask B)))
  rw [← same_standard_complement A B ⟨0,hzero A hA⟩ ⟨0,hzero B hB⟩ hs N]
  exact cover_standard_at_period A ⟨0,hzero A hA⟩ N hdiv hT1 hT2

def SetPeriod (C : Set ℤ) (N : ℕ) : Prop :=
  ∀ t : ℤ, t+(N:ℤ)∈C ↔ t∈C

theorem indicator_periodic (C : Set ℤ) (N : ℕ) (h : SetPeriod C N) :
    Function.Periodic (indicator C) (N:ℤ) := by
  classical
  intro t
  unfold indicator
  by_cases ht : t∈C
  · have ht' := (h t).mpr ht
    simp [ht,ht']
  · have ht' : t+(N:ℤ)∉C := fun hh => ht ((h t).mp hh)
    simp [ht,ht']

theorem support_periodic (c : ℤ → ℕ) (N : ℕ)
    (h : Function.Periodic c (N:ℤ)) : SetPeriod {t | c t=1} N := by
  intro t
  change c (t+(N:ℤ))=1 ↔ c t=1
  rw [h t]

/-- Full literal common-period classification, with an anchor instead of
a finiteness bound on the family. All possible positive periods are
exactly the multiples of the common primary LCM. -/
theorem literal_common_period_iff (D : Set (Finset ℤ)) (B : Finset ℤ) (hB : B∈D)
    (N : ℕ) (hN : 0<N) :
    (∃ C : Set ℤ,SetPeriod C N ∧ ∀ A∈D,Atlas426.UniqueCover A C) ↔
      ((∀ A∈D,∃ C : Set ℤ,Atlas426.UniqueCover A C) ∧
       (∀ A∈D,SignedSpectrum A=SignedSpectrum B) ∧ signedOptimalPeriod B∣N) := by
  constructor
  · rintro ⟨C,hper,hC⟩
    have hf := (common_literal_spectrum_iff D ⟨B,hB⟩).mp
      ⟨C,hC⟩
    refine ⟨hf.1,fun A hA => hf.2 A hA B hB,?_⟩
    have hcov := indicator_cover B C (hC B hB)
    have hne := Atlas426.convolution_nonempty B (indicator C) hcov
    have hnorm := (normalize_cover_iff B hne (indicator C)).mp hcov
    exact every_period_multiple (normalize B) ⟨0,normalize_zero B hne⟩
      (indicator C) hnorm N hN (indicator_periodic C N hper)
  · rintro ⟨htile,hspec,hdvd⟩
    have hne : ∀ A∈D,A.Nonempty := by
      intro A hA
      obtain ⟨C,hC⟩ := htile A hA
      exact Atlas426.convolution_nonempty A (indicator C) (indicator_cover A C hC)
    let E : Set (Finset ℕ) := normalize '' D
    have hEB : normalize B∈E := ⟨B,hB,rfl⟩
    have hz : ∀ U∈E,0∈U := by
      rintro U ⟨A,hA,rfl⟩
      exact normalize_zero A (hne A hA)
    have ht : ∀ U∈E,∃ c : ℤ → ℕ,Cover U c := by
      rintro U ⟨A,hA,rfl⟩
      obtain ⟨C,hC⟩ := htile A hA
      exact ⟨indicator C,(normalize_cover_iff A (hne A hA) (indicator C)).mp
        (indicator_cover A C hC)⟩
    have hs : ∀ U∈E,Spectrum U=Spectrum (normalize B) := by
      rintro U ⟨A,hA,rfl⟩
      exact hspec A hA
    obtain ⟨c,hper,hc⟩ := common_cover_at_period E (normalize B) hEB hz ht hs N hN hdvd
    refine ⟨{t | c t=1},support_periodic c N hper,?_⟩
    intro A hA
    exact Atlas426.convolution_uniqueCover A c
      ((normalize_cover_iff A (hne A hA) c).mpr (hc (normalize A) ⟨A,hA,rfl⟩))

/-- Minimum-period existence and sharp lower bound in one literal endpoint. -/
theorem literal_common_optimal_period (D : Set (Finset ℤ)) (B : Finset ℤ) (hB : B∈D)
    (hcommon : ∃ C : Set ℤ,∀ A∈D,Atlas426.UniqueCover A C) :
    0<signedOptimalPeriod B ∧
    (∃ C : Set ℤ,SetPeriod C (signedOptimalPeriod B) ∧
      ∀ A∈D,Atlas426.UniqueCover A C) ∧
    (∀ N : ℕ,0<N → (∃ C : Set ℤ,SetPeriod C N ∧ ∀ A∈D,Atlas426.UniqueCover A C) →
      signedOptimalPeriod B∣N) := by
  obtain ⟨C,hC⟩ := hcommon
  have hne := Atlas426.convolution_nonempty B (indicator C) (indicator_cover B C (hC B hB))
  have hpos : 0<signedOptimalPeriod B :=
    optimalPeriod_pos (normalize B) ⟨0,normalize_zero B hne⟩
  have hf := (common_literal_spectrum_iff D ⟨B,hB⟩).mp ⟨C,hC⟩
  refine ⟨hpos,?_,?_⟩
  · exact (literal_common_period_iff D B hB _ hpos).mpr
      ⟨hf.1,fun A hA => hf.2 A hA B hB,dvd_refl _⟩
  · intro N hN hP
    exact ((literal_common_period_iff D B hB N hN).mp hP).2.2

end Atlas426.Spectral

#print axioms Atlas426.Spectral.optimalPeriod_pos
#print axioms Atlas426.Spectral.spectral_order_dvd_optimal
#print axioms Atlas426.Spectral.optimalPeriod_dvd_iff
#print axioms Atlas426.Spectral.primary_dvd_large_period
#print axioms Atlas426.Spectral.primary_dvd_period
#print axioms Atlas426.Spectral.every_period_multiple
#print axioms Atlas426.Spectral.cyclic_complement_periodic
#print axioms Atlas426.Spectral.normalized_period_iff
#print axioms Atlas426.Spectral.common_cover_at_period
#print axioms Atlas426.Spectral.indicator_periodic
#print axioms Atlas426.Spectral.support_periodic
#print axioms Atlas426.Spectral.literal_common_period_iff
#print axioms Atlas426.Spectral.literal_common_optimal_period
