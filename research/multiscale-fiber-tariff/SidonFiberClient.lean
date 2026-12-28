/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.
Actual client of Svyable.FiberTariff, using the exact public erdos-30 #103 source.
-/
import FiberTariff
import SignedLagRigidity
set_option autoImplicit false
set_option warningAsError true
open Finset
open scoped BigOperators
namespace Svyable.SidonFiberClient

open Svyable.FiberTariff SidonLagSplit
abbrev LagRecord := ℤ × Finset ℕ

/-- Actual local Sidon vocabulary from #103, not an assumed multiplicity axiom.
The record set only has to consist of genuine positive lag-triple occurrences. -/
theorem positive_lag_fiber_cap (A : Finset ℤ) (O : Finset LagRecord)
    (hA : Sidon (fun m => m∈A))
    (hO : ∀ o∈O, RealizesFin A o.2 o.1)
    (t : LagRecord) :
    fiberSize O Prod.snd t ≤ 4 := by
  classical
  let F := O.filter fun o => o.2=t.2
  change F.card ≤ 4
  by_cases h : F.card ≤ 1
  · omega
  · obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp (by omega : 1<F.card)
    obtain ⟨huO,huT⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvO,hvT⟩ := Finset.mem_filter.mp hv
    have huR := hO u huO
    have hvR := hO v hvO
    rw [huT] at huR
    rw [hvT] at hvR
    have hne : u.1≠v.1 := fun e => huv (Prod.ext e (huT.trans hvT.symm))
    obtain ⟨Q,c,_,hcard,_,hall,_⟩ := finset_rigidity hA huR hvR hne
    have hF : F.card ≤ (Q.image fun m=>c-m).card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro o ho
        obtain ⟨hoO,hoT⟩ := Finset.mem_filter.mp ho
        have hor := hO o hoO
        rw [hoT] at hor
        exact hall o.1 hor
      · intro a ha b hb he
        exact Prod.ext he ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    exact hF.trans (Finset.card_image_le.trans_eq hcard)

/-- Fully composed donor-inspired tariff on the already certified Sidon geometry. -/
theorem sidon_multiscale_tariff (A : Finset ℤ) (O : Finset LagRecord)
    (hA : Sidon (fun m => m∈A)) (hO : ∀ o∈O, RealizesFin A o.2 o.1)
    (I : Finset ℕ) (S : ℕ→Finset LagRecord) (k w : ℕ→ℕ) (B : ℕ)
    (hS : ∀ i∈I,S i⊆O)
    (hbudget : ∀ D : ℕ,(∑ i∈I,if k i≤D then w i else 0)≤B*D) :
    (∑ i∈I,w i*demand (S i) Prod.snd (k i)) ≤ B*(4*O.card) := by
  apply capped_weighted_surplus Prod.snd I S k w B 4 hS hbudget
  exact fun t _ => positive_lag_fiber_cap A O hA hO t

theorem sidon_threshold_five_zero (A : Finset ℤ) (O S : Finset LagRecord)
    (hA : Sidon (fun m=>m∈A)) (hO : ∀ o∈O,RealizesFin A o.2 o.1)
    (hS : S⊆O) : demand S Prod.snd 5=0 :=
  high_threshold_zero_demand Prod.snd 5 4 hS
    (fun t _=>positive_lag_fiber_cap A O hA hO t) (by decide)

/-- The repeated signature population (singletons do not pay an excess). -/
def repeatedRecords (O : Finset LagRecord) : Finset LagRecord := heavy O Prod.snd 2
def repeatedSignatures (O : Finset LagRecord) : Finset (Finset ℕ) :=
  (repeatedRecords O).image Prod.snd

theorem repeated_signature_quartet (A : Finset ℤ) (O : Finset LagRecord)
    (hA : Sidon (fun m=>m∈A)) (hO : ∀ o∈O,RealizesFin A o.2 o.1)
    {T : Finset ℕ} (hT : T∈repeatedSignatures O) : QuartetTriple A T := by
  classical
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hT
  have hh := (Finset.mem_filter.mp ht).2
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp (by
    change 2 ≤ (O.filter fun o => o.2=t.2).card at hh
    omega : 1 < (O.filter fun o=>o.2=t.2).card)
  obtain ⟨huO,huT⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvO,hvT⟩ := Finset.mem_filter.mp hv
  have huR := hO u huO
  have hvR := hO v hvO
  rw [huT] at huR
  rw [hvT] at hvR
  have hne : u.1 ≠ v.1 := fun e => huv (Prod.ext e (huT.trans hvT.symm))
  obtain ⟨Q,z,hsub,hcard,hsum,_,d,hd,hL⟩ := finset_rigidity hA huR hvR hne
  exact ⟨Q,d,z,hsub,hcard,hd,hsum,hL⟩

theorem repeated_records_le_four (A : Finset ℤ) (O : Finset LagRecord)
    (hA : Sidon (fun m=>m∈A)) (hO : ∀ o∈O,RealizesFin A o.2 o.1) :
    (repeatedRecords O).card ≤ 4*(repeatedSignatures O).card := by
  classical
  unfold repeatedSignatures
  apply Finset.card_le_mul_card_image
  intro b hb
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
  have hsub : ((repeatedRecords O).filter fun o=>o.2=t.2) ⊆
      O.filter fun o=>o.2=t.2 := by
    apply Finset.filter_subset_filter
    exact Finset.filter_subset _ _
  exact (Finset.card_le_card hsub).trans (positive_lag_fiber_cap A O hA hO t)

theorem repeated_signature_pair_budget (A : Finset ℤ) (O : Finset LagRecord)
    (hA : Sidon (fun m=>m∈A)) (hO : ∀ o∈O,RealizesFin A o.2 o.1)
    (V : Finset ℕ) (hV : ∀ o∈O,o.2⊆V) :
    3*(repeatedSignatures O).card ≤ V.card.choose 2 := by
  classical
  let E := repeatedSignatures O
  let P := E.sigma fun T => T.powersetCard 2
  have hcard (T : Finset ℕ) (hT : T∈E) : T.card=3 := by
    obtain ⟨o,ho,rfl⟩ := Finset.mem_image.mp hT
    exact (hO o (Finset.mem_filter.mp ho).1).1
  have hP : P.card=3*E.card := by
    rw [Finset.card_sigma]
    calc
      _ = ∑ T∈E,3 := by
        apply Finset.sum_congr rfl
        intro T hT
        simp [Finset.card_powersetCard,hcard T hT]
      _ = _ := by simp [mul_comm]
  have hinj : P.card ≤ (V.powersetCard 2).card := by
    apply Finset.card_le_card_of_injOn (fun p : (Σ _ : Finset ℕ,Finset ℕ) => p.2)
    · intro p hp
      obtain ⟨hT,hpT⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hp_sub,hp_card⟩ := Finset.mem_powersetCard.mp hpT
      obtain ⟨o,ho,he⟩ := Finset.mem_image.mp hT
      rw [← he] at hp_sub
      exact Finset.mem_powersetCard.mpr ⟨hp_sub.trans (hV o (Finset.mem_filter.mp ho).1),hp_card⟩
    · intro p hp q hq he
      obtain ⟨hp1,hp2⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hq1,hq2⟩ := Finset.mem_sigma.mp hq
      obtain ⟨hps,hpc⟩ := Finset.mem_powersetCard.mp hp2
      obtain ⟨hqs,_⟩ := Finset.mem_powersetCard.mp hq2
      change p.2=q.2 at he
      rw [← he] at hqs
      have hsame := hpair hA (repeated_signature_quartet A O hA hO hp1)
        (repeated_signature_quartet A O hA hO hq1) hpc hps hqs
      exact Sigma.ext hsame (heq_of_eq he)
  rw [Finset.card_powersetCard, hP] at hinj
  exact hinj

theorem sidon_sparse_collision_energy (A : Finset ℤ) (O : Finset LagRecord)
    (hA : Sidon (fun m=>m∈A)) (hO : ∀ o∈O,RealizesFin A o.2 o.1)
    (V : Finset ℕ) (hV : ∀ o∈O,o.2⊆V) :
    (∑ t∈O,fiberSize O Prod.snd t) ≤ O.card+4*V.card.choose 2 := by
  classical
  have h1 : (∑ t∈O,fiberSize O Prod.snd t) ≤
      O.card+3*(repeatedRecords O).card := by
    calc
      _ ≤ ∑ t∈O,(1+if 2≤fiberSize O Prod.snd t then 3 else 0) := by
        apply Finset.sum_le_sum
        intro t _
        have h := positive_lag_fiber_cap A O hA hO t
        split <;> omega
      _ = _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter]
        simp [repeatedRecords,heavy,mul_comm]
  have h2 := repeated_records_le_four A O hA hO
  have h3 := repeated_signature_pair_budget A O hA hO V hV
  omega

/-- Compress all exceptional lag fibers into one pair budget across all scales.
Together with the uniform cap bound, take the smaller certified tariff. -/
theorem sidon_pair_multiscale_tariff (A : Finset ℤ) (O : Finset LagRecord)
    (hA : Sidon (fun m=>m∈A)) (hO : ∀ o∈O,RealizesFin A o.2 o.1)
    (V : Finset ℕ) (hV : ∀ o∈O,o.2⊆V)
    (I : Finset ℕ) (S : ℕ→Finset LagRecord) (k w : ℕ→ℕ) (B : ℕ)
    (hS : ∀ i∈I,S i⊆O)
    (hbudget : ∀ D : ℕ,(∑ i∈I,if k i≤D then w i else 0)≤B*D) :
    (∑ i∈I,w i*demand (S i) Prod.snd (k i)) ≤
      min (B*(4*O.card)) (B*(O.card+4*V.card.choose 2)) := by
  apply le_min
  · exact sidon_multiscale_tariff A O hA hO I S k w B hS hbudget
  · exact (weighted_scale_surplus Prod.snd I S k w B hS hbudget).trans
      (Nat.mul_le_mul_left B (sidon_sparse_collision_energy A O hA hO V hV))

end Svyable.SidonFiberClient
#print axioms Svyable.SidonFiberClient.positive_lag_fiber_cap
#print axioms Svyable.SidonFiberClient.sidon_multiscale_tariff
#print axioms Svyable.SidonFiberClient.sidon_threshold_five_zero

#print axioms Svyable.SidonFiberClient.repeated_signature_quartet
#print axioms Svyable.SidonFiberClient.repeated_records_le_four
#print axioms Svyable.SidonFiberClient.repeated_signature_pair_budget
#print axioms Svyable.SidonFiberClient.sidon_sparse_collision_energy
#print axioms Svyable.SidonFiberClient.sidon_pair_multiscale_tariff
