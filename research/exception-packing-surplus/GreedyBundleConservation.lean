module
public import FirstEntryAntichain
public import ProblemSpec

@[expose] public section
open scoped BigOperators
open Finset Erdos460 FirstEntryAntichain

namespace GreedyBundleConservation

/-- The first positive owner of a rejected mark. The zero anchor has priority
when present; no earlier accepted positive offset shares a prime. -/
def FirstOwner (z : Bool) (n : ℕ) (A : Finset ℕ) (d b : ℕ) : Prop :=
  0 < b ∧ b < d ∧ d < n ∧ n-b ∈ A ∧ ¬ Nat.Coprime (n-d) (n-b) ∧
    (z = true → Nat.Coprime (n-d) n) ∧
    ∀ e, 0 < e → e < b → n-e ∈ A → Nat.Coprime (n-d) (n-e)

private theorem coprime_gap_one {x y : ℕ} (h : y = x + 1) : Nat.Coprime x y := by
  by_contra hc
  obtain ⟨p,hp,hx,hy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hdiv := Nat.dvd_sub hy hx
  rw [show y-x=1 by omega] at hdiv
  exact hp.not_dvd_one hdiv

private theorem first_selected {z : Bool} {n : ℕ} {A : Finset ℕ}
    (hG : Greedy z n A) (hn : 1 < n) : n-1 ∈ A := by
  apply (ProblemSpec.offset_selected_iff hG (by omega) hn).2
  refine ⟨fun _ => coprime_gap_one (by omega), ?_⟩
  intro e he hlt _
  omega

private theorem second_selected_free {n : ℕ} {A : Finset ℕ}
    (hG : Greedy false n A) (hn : 2 < n) : n-2 ∈ A := by
  apply (ProblemSpec.offset_selected_iff hG (by omega) hn).2
  refine ⟨by simp, ?_⟩
  intro e he hlt _
  have heq : e=1 := by omega
  subst e
  exact coprime_gap_one (by omega)

private theorem rough_not_two {n b : ℕ} (hb : 2 ≤ b) (hr : Rough (n-b) b) :
    ¬ 2 ∣ n-b := by
  intro h
  rcases hr with h1 | hp
  · rw [h1] at h
    norm_num at h
  · exact (not_lt_of_ge hb) (hp 2 Nat.prime_two h)

/-- With a rough positive first-owner b≥2, the target translate must be odd:
2 was already spent at zero, one, or two in the actual greedy scan. -/
theorem first_owner_odd {z : Bool} {n d b : ℕ} {A : Finset ℕ}
    (hG : Greedy z n A) (hb : 2 ≤ b) (hr : Rough (n-b) b)
    (ho : FirstOwner z n A d b) : ¬ 2 ∣ n-d := by
  rcases ho with ⟨hbp,hbd,hdn,hsel,hcop,hanchor,hearlier⟩
  intro ht
  have hb2 := rough_not_two hb hr
  have hna : 1 < n := by omega
  by_cases hn2 : 2 ∣ n
  · cases z
    · have hb' : 2 < b := by
        by_contra hnot
        have he : b=2 := by omega
        subst b
        exact hb2 (by omega)
      have hc := hearlier 2 (by omega) hb' (second_selected_free hG (by omega))
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨2,Nat.prime_two,ht,by omega⟩) hc
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,ht,hn2⟩) (hanchor rfl)
  · have hc := hearlier 1 (by omega) (by omega) (first_selected hG hna)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,ht,by omega⟩) hc

/-- Every genuine near first-owner gap at most 4b is exactly twice a distinct
prime factor of the rough owner's translate. In particular it exceeds 2b. -/
theorem near_gap_twice_prime {z : Bool} {n d b : ℕ} {A : Finset ℕ}
    (hG : Greedy z n A) (hb : 2 ≤ b) (hr : Rough (n-b) b)
    (ho : FirstOwner z n A d b) (hd : d ≤ 5*b) :
    ∃ p : ℕ, p.Prime ∧ b<p ∧ p≤2*b ∧ p ∣ n-b ∧ d=b+2*p := by
  have htarget := first_owner_odd hG hb hr ho
  have hroot := rough_not_two hb hr
  rcases ho with ⟨hbp,hbd,hdn,hsel,hcop,hanchor,hearlier⟩
  obtain ⟨p,hp,hpd,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
  have hbp' : b<p := by
    rcases hr with h1 | hpr
    · rw [h1] at hpb
      exact (hp.not_dvd_one hpb).elim
    · exact hpr p hp hpb
  have hpodd : ¬ 2 ∣ p := by
    intro h
    have he := (hp.dvd_iff_eq Nat.prime_two.ne_one).mp h
    omega
  have hgap : p ∣ d-b := by
    have hh := Nat.dvd_sub hpb hpd
    rwa [show (n-b)-(n-d)=d-b by omega] at hh
  obtain ⟨k,hk⟩ := hgap
  have hkpos : 0<k := by
    by_contra hn
    have hz : k=0 := by omega
    simp [hz] at hk
    omega
  have hklt : k<4 := by
    by_contra hn
    have hh : p*4 ≤ p*k := Nat.mul_le_mul_left p (by omega)
    omega
  have hpmod : p%2=1 := by omega
  have hmod : (p*k)%2=0 := by rw [← hk]; omega
  rw [Nat.mul_mod, hpmod, one_mul, Nat.mod_mod] at hmod
  have hk2 : k=2 := by omega
  subst k
  exact ⟨p,hp,hbp',by omega,hpb,by omega⟩

/-- No near first-entry charge survives through 3b. -/
theorem no_first_owner_through_three {z : Bool} {n d b : ℕ} {A : Finset ℕ}
    (hG : Greedy z n A) (hb : 2 ≤ b) (hr : Rough (n-b) b)
    (hd : d ≤ 3*b) : ¬ FirstOwner z n A d b := by
  intro ho
  obtain ⟨p,_,hbp,_,_,he⟩ := near_gap_twice_prime hG hb hr ho (by omega)
  omega

/-- Only near prime factors of the actual rough owner can supply these targets. -/
def nearLabels (n b : ℕ) : Finset ℕ :=
  (n-b).primeFactors.filter fun p => b<p ∧ p≤2*b

theorem nearLabels_card_le_three {n b : ℕ} (hbn : b<n)
    (hheight : n-b < (b+1)^4) : (nearLabels n b).card ≤ 3 := by
  have hp : (∏ p ∈ nearLabels n b, p) ∣ n-b :=
    dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
      (Nat.prod_primeFactors_dvd _)
  have hlo : (b+1)^(nearLabels n b).card ≤ ∏ p ∈ nearLabels n b, p := by
    simpa only [Finset.prod_const] using
      (Finset.prod_le_prod' (s := nearLabels n b) (f := fun _ => b+1)
        (g := id) (fun p hp => by
          have hh := (Finset.mem_filter.mp hp).2.1
          omega))
  by_contra hn
  have hc : 4 ≤ (nearLabels n b).card := by omega
  have hh := Nat.pow_le_pow_right (by omega : 0<b+1) hc
  exact (not_le_of_gt hheight) (hh.trans (hlo.trans (Nat.le_of_dvd (by omega) hp)))

/-- Disjoint true first-entry targets in (b,5b] with at most three near labels
cannot spend more reciprocal mass than the owner's own reciprocal. -/
theorem near_bundle_le {z : Bool} {n b : ℕ} {A D : Finset ℕ}
    (hG : Greedy z n A) (hb : 2 ≤ b) (hr : Rough (n-b) b)
    (hD : ∀ d ∈ D, FirstOwner z n A d b ∧ d≤5*b)
    (hcard : (nearLabels n b).card ≤ 3) :
    (∑ d ∈ D, (1:ℝ)/d) ≤ 1/(b:ℝ) := by
  have hlabel (d : ℕ) (hd : d ∈ D) :
      (d-b)/2 ∈ nearLabels n b ∧ d=b+2*((d-b)/2) := by
    obtain ⟨p,hp,hbp,hp2,hpd,he⟩ := near_gap_twice_prime hG hb hr
      (hD d hd).1 (hD d hd).2
    have hbn : b<n := by have := (hD d hd).1; unfold FirstOwner at this; omega
    have hg : (d-b)/2=p := by omega
    rw [hg]
    exact ⟨Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpd,by omega⟩,hbp,hp2⟩,he⟩
  have hc : D.card ≤ (nearLabels n b).card :=
    Finset.card_le_card_of_injOn (fun d => (d-b)/2)
      (fun d hd => (hlabel d hd).1)
      (fun x hx y hy he => by have h1 := (hlabel x hx).2; have h2 := (hlabel y hy).2; omega)
  have hbc : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0<b)
  have hpoint (d : ℕ) (hd : d∈D) : (1:ℝ)/d ≤ 1/(3*(b:ℝ)) := by
    have hdn : 3*b < d := by
      by_contra hn
      exact no_first_owner_through_three hG hb hr (by omega) (hD d hd).1
    have hdr : (3:ℝ)*b ≤ d := by exact_mod_cast hdn.le
    exact one_div_le_one_div_of_le (by positivity) hdr
  calc
    _ ≤ ∑ _ ∈ D, (1:ℝ)/(3*(b:ℝ)) := Finset.sum_le_sum hpoint
    _ = (D.card:ℝ)*(1/(3*(b:ℝ))) := by simp
    _ ≤ 3*(1/(3*(b:ℝ))) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hc.trans hcard) (by positivity)
    _ = _ := by field_simp

/-- The first-entry certificate implies actual greedy rejection. -/
theorem first_owner_rejected {z : Bool} {n d b : ℕ} {A : Finset ℕ}
    (hG : Greedy z n A) (ho : FirstOwner z n A d b) : n-d ∉ A := by
  rcases ho with ⟨hbp,hbd,hdn,hsel,hcop,_,_⟩
  intro hmem
  exact hcop ((ProblemSpec.offset_selected_iff hG (by omega) hdn).1 hmem).2 b hbp hbd hsel

/-- Explicit four-label obstruction: no enumeration of the huge greedy set
is required. All earlier offsets, including the anchor, are coprime to each
target. The owner is forced rough, so the certificate works for both conventions. -/
theorem actual_four_label_overload (z : Bool) (A : Finset ℕ)
    (hG : Greedy z 19825869467 A) :
    Rough (19825869467-34) 34 ∧
    (∀ d ∈ ({108,120,156,168} : Finset ℕ),
      FirstOwner z 19825869467 A d 34 ∧ 19825869467-d ∉ A ∧ d≤5*34) ∧
    (1:ℝ)/34 < ∑ d ∈ ({108,120,156,168} : Finset ℕ), (1:ℝ)/d := by
  have hrough : Rough (19825869467-34) 34 := by
    right
    intro p hp hdiv
    by_contra hn
    have hp35 : p < 35 := by omega
    have hc := (by decide : ∀ k : Fin 35, 2≤k.val →
      Nat.Coprime (19825869467-34) k.val) ⟨p,hp35⟩ hp.two_le
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hdiv,dvd_refl p⟩) hc
  have hsel : 19825869467-34 ∈ A := by
    apply rough_forced hG
    unfold roughSet
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Ico.mpr (by norm_num), by norm_num only [Nat.reduceSub]; exact hrough⟩
  have hC : ∀ d ∈ ({108,120,156,168} : Finset ℕ), FirstOwner z 19825869467 A d 34 := by
    intro d hd
    have hfinite : ∀ d : Fin 169, d.val ∈ ({108,120,156,168}:Finset ℕ) →
        ¬ Nat.Coprime (19825869467-d.val) (19825869467-34) ∧
        ∀ e : Fin 34, Nat.Coprime (19825869467-d.val) (19825869467-e.val) := by decide
    have hdb : d<169 := by simp at hd; omega
    have hh := hfinite ⟨d,hdb⟩ hd
    have hdd : 34<d := by simp at hd; omega
    refine ⟨by decide,hdd,by omega,hsel,hh.1,fun _ => hh.2 ⟨0,by decide⟩,?_⟩
    intro e he heb _
    exact hh.2 ⟨e,heb⟩
  refine ⟨hrough, ?_, ?_⟩
  · intro d hd
    exact ⟨hC d hd,first_owner_rejected hG (hC d hd),by simp at hd; omega⟩
  · norm_num [Finset.sum_insert]

end GreedyBundleConservation

#print axioms GreedyBundleConservation.first_owner_odd
#print axioms GreedyBundleConservation.near_gap_twice_prime
#print axioms GreedyBundleConservation.no_first_owner_through_three
#print axioms GreedyBundleConservation.nearLabels_card_le_three
#print axioms GreedyBundleConservation.near_bundle_le
#print axioms GreedyBundleConservation.first_owner_rejected
#print axioms GreedyBundleConservation.actual_four_label_overload
