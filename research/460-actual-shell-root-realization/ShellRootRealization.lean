/- Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib
@[expose] public section

/-!
# Sharp realization of actual shell blockers

The forward path ledger is credited to Svyable/erdos-460 #343.
The result here is its converse under a complete small-prime divisibility shadow.
The `Rough` predicate is the negation of the Formal Conjectures `Erdos460.Proper` predicate.
-/

open Finset
open scoped BigOperators

namespace FCReference.Erdos460

def shellPrimes (X : ℕ) : Finset ℕ :=
  (Finset.Ico (X+1) (2*X)).filter Nat.Prime

def ShellRough (n d : ℕ) : Prop :=
  d < n ∧ ∀ p, p.Prime → p ≤ d → ¬ p ∣ n-d

noncomputable def previous (P : Finset ℕ) (d : ℕ) : ℕ :=
  if h : (P.filter (· < d)).Nonempty then (P.filter (· < d)).max' h else 0

theorem previous_spec (P : Finset ℕ) (d : ℕ)
    (h : (P.filter (· < d)).Nonempty) :
    previous P d ∈ P ∧ previous P d < d ∧
      ∀ q ∈ P, q < d → q ≤ previous P d := by
  classical
  rw [previous, dite_eq_left h]
  have hm := Finset.mem_filter.mp (Finset.max'_mem _ h)
  exact ⟨hm.1, hm.2, fun q hq hqd =>
    Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hq,hqd⟩)⟩

theorem previous_inj (P : Finset ℕ) {a b : ℕ}
    (ha : a ∈ P) (hb : b ∈ P)
    (hA : (P.filter (· < a)).Nonempty)
    (hB : (P.filter (· < b)).Nonempty)
    (he : previous P a = previous P b) : a = b := by
  obtain ⟨_, ha', hmaxA⟩ := previous_spec P a hA
  obtain ⟨_, hb', hmaxB⟩ := previous_spec P b hB
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have := hmaxB a ha h
    omega
  · have := hmaxA b hb h
    omega

noncomputable def blockerResidue (P R : Finset ℕ) (q : ℕ) : ℕ := by
  classical
  exact if q ∈ P then
    if h : ∃ d ∈ P, d ∉ R ∧ previous P d = q then Classical.choose h - q
    else 1
  else 0

theorem root_realization (X B : ℕ) (hX : 3 ≤ X) (P R : Finset ℕ)
    (hP : P ⊆ shellPrimes X) (hNP : P.Nonempty)
    (hR : R ⊆ P) (hmin : P.min' hNP ∈ R) :
    ∃ n, max B (2*X) < n ∧
      (∀ p, p.Prime → p < 2*X → (p ∣ n ↔ p ∉ P)) ∧
      (∀ d, X ≤ d → d < 2*X → (ShellRough n d ↔ d ∈ R)) ∧
      (∀ d ∈ P, d ∉ R → ∃ q ∈ P, q < d ∧
        ∀ p, p.Prime → p ≤ d → (p ∣ n-d ↔ p = q)) := by
  classical
  have hpdata : ∀ p ∈ P, X < p ∧ p < 2*X ∧ p.Prime := by
    intro p hp
    have h := Finset.mem_filter.mp (hP hp)
    have h' := Finset.mem_Ico.mp h.1
    exact ⟨by omega, h'.2, h.2⟩
  have hprev : ∀ d ∈ P, d ∉ R → (P.filter (· < d)).Nonempty := by
    intro d hd hdr
    have h1 := Finset.min'_le P d hd
    have h2 : P.min' hNP ≠ d := by
      intro he
      exact hdr (he ▸ hmin)
    exact ⟨P.min' hNP, Finset.mem_filter.mpr
      ⟨Finset.min'_mem P hNP, by omega⟩⟩
  have hres : ∀ q ∈ P, 0 < blockerResidue P R q ∧ blockerResidue P R q < q := by
    intro q hq
    rw [blockerResidue, ite_eq_left hq]
    split
    · rename_i h
      have hh := Classical.choose_spec h
      obtain ⟨_, hlt, _⟩ := previous_spec P (Classical.choose h) (hprev _ hh.1 hh.2.1)
      have h1 := hpdata q hq
      have h2 := hpdata _ hh.1
      omega
    · have h := hpdata q hq
      omega
  let T := (Finset.range (2*X)).filter Nat.Prime
  have hT : ∀ q ∈ T, q < 2*X ∧ q.Prime := by
    intro q hq
    simpa [T] using hq
  have hnz : ∀ q ∈ T, q ≠ 0 := fun q hq => (hT q hq).2.ne_zero
  have hco : Set.Pairwise (↑T : Set ℕ) (fun p q => Nat.Coprime p q) := by
    intro p hp q hq hne
    rw [(hT p hp).2.coprime_iff_not_dvd]
    intro hd
    have he := (hT q hq).2.eq_one_or_self_of_dvd p hd
    rcases he with h | h
    · have h2 := (hT p hp).2.two_le
      omega
    · exact hne h
  let k := Nat.chineseRemainderOfFinset (blockerResidue P R) id T hnz hco
  let M := ∏ q ∈ T, q
  have hm : 0 < M := by
    dsimp [M]
    exact Finset.prod_pos fun q hq => (hT q hq).2.pos
  let n := (k : ℕ) + M * (max B (2*X)+1)
  have hbig : max B (2*X) < n := by
    have hh := Nat.mul_le_mul_right (max B (2*X)+1) (show 1 ≤ M by omega)
    simp only [one_mul] at hh
    dsimp [n]
    omega
  have hnq : ∀ q ∈ T, n ≡ blockerResidue P R q [MOD q] := by
    intro q hq
    have hM : q ∣ M := Finset.dvd_prod_of_mem (fun i : ℕ => i) hq
    have hh : n ≡ (k : ℕ) [MOD q] := by
      dsimp [n]
      rw [Nat.add_modEq_left_iff]
      exact dvd_mul_of_dvd_left hM _
    exact hh.trans (k.property q hq)
  have hmask : ∀ q, q.Prime → q < 2*X → (q ∣ n ↔ q ∉ P) := by
    intro q hq hq'
    have he := hnq q (by simp [T,hq,hq'])
    have he' : n % q = blockerResidue P R q % q := he
    by_cases hmem : q ∈ P
    · obtain ⟨hpos,hlt⟩ := hres q hmem
      rw [Nat.mod_eq_of_lt hlt] at he'
      constructor
      · intro h
        have hz := Nat.dvd_iff_mod_eq_zero.mp h
        omega
      · intro h
        exact False.elim (h hmem)
    · have hr : blockerResidue P R q = 0 := by simp [blockerResidue,hmem]
      rw [hr, Nat.zero_mod] at he'
      simp [hmem,Nat.dvd_iff_mod_eq_zero,he']
  have hmod : ∀ d p, d < 2*X → p.Prime → p ≤ d →
      (p ∣ n-d ↔ d % p = blockerResidue P R p % p) := by
    intro d p hd hp hpd
    have hn' : d ≤ n := by omega
    have he := hnq p (by simp [T,hp,show p < 2*X by omega])
    have he' : n % p = blockerResidue P R p % p := he
    rw [← Nat.modEq_iff_dvd' hn']
    change d % p = n % p ↔ _
    rw [he']
  have hblock : ∀ d ∈ P, ∀ p, p.Prime → p ≤ d → p ∣ n-d →
      d ∉ R ∧ previous P d = p := by
    intro d hd p hp hpd hdiv
    have hddata := hpdata d hd
    have hp' : p < 2*X := by omega
    have hpP : p ∈ P := by
      by_contra hh
      have hpn := (hmask p hp hp').mpr hh
      have h_d := Nat.dvd_sub hpn hdiv
      have he : n - (n-d) = d := by omega
      rw [he] at h_d
      have hpd' := hddata.2.2.eq_one_or_self_of_dvd p h_d
      rcases hpd' with h | h
      · have hp2 := hp.two_le
        omega
      · exact hh (by simpa [h] using hd)
    have hpdata' := hpdata p hpP
    have hr := hres p hpP
    have hm' := (hmod d p hddata.2.1 hp hpd).mp hdiv
    rw [Nat.mod_eq_of_lt hr.2] at hm'
    have hpdlt : p < d := by
      by_contra h
      have he : p = d := by omega
      subst p
      rw [Nat.mod_self] at hm'
      omega
    have hdlt : d < 2*p := by omega
    have hm'' : d % p = d-p := by
      have he : d = (d-p)+p := by omega
      conv_lhs => rw [he, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hm''] at hm'
    rw [blockerResidue, ite_eq_left hpP] at hm'
    split at hm'
    · rename_i h
      have hh := Classical.choose_spec h
      have hl := (previous_spec P (Classical.choose h) (hprev _ hh.1 hh.2.1)).2.1
      have he : d = Classical.choose h := by omega
      subst d
      exact hh.2
    · have hdo := hddata.2.2.eq_two_or_odd
      have hpo := hp.eq_two_or_odd
      omega
  have hactual : ∀ d ∈ P, d ∉ R → ∃ q ∈ P, q < d ∧
      ∀ p, p.Prime → p ≤ d → (p ∣ n-d ↔ p = q) := by
    intro d hd hdr
    let q := previous P d
    obtain ⟨hq,hqd,_⟩ := previous_spec P d (hprev d hd hdr)
    have hq' : q ∈ P := hq
    have hqd' : q < d := hqd
    have hdd := hpdata d hd
    have hqq := hpdata q hq'
    have hr : blockerResidue P R q = d-q := by
      rw [blockerResidue, ite_eq_left hq']
      split
      · rename_i h
        have hh := Classical.choose_spec h
        have he := previous_inj P hh.1 hd (hprev _ hh.1 hh.2.1)
          (hprev d hd hdr) hh.2.2
        rw [he]
      · rename_i h
        exact False.elim (h ⟨d,hd,hdr,rfl⟩)
    refine ⟨q,hq',hqd',?_⟩
    intro p hp hpd
    constructor
    · intro hh
      exact (hblock d hd p hp hpd hh).2.symm
    · rintro rfl
      apply (hmod d q hdd.2.1 hp hpd).mpr
      rw [hr, Nat.mod_eq_of_lt (show d-q < q by omega)]
      have he : d = (d-q)+q := by omega
      conv_lhs => rw [he, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  refine ⟨n,hbig,hmask,?_,hactual⟩
  intro d hd hd'
  have hdn : d < n := by omega
  constructor
  · intro hrough
    have hprime : d.Prime := by
      by_contra hnp
      let p := d.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdiv : p ∣ d := Nat.minFac_dvd d
      have hpsq : p*p ≤ d := by
        simpa [p,pow_two] using Nat.minFac_sq_le_self (show 0 < d by omega) hnp
      have hpX : p ≤ X := by
        by_contra h
        have hm' := Nat.mul_le_mul (show X+1 ≤ p by omega) (show X+1 ≤ p by omega)
        nlinarith
      have hpnot : p ∉ P := fun h => (not_lt_of_ge hpX) (hpdata p h).1
      have hpn := (hmask p hp (by omega)).mpr hpnot
      exact hrough.2 p hp (by omega) (Nat.dvd_sub hpn hpdiv)
    have hdP : d ∈ P := by
      by_contra hh
      have hdiv := (hmask d hprime hd').mpr hh
      exact hrough.2 d hprime le_rfl (Nat.dvd_sub hdiv (dvd_refl _))
    by_contra herr
    obtain ⟨q,hq,hqd,huniq⟩ := hactual d hdP herr
    exact hrough.2 q (hpdata q hq).2.2 hqd.le
      ((huniq q (hpdata q hq).2.2 hqd.le).mpr rfl)
  · intro hroot
    refine ⟨hdn,?_⟩
    intro q hq hqd hdiv
    exact (hblock d (hR hroot) q hq hqd hdiv).1 hroot

-- Independent kernel-decided finite witnesses, in the shell [10,20).
def boundedBlockers (n d : ℕ) : Finset ℕ :=
  (Finset.range (d+1)).filter (fun p => p.Prime ∧ p ∣ n-d)

def boundedRough (n d : ℕ) : Bool := decide (boundedBlockers n d = ∅)

private theorem minFac_eq_of_unique (n d q : ℕ) (h1 : n-d ≠ 1)
    (h : boundedBlockers n d = {q}) : (n-d).minFac = q := by
  have hq : q ∈ boundedBlockers n d := by simp [h]
  have hq' := Finset.mem_filter.mp hq
  have hmin := Nat.minFac_le_of_dvd hq'.2.1.two_le hq'.2.2
  have hqd := Finset.mem_range.mp hq'.1
  have hm : (n-d).minFac ∈ boundedBlockers n d := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), Nat.minFac_prime h1, Nat.minFac_dvd _⟩
  simpa [h] using hm

theorem finite_shadow :
    ((Finset.range 20).filter (fun p => p.Prime ∧ p ∣ 6216630)) =
      ({2,3,5,7} : Finset ℕ) ∧
    ((Finset.range 20).filter (fun p => p.Prime ∧ p ∣ 8822100)) =
      ({2,3,5,7} : Finset ℕ) := by decide

theorem finite_roots :
    ((Finset.Ico 10 20).filter (fun d => boundedRough 6216630 d)) =
      ({11} : Finset ℕ) ∧
    ((Finset.Ico 10 20).filter (fun d => boundedRough 8822100 d)) =
      ({11,13,17,19} : Finset ℕ) := by decide

theorem finite_actual_least :
    (6216630-13 : ℕ).minFac = 11 ∧
    (6216630-17 : ℕ).minFac = 13 ∧
    (6216630-19 : ℕ).minFac = 17 := by
  exact ⟨minFac_eq_of_unique 6216630 13 11 (by decide) (by decide),
    minFac_eq_of_unique 6216630 17 13 (by decide) (by decide),
    minFac_eq_of_unique 6216630 19 17 (by decide) (by decide)⟩

end FCReference.Erdos460

#print axioms FCReference.Erdos460.previous_spec
#print axioms FCReference.Erdos460.previous_inj
#print axioms FCReference.Erdos460.root_realization
#print axioms FCReference.Erdos460.finite_shadow
#print axioms FCReference.Erdos460.finite_roots
#print axioms FCReference.Erdos460.finite_actual_least
