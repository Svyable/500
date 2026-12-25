/- Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: Apache-2.0 -/
module
public import Mathlib
@[expose] public section

open Finset
open scoped BigOperators

namespace FCReference.Erdos460

/-- The anchored wheel blocks every earlier p-hit, by a prime divisor
of 1+K-j. The congruence hypothesis is on the terminal prime s. -/
theorem anchored_previous_hit_blocked (n p s K r j : ℕ)
    (hn : n = p*(s+K)+r) (hj : j<K)
    (hanchor : ∀ q, q.Prime → q≤K+1 → q∣n)
    (hres : ∀ q, q.Prime → q≤K+1 → s ≡ 1 [MOD q]) :
    ¬ Nat.Coprime (n-(r+j*p)) n := by
  obtain ⟨q,hq,hdiv⟩ := Nat.exists_prime_and_dvd (show K-j+1≠1 by omega)
  have hqle := Nat.le_of_dvd (show 0<K-j+1 by omega) hdiv
  have hqK : q≤K+1 := by omega
  have hk : j+(K-j)=K := by omega
  have hadd : r+j*p+p*(s+(K-j))=n := by
    calc
      _ = p*(s+(j+(K-j)))+r := by ring
      _ = _ := by rw [hk,← hn]
  have he : n-(r+j*p)=p*(s+(K-j)) := by omega
  have hdiv' : q∣1+(K-j) := by simpa only [Nat.add_comm] using hdiv
  have hmod : s+(K-j) ≡ 1+(K-j) [MOD q] :=
    (hres q hq hqK).add_right (K-j)
  have hqs : q∣s+(K-j) :=
    Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hdiv'))
  rw [he]
  exact Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨q,hq,dvd_mul_of_dvd_right hqs p,hanchor q hq hqK⟩

/-- Source-facing actual anchored greedy gate, in offset coordinates:
hA is the initial-zero constraint and hGreedy is the acceptance direction
of the source's offset_selected_iff. If all earlier p-hits fail that
constraint and the second factor s is prime above the owner, b is forced. -/
theorem late_owner_selected (n p s K r : ℕ) (A : Finset ℕ)
    (hn : n=p*(s+K)+r) (hp : p.Prime) (hs : s.Prime)
    (hr : 0<r ∧ r<p) (hsb : r+K*p<s)
    (hA : ∀ a∈A, Nat.Coprime (n-a) n)
    (hGreedy : ∀ a, 0<a → a<n → Nat.Coprime (n-a) n →
      (∀ x∈A, x<a → Nat.Coprime (n-a) (n-x)) → a∈A)
    (hback : ∀ j<K, ¬ Nat.Coprime (n-(r+j*p)) n) :
    r+K*p ∈ A := by
  let b := r+K*p
  have hn' : n=b+p*s := by
    dsimp only [b]
    rw [hn]
    ring
  have hbpos : 0<b := by dsimp [b]; omega
  have hprod := Nat.mul_pos hp.pos hs.pos
  have hnb : b<n := by omega
  have htrans : n-b=p*s := by omega
  have hmod : n%p=r := by
    rw [hn,Nat.add_mod]
    simp [Nat.mod_eq_of_lt hr.2]
  have hpn : ¬p∣n := by
    intro h
    have hm := Nat.dvd_iff_mod_eq_zero.mp h
    omega
  have hsn : ¬s∣n := by
    intro h
    have hd : s∣n-b := by rw [htrans]; exact dvd_mul_left s p
    have he := Nat.dvd_sub h hd
    rw [show n-(n-b)=b by omega] at he
    have hle := Nat.le_of_dvd hbpos he
    omega
  have hcases : ∀ q, q.Prime → q∣n-b → q=p ∨ q=s := by
    intro q hq hd
    rw [htrans] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact Or.inl ((hp.dvd_iff_eq hq.ne_one).mp h).symm
    · exact Or.inr ((hs.dvd_iff_eq hq.ne_one).mp h).symm
  have hcop : Nat.Coprime (n-b) n := by
    by_contra h
    obtain ⟨q,hq,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    rcases hcases q hq h1 with rfl | rfl
    · exact hpn h2
    · exact hsn h2
  change b∈A
  apply hGreedy b hbpos hnb hcop
  intro a ha hab
  by_contra h
  obtain ⟨q,hq,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  rcases hcases q hq h1 with hqp | hqs
  · subst q
    have he : a%p=n%p := (Nat.modEq_iff_dvd' (show a≤n by omega)).mpr h2
    rw [hmod] at he
    have haeq : a=r+(a/p)*p := by
      have hm := Nat.mod_add_div a p
      rw [he] at hm
      simpa only [Nat.mul_comm] using hm.symm
    have hj : a/p<K := by
      by_contra hh
      have hh' : K≤a/p := by omega
      have hm := Nat.mul_le_mul_right p hh'
      dsimp [b] at hab
      omega
    have hbad := hback (a/p) hj
    rw [← haeq] at hbad
    exact hbad (hA a ha)
  · subst q
    have hd := Nat.dvd_sub h2 h1
    rw [show (n-a)-(n-b)=b-a by omega] at hd
    have hle := Nat.le_of_dvd (show 0<b-a by omega) hd
    omega

/-- Forward genuine preliminary survivor: all primes through D are absent,
but its actual earlier owner b blocks it through p. This is not roughness
through the entire offset. -/
theorem late_forward_preliminary (n b p s q D : ℕ) (A : Finset ℕ)
    (hn : n=b+p*s) (hp : p.Prime) (hq : q.Prime)
    (hpD : D<p) (hqD : D<q) (hqs : q+1<s)
    (hres : ∀ l, l.Prime → l≤D → s ≡ 1 [MOD l])
    (hbA : b∈A)
    (hpair : (A : Set ℕ).Pairwise (fun a d => Nat.Coprime (n-a) (n-d))) :
    b+(q+1)*p<n ∧ b+(q+1)*p ∉ A ∧
      ∀ l, l.Prime → l≤D → ¬l∣n-(b+(q+1)*p) := by
  let d := b+(q+1)*p
  have hp0 := hp.pos
  have hsum : q+1+(s-(q+1))=s := by omega
  have hadd : d+p*(s-(q+1))=n := by
    calc
      _ = b+p*(q+1+(s-(q+1))) := by dsimp [d]; ring
      _ = n := by rw [hsum,← hn]
  have hpos := Nat.mul_pos hp0 (show 0<s-(q+1) by omega)
  have hdn : d<n := by omega
  have he : n-d=p*(s-(q+1)) := by omega
  have hbp : p∣n-b := by rw [show n-b=p*s by omega]; exact dvd_mul_right p s
  have hpdiv : p∣n-d := by rw [he]; exact dvd_mul_right _ _
  have hdb : b≠d := by
    dsimp [d]
    have hmul := Nat.mul_pos (show 0<q+1 by omega) hp0
    omega
  refine ⟨hdn,fun hdA => (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p,hp,hbp,hpdiv⟩) (hpair hbA hdA hdb),?_⟩
  intro l hl hlD hd
  rw [he] at hd
  rcases hl.dvd_mul.mp hd with h | h
  · have he' := (hp.dvd_iff_eq hl.ne_one).mp h
    omega
  · have hmod : q+1 ≡ s [MOD l] :=
      (Nat.modEq_iff_dvd' (show q + 1 ≤ s from hqs.le)).mpr h
    have hmod' : q+1 ≡ 0+1 [MOD l] := hmod.trans (hres l hl hlD)
    have hqmod := Nat.ModEq.add_right_cancel' 1 hmod'
    have hld := Nat.modEq_zero_iff_dvd.mp hqmod
    have he' := (hq.dvd_iff_eq hl.ne_one).mp hld
    omega

/-- Complete source-facing two-sided anchored construction, given actual
prime/congruence data. The analytic existence of these data is Dirichlet
and the elementary primorial choice, not assumed as a kernel axiom. -/
theorem actual_anchored_two_sided_packet (n p s K r D : ℕ) (A : Finset ℕ)
    (hn : n=p*(s+K)+r) (hp : p.Prime) (hs : s.Prime)
    (hr : 0<r ∧ r<p) (hsb : r+K*p<s) (hpD : D<p)
    (hanchor : ∀ q, q.Prime → q≤K+1 → q∣n)
    (hres : ∀ q, q.Prime → q ≤ max (K+1) D → s ≡ 1 [MOD q])
    (hA : ∀ a∈A, Nat.Coprime (n-a) n)
    (hGreedy : ∀ a, 0<a → a<n → Nat.Coprime (n-a) n →
      (∀ x∈A, x<a → Nat.Coprime (n-a) (n-x)) → a∈A)
    (hpair : (A : Set ℕ).Pairwise (fun a d => Nat.Coprime (n-a) (n-d))) :
    let b := r+K*p
    b∈A ∧ (∀ j<K, r+j*p∉A) ∧
      ∀ q, q.Prime → D<q → q+1<s →
        b+(q+1)*p<n ∧ b+(q+1)*p∉A ∧
          ∀ l, l.Prime → l≤D → ¬l∣n-(b+(q+1)*p) := by
  dsimp only
  have hback : ∀ j<K, ¬ Nat.Coprime (n-(r+j*p)) n :=
    fun j hj => anchored_previous_hit_blocked n p s K r j hn hj hanchor
      (fun q hq hqK => hres q hq (hqK.trans (le_max_left _ _)))
  have hbA := late_owner_selected n p s K r A hn hp hs hr hsb hA hGreedy hback
  refine ⟨hbA,fun j hj h => hback j hj (hA _ h),?_⟩
  intro q hq hqD hqs
  have hn' : n=(r+K*p)+p*s := by rw [hn]; ring
  exact late_forward_preliminary n (r+K*p) p s q D A hn' hp hq hpD hqD hqs
    (fun l hl hlD => hres l hl (hlD.trans (le_max_right _ _))) hbA hpair

/-- Exact harmonic conversion for distinct prime-indexed forward targets.
The lower bound is a relative price: owner weight is 1/b, so multiplication
by b measures the target mass divided by that cost. -/
theorem late_forward_relative_weight (p b K : ℕ) (Q : Finset ℕ)
    (hp : 0<p) (hb : K*p≤b ∧ b≤(K+1)*p)
    (hQ : ∀ q∈Q, K+2≤q) :
    ((K:ℝ)/2)*(∑ q∈Q,1/(q:ℝ)) ≤
      (b:ℝ)*(∑ q∈Q,1/((b+(q+1)*p:ℕ):ℝ)) := by
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  have hq' := hQ q hq
  have hp0 : (0:ℝ)<(p:ℝ) := by exact_mod_cast hp
  have hq0 : (0:ℝ)<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have hbp : ((K:ℝ)*(p:ℝ))≤(b:ℝ) := by exact_mod_cast hb.1
  have hd : b+(q+1)*p≤2*p*q := by
    have hh := Nat.mul_le_mul_right p (show K+q+2≤2*q by omega)
    calc
      _ ≤ (K+1)*p+(q+1)*p := Nat.add_le_add_right hb.2 _
      _ = (K+q+2)*p := by ring
      _ ≤ 2*q*p := hh
      _ = _ := by ring
  have hd' : ((b+(q+1)*p:ℕ):ℝ)≤2*(p:ℝ)*(q:ℝ) := by exact_mod_cast hd
  have hd0 : (0:ℝ)<((b+(q+1)*p:ℕ):ℝ) := by positivity
  calc
    _ = ((K:ℝ)*(p:ℝ))*(1/(2*(p:ℝ)*(q:ℝ))) := by
      field_simp [ne_of_gt hp0,ne_of_gt hq0]
    _ ≤ (b:ℝ)*(1/(2*(p:ℝ)*(q:ℝ))) :=
      mul_le_mul_of_nonneg_right hbp (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hd0 hd') (Nat.cast_nonneg b)

end FCReference.Erdos460

#print axioms FCReference.Erdos460.anchored_previous_hit_blocked
#print axioms FCReference.Erdos460.late_owner_selected
#print axioms FCReference.Erdos460.late_forward_preliminary
#print axioms FCReference.Erdos460.actual_anchored_two_sided_packet
#print axioms FCReference.Erdos460.late_forward_relative_weight
