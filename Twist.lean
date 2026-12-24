/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from Svyable/500 #470 at 95508fe9e9b162394536cbb167a2fe36cf6b8a01.
-/
module

public import Bridge
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public noncomputable section
namespace Escape
open Nat

private theorem period {q : ℕ} (hq : 0 < q) (odd : Odd q) :
    ∃ t : ℕ, 0 < t ∧ 2^t ≡ 1 [MOD q] := by
  let f : ℕ → Fin q := fun i => ⟨2^i % q, Nat.mod_lt _ hq⟩
  obtain ⟨i,j,hij,he⟩ : ∃ i j, i < j ∧ f i = f j := by
    obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  have e : 2^j ≡ 2^i [MOD q] := congrArg Fin.val he.symm
  refine ⟨j-i,by omega,?_⟩
  apply Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr odd).pow_right i)
  rwa [← pow_add, Nat.add_sub_of_le hij.le, mul_one]

private lemma smallTwist {n k p B : ℕ} (h : n = 2^k+p) (hp : p ≤ B)
    (hn : 2^(B+2) ∣ n+1) : False := by
  subst n
  have hb : B+1 < 2^(B+1) := Nat.lt_two_pow_self
  rw [show B+2 = B+1+1 by rfl, pow_succ] at hn
  by_cases hk : k ≤ B+1
  · have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have := Nat.le_of_dvd (by positivity) hn
    omega
  · have hh := Nat.pow_dvd_pow 2 (show B+2 ≤ k by omega)
    rw [pow_succ 2 (B+1)] at hh
    rw [add_assoc] at hn
    have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_iff_right hh).mpr hn)
    omega


/-- Rotate the odd part of an exceptional class by any power of two.
A separate binary congruence kills the small prime exceptions. -/
theorem rotate {r s q e n : ℕ} (k : ℕ) (hs : 0 < s) (eq : s = 2^e*q)
    (odd : Odd q) (sub : ∀ x, Ray r s x → U x)
    (h : n ≡ 2^k*r [MOD q]) (h2 : 2^(s+2) ∣ n+1) : U n := by
  have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at eq; omega)
  have ht : 2 ∣ n+1 := dvd_trans (dvd_pow (dvd_refl _) (by omega : s+2 ≠ 0)) h2
  refine ⟨Nat.odd_iff.mpr (by omega),?_⟩
  rintro ⟨j,p,hp,en⟩
  by_cases hps : p ≤ s
  · exact smallTwist en hps h2
  obtain ⟨t,htp,hper⟩ := period hq odd
  let l := t*(k+1)+j-k
  have hbig := Nat.mul_le_mul_right (k+1) htp
  have hl : 0 < l := by unfold l; omega
  have el : 2^k * 2^l ≡ 2^j [MOD q] := by
    rw [← pow_add,show k+l = t*(k+1)+j by unfold l; omega,pow_add,pow_mul]
    simpa using (hper.pow (k+1)).mul_right (2^j)
  let y := r+s*2^l
  let u := y-2^l
  have ey : 2^l+u = y := Nat.add_sub_of_le
    ((Nat.le_mul_of_pos_left _ hs).trans (Nat.le_add_left _ _))
  have uy : U y := sub _ ⟨_,rfl⟩
  have cy : Coprime u 2 := by
    have oy := Nat.odd_iff.mp uy.1
    have ev : 2 ∣ 2^l := dvd_pow (dvd_refl _) hl.ne'
    exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  have eyq : y ≡ r [MOD q] := by
    apply add_modEq_left_iff.mpr
    exact dvd_mul_of_dvd_left (eq.symm ▸ dvd_mul_left q (2^e)) _
  have cu : 2^k*u ≡ p [MOD q] := by
    apply el.add_left_cancel
    rw [← mul_add,ey,← en]
    exact (eyq.mul_left _).trans h.symm
  have cp : p.Coprime q := by
    apply hp.coprime_iff_not_dvd.mpr
    intro dp
    have := Nat.le_of_dvd hs (dvd_trans dp (show q ∣ s by rw [eq]; exact dvd_mul_left _ _))
    omega
  have co : u.Coprime s := by
    rw [eq]
    apply (cy.pow_right e).mul_right
    apply Nat.Coprime.of_dvd_left (dvd_mul_left u (2^k))
    exact cu.gcd_eq.trans cp.gcd_eq_one
  obtain ⟨b,hb,pb,eb⟩ := Nat.forall_exists_prime_gt_and_modEq y hs.ne' co
  have ub : u ≤ b := (Nat.sub_le _ _).trans hb.le
  obtain ⟨v,hv⟩ := eb.symm.dvd'
  have mem : Ray r s (2^l+b) := by
    refine ⟨2^l+v,?_⟩
    rw [mul_add,← add_assoc,← hv]
    change _ = y + _
    rw [← ey, add_assoc, Nat.add_sub_of_le ub]
  exact (sub _ mem).2 ⟨l,b,pb,rfl⟩

/-- Every exponent has a reduced prime class that leads back to a nearby
unrepresentable integer along step d. The distance bound is uniform in k. -/
theorem anchors (d : ℕ) (hd : 0 < d) :
    ∃ L : ℕ, 0 < L ∧ ∀ k : ℕ, 0 < k → ∃ a < d, a.Coprime d ∧
      ∀ p : ℕ, L ≤ p → p % d = a →
        ∃ m t : ℕ, t < L ∧ U m ∧ 2^k+p = m+d*t := by
  obtain ⟨r,s,hs,esc⟩ := escape d hd
  have dr := (esc r ⟨0,by simp⟩).1
  have ds : d ∣ s := by
    have hh := Nat.dvd_sub (esc (r+s) ⟨1,by simp⟩).1 dr
    simpa using hh
  obtain ⟨e,q,oq,eq⟩ := Nat.exists_eq_two_pow_mul_odd hs.ne'
  have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at eq; omega)
  let H := 2^(s+2)
  let L := H*q
  have hl : 0 < L := by unfold L H; positivity
  refine ⟨L,hl,?_⟩
  intro k hk
  obtain ⟨w,h₁,h₂⟩ := Nat.chineseRemainder
    ((Nat.coprime_two_left.mpr oq).pow_left (s+2)) (H-1) (2^k*r)
  have hU (m : ℕ) (hm : m ≡ w [MOD L]) : U m := by
    apply rotate k hs eq oq (fun x hx => (esc x hx).2) ((hm.of_dvd (dvd_mul_left _ _)).trans h₂)
    have hv := ((hm.of_dvd (dvd_mul_right H q)).trans h₁).add_right 1
    rw [Nat.sub_add_cancel (by unfold H; exact Nat.succ_le_of_lt (by positivity) : 1 ≤ H)] at hv
    exact (hv.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  let z := w%L
  have zw : z ≡ w [MOD L] := by unfold z; simp [Nat.ModEq]
  have zd : z ≡ 2^k*r [MOD q] := (zw.of_dvd (dvd_mul_left _ _)).trans h₂
  have zo := Nat.odd_iff.mp (hU z zw).1
  let a := z+d*2^k-2^k
  have ea : 2^k+a = z+d*2^k :=
    Nat.add_sub_of_le ((Nat.le_mul_of_pos_left _ hd).trans (Nat.le_add_left _ _))
  have ma : 2^k+a ≡ z [MOD d] := by rw [ea]; exact add_modulus_mul_modEq_iff.mpr (ModEq.refl _)
  have co : a.Coprime d := by
    apply Nat.coprime_of_dvd
    intro b hb ba bd
    have ez : 2^k ≡ z [MOD b] := by
      have hh := ma.of_dvd bd
      exact (add_modEq_left_iff.mpr ba).symm.trans hh
    have ne : b ≠ 2 := by
      rintro rfl
      have ev : 2 ∣ 2^k := dvd_pow (dvd_refl _) hk.ne'
      have := (ez.dvd_iff (dvd_refl _)).mp ev
      omega
    have bq : b ∣ q := by
      rw [eq] at ds
      rcases hb.dvd_mul.mp (bd.trans ds) with h|h
      · exact (ne ((dvd_prime prime_two).mp (hb.dvd_of_dvd_pow h) |>.resolve_left hb.ne_one)).elim
      · exact h
    have er := ez.trans (zd.of_dvd bq)
    have br := (bd.trans dr)
    have ev : b ∣ 2^(k+1) := by
      rw [pow_succ, mul_two]
      apply ((er.add_right (2^k)).dvd_iff (dvd_refl _)).mpr
      rw [← mul_succ]
      exact dvd_mul_of_dvd_right br _
    exact ne ((dvd_prime prime_two).mp (hb.dvd_of_dvd_pow ev) |>.resolve_left hb.ne_one)
  refine ⟨a%d,mod_lt _ hd,?_,?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
    exact co
  intro p hp ep
  have ee : 2^k+p ≡ z [MOD d] := (ModEq.add_left (2^k) (show p ≡ a [MOD d] from ep)).trans ma
  have zl : z < L := Nat.mod_lt _ hl
  obtain ⟨j,hj⟩ := ee.symm.dvd'
  let m := z+L*(d*(j/L))
  refine ⟨m,j%L,Nat.mod_lt _ hl,hU m ?_,?_⟩
  · exact (add_modulus_mul_modEq_iff.mpr (ModEq.refl _)).trans zw
  · unfold m
    rw [mul_left_comm L d, add_assoc, ← mul_add, Nat.div_add_mod, ← hj]
    exact (Nat.add_sub_of_le (zl.le.trans (hp.trans (Nat.le_add_left _ _)))).symm
end Escape
