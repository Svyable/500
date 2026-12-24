/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from Svyable/500 #470 at 95508fe9e9b162394536cbb167a2fe36cf6b8a01.
-/
module

public import Finite
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public noncomputable section
open Nat Filter Finset
open scoped Classical Topology
namespace Escape

def powers (X n : ℕ) : Finset ℕ :=
  (range (Nat.log 2 X)).filter fun k => X < n - 2^k ∧ (n - 2^k).Prime

def primeWindow (d r X : ℕ) : Finset ℕ :=
  (Ioc X (X + X/2)).filter fun p => p.Prime ∧ p % d = r % d

def Energy : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
  (∑ n ∈ Ioc X (2*X), ((powers X n).card : ℝ)^2) ≤ C * X

/-- Each fixed exponent carries at most a `1/log X` share of the second
moment: the overlap row of `k` is bounded uniformly in `k`. -/
def RowEnergy : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ k < Nat.log 2 X,
  (Nat.log 2 X : ℝ) * ∑ n ∈ (Ioc X (2*X)).filter (fun n => k ∈ powers X n),
    ((powers X n).card : ℝ) ≤ C * X

def Supply : Prop := ∀ d r : ℕ, 0 < d → r.Coprime d →
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
    c * X ≤ (Nat.log 2 X : ℝ) * (primeWindow d r X).card

def represented (n : ℕ) := ∃ k p : ℕ, 0 < k ∧ p.Prime ∧ n = 2^k+p

noncomputable def hits (d X : ℕ) := (Ioc X (2*X)).filter fun n => d ∣ n+1 ∧ represented n

private lemma repeatPower (d : ℕ) (hd : 0 < d) :
    ∃ i h : ℕ, 0 < h ∧ ∀ k ≥ i, 2^(k+h) ≡ 2^k [MOD d] := by
  let f : ℕ → Fin d := fun i => ⟨2^i % d, Nat.mod_lt _ hd⟩
  obtain ⟨i,j,hij,he⟩ : ∃ i j, i < j ∧ f i = f j := by
    obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  refine ⟨i,j-i,by omega,?_⟩
  intro k hk
  have eq : 2^j ≡ 2^i [MOD d] := congrArg Fin.val he.symm
  rw [show k+(j-i) = j+(k-i) by omega,pow_add]
  convert eq.mul_right (2^(k-i)) using 1
  rw [← pow_add, Nat.add_sub_of_le hk]

theorem orbit (d : ℕ) (hd : 0 < d) :
    ∃ k h r : ℕ, 0 < k ∧ 0 < h ∧ r.Coprime d ∧
      ∀ t : ℕ, d ∣ 2^(k+h*t)+r+1 := by
  obtain ⟨i,h,hh,he⟩ := repeatPower d hd
  let F := (2^i+1).factorial
  obtain ⟨k,r,co,dv⟩ := primeClass (d*F) (Nat.mul_pos hd (Nat.factorial_pos _))
  have hk : i < k := by
    by_contra! hki
    have df : 2^k+1 ∣ F :=
      Nat.dvd_factorial (by positivity) (Nat.add_le_add_right
        (Nat.pow_le_pow_right (by decide : 0 < 2) hki) _)
    have dp := dvd_mul_of_dvd_right df d
    have dr := dp.trans dv
    rw [add_right_comm] at dr
    have one := co.gcd_eq_one
    have dv1 := Nat.dvd_gcd ((Nat.dvd_add_iff_right (dvd_refl (2^k+1))).mpr dr) dp
    rw [one] at dv1
    have := Nat.eq_one_of_dvd_one dv1
    have : 0 < (2:ℕ)^k := by positivity
    omega
  refine ⟨k,h,r,by omega,hh,Coprime.of_dvd_right (dvd_mul_right _ _) co,?_⟩
  intro t
  induction t with
  | zero => simpa using (dvd_mul_right d F).trans dv
  | succ t ih =>
    rw [Nat.mul_succ, ← add_assoc]
    exact ((((he (k+h*t) (by omega)).add_right r).add_right 1).dvd_iff (dvd_refl _)).mpr ih

private lemma countPairs {X d k h r T : ℕ} (hx : 0 < X) (hk : 0 < k)
    (hh : 0 < h) (ht : ∀ i < T, k+h*i < Nat.log 2 X)
    (ho : ∀ t : ℕ, d ∣ 2^(k+h*t)+r+1) :
    T * (primeWindow d r X).card ≤ ∑ n ∈ hits d X, (powers X n).card := by
  rw [← card_sigma, ← card_range T, ← card_product]
  let f : ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun u => ⟨2^(k+h*u.1)+u.2,k+h*u.1⟩
  apply card_le_card_of_injOn f
  · rintro ⟨i,p⟩ hu
    obtain ⟨hi,hp⟩ := mem_product.mp hu
    obtain ⟨hw,hp',he⟩ := mem_filter.mp hp
    obtain ⟨lo,up⟩ := mem_Ioc.mp hw
    have heq : p ≡ r [MOD d] := he
    have hv := ht i (mem_range.mp hi)
    have hb := Nat.pow_le_of_le_log hx.ne' (show k+h*i+1 ≤ Nat.log 2 X from hv)
    rw [pow_succ] at hb
    have hdv := (((heq.add_left (2^(k+h*i))).add_right 1).dvd_iff (dvd_refl _)).mpr (ho i)
    apply mem_sigma.mpr
    change 2^(k+h*i)+p ∈ hits d X ∧ k+h*i ∈ powers X (2^(k+h*i)+p)
    refine ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hdv,
      ⟨k+h*i,p,by omega,hp',rfl⟩⟩,mem_filter.mpr ⟨mem_range.mpr hv,?_⟩⟩
    rw [Nat.add_sub_cancel_left]
    exact ⟨lo,hp'⟩
  · rintro ⟨i,p⟩ _ ⟨j,q⟩ _ e
    have e1 : k+h*i = k+h*j := congrArg (fun x : (Σ _ : ℕ, ℕ) => x.2) e
    have e2 : 2^(k+h*i)+p = 2^(k+h*j)+q := congrArg Sigma.fst e
    have he := Nat.eq_of_mul_eq_mul_left hh (Nat.add_left_cancel e1)
    subst j
    rw [Nat.add_left_cancel e2]

theorem manyHits (hE : Energy) (hP : Supply) (d : ℕ) (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop, δ * X ≤ ((hits d X).card : ℝ) := by
  obtain ⟨C,hC,e⟩ := hE
  obtain ⟨k,h,r,hk,hh,hr,ho⟩ := orbit d hd
  obtain ⟨c,hc,hp⟩ := hP d r hd hr
  let A := c / (2*h)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A^2/C,by positivity,?_⟩
  filter_upwards [e,hp,eventually_ge_atTop (2^(2*k+1)),eventually_gt_atTop 0] with X he hpX hl hx
  let J := Nat.log 2 X
  have hj : 2*k+1 ≤ J := Nat.le_log_of_pow_le (by decide) hl
  let T := J / (2*h) + 1
  have hT : J ≤ T*(2*h) := (Nat.div_lt_iff_lt_mul (show 0 < 2*h by omega)).mp
    (Nat.lt_succ_self _) |>.le
  have hi : ∀ i < T, k+h*i < J := by
    intro i hlt
    have aux := (Nat.mul_le_mul_right (2*h) (show i ≤ J/(2*h) from Nat.le_of_lt_succ hlt)).trans
      (Nat.div_mul_le_self J (2*h))
    rw [show i*(2*h) = 2*(h*i) by ring] at aux
    omega
  let F := hits d X
  let w := fun n => ((powers X n).card : ℝ)
  have hfirst : A * X ≤ ∑ n ∈ F, w n := by
    have aux : (T:ℝ) * (primeWindow d r X).card ≤ ∑ n ∈ F, w n := by
      unfold F w
      exact_mod_cast countPairs hx hk hh hi ho
    apply le_trans _ aux
    have htr : (J:ℝ) ≤ T*(2*(h:ℝ)) := by exact_mod_cast hT
    unfold A
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact hpX.trans ((mul_le_mul_of_nonneg_right htr (Nat.cast_nonneg _)).trans_eq (by ring))
  have hsecond : (∑ n ∈ F, w n ^ 2) ≤ C * X :=
    le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)) he
  have cs := sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) w
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  have sq := (pow_le_pow_left₀ (by positivity) hfirst 2).trans
    (cs.trans (mul_le_mul_of_nonneg_left hsecond (Nat.cast_nonneg _)))
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (X:ℝ))
  change _ ≤ (F.card:ℝ) * C * X
  nlinarith only [sq]

end Escape
