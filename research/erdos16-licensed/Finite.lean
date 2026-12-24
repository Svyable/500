/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from Svyable/500 #470 at 95508fe9e9b162394536cbb167a2fe36cf6b8a01.
-/
module

public import Escape
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Data.Nat.Count
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section
open Nat Filter
open scoped Topology Classical
namespace Escape

/-- No exceptional ray can hit the class -1 modulo a multiple of its step. -/
theorem excludes {a d n : ℕ} (hd : 0 < d) (sub : ∀ m, Ray a d m → U m)
    (hn : Ray a d n) (hit : d ∣ n+1) : False := by
  obtain ⟨k,r,co,hr⟩ := primeClass d hd
  obtain ⟨p,gt,hp,he⟩ := Nat.forall_exists_prime_gt_and_modEq n hd.ne' co
  have h : d ∣ 2^k+p+1 := (((he.add_left (2^k)).add_right 1).dvd_iff (dvd_refl _)).mpr hr
  have dif : d ∣ 2^k+p-n := by
    simpa using Nat.dvd_sub h hit
  obtain ⟨j,hj⟩ := hn
  obtain ⟨t,ht⟩ := dif
  apply (sub (2^k+p) ⟨j+t,by rw [mul_add, ← add_assoc, ← hj, ← ht, Nat.add_sub_of_le (gt.le.trans (Nat.le_add_left p (2^k)))]⟩).2
  exact ⟨k,p,hp,rfl⟩

/-- One progression avoids *every* exceptional ray with step dividing d. -/
theorem uniformEscape (d : ℕ) (hd : 0 < d) :
    ∃ r s : ℕ, 0 < s ∧ ∀ n, Ray r s n → U n ∧
      ∀ a b, 0 < b → b ∣ d → (∀ m, Ray a b m → U m) → ¬ Ray a b n := by
  obtain ⟨r,s,hs,h⟩ := escape d hd
  refine ⟨r,s,hs,fun n hn => ⟨(h n hn).2,?_⟩⟩
  exact fun _ _ hb dv sub hit => excludes hb sub hit (dv.trans (h n hn).1)

def Sparse (S : Set ℕ) : Prop :=
  Tendsto (fun x : ℕ => (count (· ∈ S) x : ℝ) / (x : ℝ)) atTop (𝓝 0)

private theorem notSparse {S : Set ℕ} {r s : ℕ} (hs : 0 < s)
    (sub : ∀ n, Ray r s n → n ∈ S) : ¬ Sparse S := by
  intro h
  have ev := (tendsto_order.mp h).2 (1 / ((r:ℝ) + s + 1)) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ev
  let t := N+1
  let x := r+s*t
  have ht : t ≤ s*t := Nat.le_mul_of_pos_left t hs
  have hx : 0 < x := by unfold x t; positivity
  have bound : t ≤ count (· ∈ S) x := by
    rw [count_eq_card_filter_range, ← Finset.card_range t]
    apply Finset.card_le_card_of_injOn (fun j => r+s*j)
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) hs) _),
        sub _ ⟨j,rfl⟩⟩
    · intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel he)
  have low : x ≤ count (· ∈ S) x * (r+s+1) := by
    calc
      x ≤ t*(r+s+1) := by unfold x; nlinarith [Nat.mul_le_mul_left r (show 1 ≤ t by unfold t; omega)]
      _ ≤ _ := Nat.mul_le_mul_right _ bound
  have high := (div_lt_div_iff₀ (by positivity : 0 < (x:ℝ))
    (by positivity : 0 < (r:ℝ)+s+1)).mp (hN x (by unfold x; unfold t at *; omega))
  rw [one_mul] at high
  exact (not_lt_of_ge (by exact_mod_cast low)) high

/-- Chen's finite-union obstruction, with the exponent-zero convention. -/
theorem finiteRefutation {ι : Type} [Fintype ι] (a d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (S : Set ℕ) (hs : Sparse S) :
    ¬ ∀ n, U n ↔ (∃ i, Ray (a i) (d i) n) ∨ n ∈ S := by
  intro e
  obtain ⟨r,s,hp,h⟩ := uniformEscape (∏ i, d i) (Finset.prod_pos fun i _ => hd i)
  apply notSparse (S := S) (r := r) hp _ hs
  intro n hn
  obtain ⟨hu,avoid⟩ := h n hn
  rcases (e n).mp hu with ⟨i,hi⟩ | hi
  · exact (avoid (a i) (d i) (hd i) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      (fun m hm => (e m).mpr (.inl ⟨i,hm⟩)) hi).elim
  · exact hi

/-- The single progression formulation of Erdős 16. -/
theorem erdos16 :
    ¬ ∃ A B : Set ℕ, {n | Odd n ∧ ¬ ∃ k p : ℕ, p.Prime ∧ n = 2 ^ k + p} = A ∪ B ∧
      (∃ a d : ℕ, d > 0 ∧ A = {x | ∃ m : ℕ, x = a + m * d}) ∧ Sparse B := by
  rintro ⟨A,B,e,⟨a,d,hd,rfl⟩,hs⟩
  apply finiteRefutation (fun _ : Unit => a) (fun _ => d) (fun _ => hd) B hs
  intro n
  have h := Set.ext_iff.mp e n
  change U n ↔ (∃ m, n = a + m*d) ∨ n ∈ B at h
  simpa only [Ray, exists_const, Nat.mul_comm d] using h

#print axioms erdos16
#print axioms uniformEscape
#print axioms finiteRefutation
end Escape
