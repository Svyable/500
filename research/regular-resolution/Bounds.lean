import Laws
import Minimality
import Upper
import Lower
import Scan
import Mathlib.Data.Nat.Log

namespace Fair
open Finset

theorem ceiling {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (h : ℕ) (hn : Fintype.card V ≤ 2^h) (F : C → Clause V)
    (p : C → ℝ) (d : Derives F ∅ ∅ p) : score F p ≤ 2*(h:ℝ) + 4 := by
  obtain ⟨np,sp,cap⟩ := d.laws (by simp [supp])
  simp only [sdiff_empty] at cap
  have hpos : 0 < ∑ c, Real.sqrt (p c) := by
    by_contra! hle
    have eq := le_antisymm hle (sum_nonneg fun c _ => Real.sqrt_nonneg (p c))
    have z := (sum_eq_zero_iff_of_nonneg (fun c _ => Real.sqrt_nonneg (p c))).mp eq
    have hp (c : C) : p c = 0 := by
      have hz := Real.sq_sqrt (np c)
      rw [z c (mem_univ c)] at hz
      linarith
    simp [hp] at sp
  exact (div_le_iff₀ hpos).mpr (upper (fun c => supp (F c)) p np sp cap h hn)

private lemma fit (t : ℕ) (ht : 16 ≤ t) :
    2 * (2 * (1+3*(2*t)) * (2*t) * 2^t) ≤ 2^(2*t) := by
  have h : 2 * (2 * (1+3*(2*t)) * (2*t)) ≤ 2^t := by
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ]
      nlinarith
  rw [two_mul t, pow_add, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h

private lemma room (h : ℕ) (hh : 64 ≤ h) : 3*Nat.clog 2 h + 7 + 16 ≤ h := by
  let r := Nat.clog 2 h
  change 3*r + 7 + 16 ≤ h
  by_cases hr : r ≤ 6
  · omega
  have e (u : ℕ) (hu : 6 ≤ u) : 3*(u+1)+23 ≤ 2^u := by
    induction u, hu using Nat.le_induction with
    | base => norm_num
    | succ u hu ih =>
      rw [pow_succ]
      omega
  have hlt : 2^(r-1) < h :=
    Nat.pow_lt_of_lt_clog (show r-1 < Nat.clog 2 h by change r-1 < r; omega)
  have := e (r-1) (by omega)
  omega

private lemma size_bound (h t : ℕ) (ht : 16 ≤ t) (e : t + 3*Nat.clog 2 h + 7 = h) :
    let m := 2 * (1+3*(2*t)) * (2*t) * 2^t
    Fintype.card (Var m (2*t)) ≤ 2^h := by
  let r := Nat.clog 2 h
  have tx : t ≤ 2^r := le_trans (by omega : t ≤ h) (Nat.le_pow_clog (by decide) h)
  dsimp only [Var]
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  calc
    _ = 2 * (1+3*(2*t)) * (2*t) * (1+2*t) * 2^t := by ring
    _ ≤ 2 * (7*2^r) * (2*2^r) * (3*2^r) * 2^t := by
      have a : 1+3*(2*t) ≤ 7*2^r := by omega
      have b : 2*t ≤ 2*2^r := by omega
      have c : 1+2*t ≤ 3*2^r := by omega
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_left 2 a) b) c)
    _ = 84 * (2^r)^3 * 2^t := by ring
    _ ≤ 2^7 * (2^r)^3 * 2^t :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ = 2^h := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      change t + 3*r + 7 = h at e
      omega

theorem witness (h : ℕ) (hh : 64 ≤ h) :
    ∃ (m k : ℕ) (p : Idx m k → ℝ),
      Fintype.card (Var m k) ≤ 2^h ∧
      Fintype.card (Idx m k) = Fintype.card (Var m k) + 1 ∧
      Function.Injective (blocks m k) ∧ Minimal (blocks m k) ∧
      Derives (blocks m k) ∅ ∅ p ∧
      2*(h:ℝ) - 6*(Nat.clog 2 h : ℝ) - 15 ≤ score (blocks m k) p := by
  let t := h - (3*Nat.clog 2 h + 7)
  have r := room h hh
  have ht : 16 ≤ t := by unfold t; omega
  have e : t + 3*Nat.clog 2 h + 7 = h := by unfold t; omega
  let k := 2*t
  let m := 2 * (1+3*k) * k * 2^t
  have hk : 0 < k := by unfold k; omega
  obtain ⟨p,a,d,h3,he,hb⟩ := scan m k hk (fit t ht)
  obtain ⟨np,sp,_⟩ := d.laws (by simp [supp])
  have hn : p none ≤ 1 := (single_le_sum (f := p) (fun c _ => np c)
    (mem_univ none)).trans_eq sp
  refine ⟨m,k,p,size_bound h t ht e, by simp [Idx], injective_blocks hk,
    minimal_blocks hk, d, ?_⟩
  have bound := lower np hn a h3 he t rfl hb (le_refl m) (by omega)
  have er : (t:ℝ) + 3*(Nat.clog 2 h:ℝ) + 7 = h := by exact_mod_cast e
  have ek : (k:ℝ) = 2*(t:ℝ) := by simp [k]
  linarith only [bound,er,ek]

end Fair
