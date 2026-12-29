import Laws
import Minimality
import Upper
import Lower
import Scan

namespace Fair
open Finset

theorem ceiling {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (h : ℕ) (hh : 16 ≤ h) (hn : Fintype.card V ≤ 128*h^2*2^h) (F : C → Clause V)
    (p : C → ℝ) (d : Derives F ∅ ∅ p) : score F p ≤ 2*(h:ℝ) + 16 := by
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
  have big : Fintype.card V ≤ (h+7)^2*2^(h+7) := by
    rw [pow_add]
    calc
      _ ≤ 128*h^2*2^h := hn
      _ = h^2*(2^h*2^7) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  have b := sharpUpper (fun c => supp (F c)) p np sp cap (h+7) (by omega) big
  have e : 2*((h+7 : ℕ):ℝ)+2 = 2*(h:ℝ)+16 := by push_cast; ring
  rw [e] at b
  exact (div_le_iff₀ hpos).mpr b

private lemma fit (t : ℕ) (ht : 16 ≤ t) :
    2 * (2 * 10 * (2*t) * 2^t) ≤ 2^(2*t) := by
  have h : 2 * (2 * 10 * (2*t)) ≤ 2^t := by
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ]
      nlinarith
  rw [two_mul t] at h
  rw [two_mul t, pow_add, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h

private lemma size_bound (h : ℕ) (hh : 16 ≤ h) :
    Fintype.card (Var (2*10*(2*h)*2^h) (2*h)) ≤ 128*h^2*2^h := by
  dsimp only [Var]
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  calc
    _ = (40*h + 80*h^2) * 2^h := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)

theorem witness (h : ℕ) (hh : 16 ≤ h) :
    ∃ (m k : ℕ) (p : Idx m k → ℝ),
      Fintype.card (Var m k) ≤ 128*h^2*2^h ∧
      Fintype.card (Idx m k) = Fintype.card (Var m k) + 1 ∧
      Function.Injective (blocks m k) ∧ Minimal (blocks m k) ∧
      Derives (blocks m k) ∅ ∅ p ∧
      2*(h:ℝ) - 1 ≤ score (blocks m k) p := by
  let k := 2*h
  let m := 2 * 10 * k * 2^h
  have hk : 0 < k := by unfold k; omega
  obtain ⟨p,a,u,d,an,h3,u3,he,hb⟩ := scan m k hk (fit h hh)
  obtain ⟨np,sp,_⟩ := d.laws (by simp [supp])
  have hn : p none ≤ 1 := (single_le_sum (f := p) (fun c _ => np c)
    (mem_univ none)).trans_eq sp
  refine ⟨m,k,p,size_bound h hh, by simp [Idx], injective_blocks hk,
    minimal_blocks hk, d, ?_⟩
  have bound := lower np hn a u an u3 h3 he h rfl hb (le_refl m) (by omega)
  simpa [k] using bound

end Fair
