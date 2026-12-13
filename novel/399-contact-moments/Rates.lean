module

public import Ceiling

@[expose] public section

/-! Put the lower constructions and the upper reduction on the same
eventual-exponential-bound predicate, without taking real logarithms. -/
set_option autoImplicit false
namespace Contact399
open ProofAtlas500.Trifference

private theorem exceed (x : ℚ) : ∃ m : ℕ, x < m := by
  refine ⟨x.num.toNat + 1, ?_⟩
  have d : (1:ℚ) ≤ x.den := by exact_mod_cast x.den_pos
  have e : (x.num:ℚ) < (↑(x.num.toNat + 1 : ℕ) : ℚ) := by
    exact_mod_cast (show x.num < (↑(x.num.toNat + 1 : ℕ) : ℤ) by omega)
  conv_lhs => rw [← Rat.num_div_den x]
  exact (div_lt_iff₀ (by linarith : (0:ℚ) < x.den)).mpr
    (e.trans_le (le_mul_of_one_le_right (Nat.cast_nonneg _) d))

theorem growth {x y c : ℚ} (hy : 0 ≤ y)
    (N : ℕ) (cap : ∀ m ≥ N, x^m ≤ c*y^m) : x ≤ y := by
  by_contra! less
  have pos := hy.trans_lt less
  by_cases zero : y = 0
  · have e := cap (N+1) (by omega)
    rw [zero,zero_pow (by omega),mul_zero] at e
    exact (pow_pos pos _).not_ge e
  have yp := lt_of_le_of_ne hy (Ne.symm zero)
  let u := x/y - 1
  have up : 0 < u := sub_pos.mpr ((lt_div_iff₀ yp).mpr (by rw [one_mul]; exact less))
  have grow (m : ℕ) : 1 + (m:ℚ)*u ≤ (x/y)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,Nat.cast_add,Nat.cast_one]
      have t := mul_le_mul_of_nonneg_right ih (div_pos pos yp).le
      rw [show x/y = 1+u by unfold u; ring] at t ⊢
      linarith only [t,mul_nonneg (Nat.cast_nonneg (α := ℚ) m) (sq_nonneg u)]
  obtain ⟨m,big⟩ := exceed (c/u)
  have ct := (div_lt_iff₀ up).mp big
  have q := cap (m+N) (by omega)
  have b : (x/y)^(m+N) ≤ c := by
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos yp _)).mpr q
  have a := (grow _).trans b
  rw [Nat.cast_add] at a
  linarith only [ct,a,mul_nonneg (Nat.cast_nonneg (α := ℚ) N) up.le]

variable {a b : ℕ}

theorem subsequence {d M : ℕ} (hd : 1 ≤ d) {x c : ℚ} (hc : 0 ≤ c)
    (codes : ∀ m ≥ M, ∃ B : Finset (W (d*m)), Contact399.Trifferent B ∧ x^m ≤ c * B.card)
    (bound : Bound free a b) : x * (b:ℚ)^d ≤ (a:ℚ)^d := by
  obtain ⟨K,N,upper⟩ := bound
  apply growth (pow_nonneg (Nat.cast_nonneg _) _) (c := c*(K:ℚ)) (M+N)
  intro m hm
  obtain ⟨B,tri,size⟩ := codes m (by omega)
  have big := Nat.mul_le_mul_right m hd
  rw [one_mul] at big
  have e : (B.card:ℚ) * (b:ℚ)^(d*m) ≤ (K:ℚ) * (a:ℚ)^(d*m) := by
    exact_mod_cast upper _ (show N ≤ d*m by omega) B tri trivial
  rw [mul_pow,← pow_mul,← pow_mul]
  apply (mul_le_mul_of_nonneg_right size (pow_nonneg (Nat.cast_nonneg _) _)).trans
  rw [mul_assoc,mul_assoc c]
  exact mul_le_mul_of_nonneg_left e hc

/-- Any unrestricted eventual exponential upper bound has base at least
the fourth root of 9/5, even using only the distance-constrained witnesses. -/
theorem lower_obstruction (bound : Bound free a b) : 9*b^4 ≤ 5*a^4 := by
  have e := subsequence (a := a) (b := b) (M := 0) (d := 4) (by decide) (x := 9/5)
    (c := 27/5) (by norm_num) (fun m _ => by
      obtain ⟨B,h,_,sz⟩ := Construction.separated_lower m
      exact ⟨B,h,by linarith only [sz]⟩) bound
  exact_mod_cast (show 9*(b:ℚ)^4 ≤ 5*(a:ℚ)^4 by linarith only [e])

namespace Margins

/-- A concrete remaining obligation for the preprint-based bound.
The sample space, weights and actual pools can vary with the length. -/
def Realized (k : ℕ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (w : Ω → ℚ)
    (pool : Ω → Finset (W (124*k))) (r : ℕ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ Counts k (avg w fun i => (pool i).card)
      (avg w fun i => (close r (pool i)).card) (avg w fun i => (bad r (pool i)).card)

theorem conditional_obstruction (counts : ∀ k ≥ 100000000000, Realized k)
    (bound : Bound free a b) : 11625790039 * b ≤ 10000000000 * a := by
  have e := subsequence (a := a) (b := b) (M := 100000000000) (d := 124) (by decide)
    (x := target^124) (c := 2) (by norm_num) (fun k hk => by
      obtain ⟨Ω,fin,ne,w,pool,r,hw,unit,est⟩ := counts k hk
      obtain ⟨_,B,_,h,_,sz⟩ := lower_transfer hk w hw unit pool r est
      exact ⟨B,h,by rw [← pow_mul]; exact sz⟩) bound
  rw [← mul_pow] at e
  have h := le_of_pow_le_pow_left₀ (by decide : (124:ℕ) ≠ 0) (Nat.cast_nonneg a) e
  unfold target at h
  exact_mod_cast (show 11625790039*(b:ℚ) ≤ 10000000000*(a:ℚ) by linarith only [h])

end Margins
end Contact399
