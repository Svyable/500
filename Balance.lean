module
public import Energy
@[expose] public section
open Finset
namespace Piles.Slice
variable {k : ℕ} {w : Idx k → ℤ} {S B A : ℤ}

theorem nonnegative (hw : ∀ i, 0 ≤ w i) (hs : 0 ≤ S) (cap : Cap w S) : 0 ≤ holes w S := by
  have h := area (ups w) (downs w) (covers w) (fun i => (w i:ℝ)) (S:ℝ)
    (fun i => by exact_mod_cast hw i) (by exact_mod_cast hs)
    (fun v hv => by exact_mod_cast cap v (.inl hv))
    (fun v hv => by exact_mod_cast cap v (.inr hv))
  unfold holes
  apply sub_nonneg.mpr
  exact_mod_cast h

theorem long_energy (hk : 0 < k) (hA : 2*A ≤ B) (bp : 0 ≤ B) (hs : S = k*B+A)
    (cap : Cap w S) (long : LongWord w) : B^2 ≤ 8*(k:ℤ)*energy w B := by
  obtain ⟨s,hc,hbig⟩ := long
  obtain ⟨u,hu,hn⟩ := exists_subset_card_eq (show k+1 ≤ s.card by omega)
  have hsum := cap u (hc.imp (fun h => h.sub hu) (fun h => h.sub hu))
  have ha : B^2 ≤ (2 * (∑ i ∈ u, (B-w i)))^2 := by
    rw [sum_sub_distrib,sum_const,hn,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact pow_le_pow_left₀ bp (by linarith) _
  have hb := sq_sum_le_card_mul_sum_sq (s := u) (f := fun i => B-w i)
  simp only [hn,Nat.cast_add,Nat.cast_one,sub_sq_comm B] at hb
  have hd : ∑ i ∈ u, (w i-B)^2 ≤ energy w B :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
  have hp : 0 ≤ energy w B := sum_nonneg fun _ _ => sq_nonneg _
  have hh := hb.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  linarith only [ha,hh,mul_nonneg (show 0 ≤ (k:ℤ)-1 by omega) hp]

theorem all_close (w : Idx k → ℤ) (bp : 0 < B)
    (he : 4*energy w B < B^2) (i : Idx k) : B ≤ 2*w i ∧ w i ≤ 2*B := by
  have h : (w i-B)^2 ≤ energy w B :=
    single_le_sum (f := fun j => (w j-B)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  constructor
  · by_contra! bad
    have ht := pow_le_pow_left₀ bp.le (show B ≤ 2*(B-w i) by omega) 2
    linarith
  · by_contra! bad
    have ht := pow_le_pow_left₀ bp.le (show B ≤ w i-B by omega) 2
    linarith [sq_nonneg B]

/-- All exponents are encoded by integer inequalities. -/
theorem scales {K m B : ℤ} (hk : 1 ≤ K) (hm : 8 ≤ m)
    (big : 4096*K^3*m^2 ≤ B) :
    0 < B ∧ 64*K^3 < B ∧ K^2 ≤ B/m ∧ 6*(B/m) < B ∧
      64*K^3*m ≤ B/m ∧ B ≤ 2*m*(B/m) ∧ m*(B/m) ≤ B := by
  have mp : 0 < m := by omega
  have kp : 0 < K := by omega
  have h1 : 1 ≤ K^2 := by nlinarith
  have h2 : K^2 ≤ K^3 := by linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg K)]
  have h3 : K^3 ≤ K^3*m := by linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ K^3 by positivity),h1,h2]
  have h4 : K^3*m ≤ K^3*m^2 := by
    linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ K^3*m by positivity),h3,h1,h2]
  have low : 64*K^3*m ≤ B/m := by
    apply (Int.le_ediv_iff_mul_le mp).mpr
    linarith
  have u := Int.emod_add_mul_ediv B m
  have v := Int.emod_lt_of_pos B mp
  have z := Int.emod_nonneg B mp.ne'
  have hi := mul_le_mul_of_nonneg_right hm (show 0 ≤ B/m by omega)
  have hh := mul_le_mul_of_nonneg_left (show 1 ≤ B/m by omega) mp.le
  constructor
  · omega
  refine ⟨by omega,by omega,?_,low,?_,by omega⟩ <;> linarith

theorem absorb {K m B T H E : ℤ} (hk : 1 ≤ K) (hm : 8 ≤ m) (root : K ≤ m^3)
    (big : 4096*K^3*m^2 ≤ B) (bp : 0 < B) (tp : 0 < T)
    (tlow : 64*K^3*m ≤ T) (thigh : m*T ≤ B)
    (ep : 0 ≤ E)
    (total : H+E ≤ B*K*K*(K-1)+3*B*K^2)
    (cost : B*K*K*(K-1)*T ≤ (T+2*K^2)*H+32*K^3*m*E+10*K^3*T^2)
    (long : B^2 ≤ 8*K*E) : False := by
  have kp : 0 < K := by omega
  have mp : 0 < m := by omega
  have hK : K^2 ≤ K^3 := by linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg K)]
  have hT : K^3 ≤ T := by
    linarith only [tlow,mul_le_mul_of_nonneg_right hm (show 0 ≤ K^3 by positivity),
      show 0 ≤ K^3 by positivity]
  have hH : H ≤ 3*B*K^3 := by
    linarith only [total,ep,mul_le_mul_of_nonneg_left hK bp.le]
  have small : 2*K^2*H ≤ 6*B*K^2*T := by
    linarith only [mul_le_mul_of_nonneg_left hH (sq_nonneg K),
      mul_le_mul_of_nonneg_left hT (show 0 ≤ B*K^2 by positivity)]
  have reduced : E ≤ 18*B*K^2+20*K^3*T := by
    apply le_of_mul_le_mul_right _ tp
    linarith only [cost,small,mul_le_mul_of_nonneg_right total tp.le,
      mul_le_mul_of_nonneg_right tlow ep]
  have ub : B*m ≤ 144*K^3*m+160*K^4 := by
    apply le_of_mul_le_mul_left _ bp
    linarith only [mul_le_mul_of_nonneg_left long mp.le,
      mul_le_mul_of_nonneg_left reduced (show 0 ≤ K*m by positivity),
      mul_le_mul_of_nonneg_left thigh (show 0 ≤ K^4 by positivity)]
  have m3 : m ≤ m^3 := by nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ m^2 by nlinarith) mp.le]
  have kg : 0 < K^3*m := by positivity
  linarith only [ub,mul_le_mul_of_nonneg_right big mp.le,
    mul_le_mul_of_nonneg_left root (show 0 ≤ K^3 by positivity),
    mul_le_mul_of_nonneg_left m3 (show 0 ≤ K^3 by positivity),kg]

#print axioms absorb
end Piles.Slice
