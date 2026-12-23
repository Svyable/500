module
public import Replace
@[expose] public section
namespace Piles

/-- With j = k-1 and t = floor((j-2)/2), exchange t² cheap cells for
(t+2)² cells. The lost rounding term is bounded by three times the base. -/
theorem corner_growth (j t : ℕ) (ht : 64 ≤ t)
    (hlo : 2*t+2 ≤ j) (hhi : j ≤ 2*t+3)
    {b : ℤ} (uniform : Uniform (j+1) b) :
    (t:ℤ)^3 < 64*b := by
  let T := (t:ℤ)
  let J := (j:ℤ)
  let F := T^2 / 16
  let D := (T+2)*F
  let E := T*F-2
  have ht0 : 64 ≤ T := by dsimp [T]; omega
  have hj0 : 2*T+2 ≤ J := by dsimp [T,J]; omega
  have hj1 : J ≤ 2*T+3 := by dsimp [T,J]; omega
  have ts : 64*T ≤ T^2 := by nlinarith
  have fl : T^2-15 ≤ 16*F := by unfold F; omega
  have fu : 16*F ≤ T^2 := by unfold F; omega
  have fbig : 3*T ≤ F := by omega
  have tf : 3*T^2 ≤ T*F := by nlinarith
  have ed : T+2 ≤ E := by unfold E; omega
  have dd : J ≤ D := by unfold D; linarith only [hj1,tf,fbig,ht0,ts]
  have sep : E+(T+2) ≤ D-J := by unfold E D; linarith only [hj1,fbig,ht0]
  have bill : (T+2)*E + tri (t+2) ≤ T*D + tri t := by
    have h1 := twice (show 0 < t by omega)
    have h2 := twice (show 0 < t+2 by omega)
    push_cast at h2
    unfold E D T
    linarith only [h1,h2]
  have win : J*D+tri j ∈ budgets (j+1)
      (J*J*D-T*T*(D-J+T)+(T+2)*(T+2)*E) := by
    have hp := replace_corner (j := j) (t := t) (q := t+2) (by omega) (by omega)
      (by nlinarith) D E dd (by push_cast; exact ed) (by push_cast; exact sep)
      (by push_cast; exact bill)
    push_cast at hp
    exact hp
  have paid : 3*D+2*(T+2)^2 ≤ T^2*(J-T) := by
    have h1 := mul_le_mul_of_nonneg_left fu (show 0 ≤ T+2 by omega)
    have h2 := mul_le_mul_of_nonneg_left hj0 (sq_nonneg T)
    have h3 := mul_le_mul_of_nonneg_right ht0 (sq_nonneg T)
    unfold D
    linarith only [h1,h2,h3,ts,ht0]
  have mass : (J+1)*J*D ≤ J*J*D-T*T*(D-J+T)+(T+2)*(T+2)*E := by
    have lim := mul_le_mul_of_nonneg_right hj1 (show 0 ≤ D by omega)
    unfold D at paid lim ⊢
    unfold E
    linarith only [paid,lim]
  by_contra! bad
  change 64*b ≤ T^3 at bad
  have dbl : T^3 ≤ 32*D := by
    have h1 := mul_le_mul_of_nonneg_left fl (show 0 ≤ T by omega)
    have h2 := mul_le_mul_of_nonneg_right ht0 (sq_nonneg T)
    unfold D
    linarith only [h1,h2,fbig,ts,ht0]
  have need : (J+1)*(J+1)*b ≤ (J+1)*J*D := by
    have g : (J+1)*b ≤ J*D := by
      have hh := mul_le_mul_of_nonneg_left (show 2*b ≤ D by omega) (show 0 ≤ J+1 by omega)
      have hm := mul_nonneg (show 0 ≤ J-1 by omega) (show 0 ≤ D by omega)
      linarith only [hh,hm]
    linarith only [mul_le_mul_of_nonneg_left g (show 0 ≤ J+1 by omega)]
  have hl := threshold_test (N := J*J*D-T*T*(D-J+T)+(T+2)*(T+2)*E)
    (Nat.succ_pos j) uniform (by push_cast; exact need.trans mass) win
  have triK : tri (j+1) = tri j + j := by rw [tri,tri,Fin.sum_univ_castSucc]; simp
  rw [triK] at hl
  push_cast at hl
  have hjp : 0 < J := by omega
  dsimp [J] at *
  linarith only [hl,mass,hjp,sq_nonneg (j:ℤ)]

theorem cubic_lower (k : ℕ) (hk : 131 ≤ k) {b : ℤ} (h : Uniform k b) :
    ((↑((k-3)/2) : ℤ)^3) < 64*b := by
  cases k with
  | zero => omega
  | succ j => exact corner_growth j ((j+1-3)/2) (by omega) (by omega) (by omega) h

#print axioms cubic_lower
end Piles
