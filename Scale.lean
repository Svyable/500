module
public import Power
@[expose] public section
namespace Piles.Slice
variable {K B A S H E T V G : ℤ}

def fine (K B E : ℤ) := 262144*(K^2+E/B+1)

theorem fine_bounds (hk : 1 ≤ K) (big : 1073741824*K^3 ≤ B)
    (ep : 0 ≤ E) (ub : E ≤ 3*B*K^3) :
    2*K^2 ≤ fine K B E ∧ 6*fine K B E < B ∧
      fine K B E*B ≤ 262144*(2*B*K^2+E) ∧
      262144*(B*K^2+E) ≤ fine K B E*B := by
  have kp : 0 < K := by omega
  have bp : 0 < B := by linarith only [big,show 0 < K^3 by positivity]
  have h1 : 1 ≤ K^2 := by nlinarith
  have h2 : K^2 ≤ K^3 := by linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg K)]
  have lo := Int.ediv_nonneg ep bp.le
  have hi : E/B ≤ 3*K^3 := by
    apply le_of_mul_le_mul_right _ bp
    linarith only [ub,Int.emod_add_mul_ediv E B,Int.emod_nonneg E bp.ne']
  unfold fine
  refine ⟨?_,?_,?_,?_⟩
  · linarith
  · linarith
  · linarith only [mul_le_mul_of_nonneg_left h1 bp.le,Int.emod_add_mul_ediv E B,
      Int.emod_nonneg E bp.ne']
  · linarith only [Int.emod_add_mul_ediv E B,Int.emod_lt_of_pos E bp]

theorem refine_estimate (hk : 1 ≤ K) (bp : 0 < B)
    (hs : S = K*B+A) (ha : 0 ≤ A) (ak : A ≤ K^2) (hg : G ≤ 2*K^2)
    (ub : H ≤ 3*B*K^3) (ep : 0 ≤ E)
    (tl : 262144*(B*K^2+E) ≤ T*B)
    (cost : S*(B*V) ≤ S*(4*B*A+12*B*G) + 16384*(B*H+8*K*B*E)) :
    V ≤ T := by
  have kp : 0 < K := by omega
  have sp : 0 < S := by rw [hs]; positivity
  have sb : K*B ≤ S := by omega
  apply le_of_mul_le_mul_left _ (show 0 < S*B by positivity)
  linarith only [cost,mul_le_mul_of_nonneg_left tl sp.le,
    mul_le_mul_of_nonneg_left ak (show 0 ≤ S*B by positivity),
    mul_le_mul_of_nonneg_left hg (show 0 ≤ S*B by positivity),
    mul_le_mul_of_nonneg_left ub bp.le,
    mul_le_mul_of_nonneg_right sb (show 0 ≤ B*K^2 by positivity),
    mul_le_mul_of_nonneg_right sb ep,mul_nonneg sp.le ep,show 0 ≤ S*B*K^2 by positivity]

theorem cubic_absorb (hk : 1 ≤ K) (big : 1073741824*K^3 ≤ B)
    (bp : 0 < B) (ep : 0 ≤ E) (ub : H ≤ 3*B*K^3)
    (total : H+E ≤ B*K*K*(K-1)+3*B*K^2)
    (tu : T*B ≤ 262144*(2*B*K^2+E))
    (cost : B*K*K*(K-1)*B ≤ (B+32*K^2)*H+4096*K^3*E+10*K^3*T*B)
    (long : B^2 ≤ 8*K*E) : False := by
  have kp : 0 < K := by omega
  have small : E ≤ 8*B*K^2 := by
    apply le_of_mul_le_mul_right _ bp
    linarith only [cost,mul_le_mul_of_nonneg_right total bp.le,
      mul_le_mul_of_nonneg_left ub (sq_nonneg K),
      mul_le_mul_of_nonneg_left tu (show 0 ≤ K^3 by positivity),
      mul_le_mul_of_nonneg_right big ep,
      mul_le_mul_of_nonneg_right big (show 0 ≤ B*K^2 by positivity),
      show 0 ≤ B*K^5 by positivity, show 0 ≤ K^3*E by positivity]
  linarith only [long,mul_le_mul_of_nonneg_left small kp.le,
    mul_le_mul_of_nonneg_right big bp.le,show 0 < B*K^3 by positivity]
#print axioms cubic_absorb
end Piles.Slice
