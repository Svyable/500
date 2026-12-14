import Pack
open Finset
namespace Atlas213

/-- A packing of size P and a matching gain bound give the entire middle interval. -/
theorem envelope {m n k : ℕ} (hk : k+1 < m) (b P : ℤ)
    (W : MatrixCounts (Fin m)) (nn : ∀ e ∈ univ.powersetCard k, 0 ≤ W e)
    (cap : ∀ t ∈ univ.powersetCard (k+1), level t k W ≤ b)
    (sz : level univ k W = P)
    (hn : P ≤ n) (hl : (n:ℤ) ≤ b*m.choose (k+1))
    (upper : ∀ F : MatrixCounts (Fin m), Feasible univ (k+1) b F → cols univ F = n →
      ((m:ℤ)-(k+1))*(ones univ F - ((m:ℤ)-(k+1))*n)+n ≤ b*m.choose (k+1) →
      ones univ F - ((m:ℤ)-(k+1))*n ≤ P) :
    Exact m n k b (((m:ℤ)-(k+1))*n + min P ((b*m.choose (k+1)-n)/((m:ℤ)-(k+1)))) := by
  have pos : 0 < (m:ℤ)-(k+1) := by omega
  have hcard : k+1 < (univ : Finset (Fin m)).card := by simpa using hk
  apply transfer hk
  · intro F ok c
    have t := incidence univ (k+1) hcard b F ok ((m:ℤ)-(k+1)) (by omega)
      (by rw [card_fin]; omega)
    rw [card_fin,c] at t
    push_cast at t
    have u := upper F ok c t
    have hi : ones univ F - ((m:ℤ)-(k+1))*n ≤ (b*m.choose (k+1)-n)/((m:ℤ)-(k+1)) := by
      rw [Int.le_ediv_iff_mul_le pos,mul_comm]
      linarith only [t]
    exact sub_le_iff_le_add'.mp (le_min u hi)
  · have pp : 0 ≤ P := by rw [← sz]; exact sum_nonneg nn
    let p := min P ((b*m.choose (k+1)-n)/((m:ℤ)-(k+1)))
    have np : 0 ≤ p := le_min pp (Int.ediv_nonneg (by omega) pos.le)
    have pw : p ≤ P := min_le_left _ _
    have room : ((m:ℤ)-(k+1))*p+n ≤ b*m.choose (k+1) := by
      rw [← le_sub_iff_add_le,mul_comm,← Int.le_ediv_iff_mul_le pos]
      exact min_le_right _ _
    have h := fill univ k hcard b W nn cap n p np (pw.trans hn) (by rw [sz]; exact pw)
      (by rw [card_fin]; exact room)
    rw [card_fin] at h
    exact h

end Atlas213
