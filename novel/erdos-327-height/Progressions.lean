import Mathlib.Tactic.Ring

namespace Erdos327.Progressions

/-- A positive-start arithmetic progression contains a strictly ordered
forbidden pair whenever the multiplier times its start is even. -/
theorem conflict (k M a : ℕ) (hM : 0 < M) (ha : 0 < a) (hk : 2 ∣ k*a) :
    ∃ i j : ℕ, (a+M*i < a+M*j) ∧
      (a+M*i)+(a+M*j) ∣ k*(a+M*i)*(a+M*j) := by
  obtain ⟨b, hb⟩ := hk
  let x := (2*M+1)*a
  let y := (4*M+1)*x
  have hx : 0 < x := Nat.mul_pos (by omega) ha
  have hg : 0 < (4*M)*x := Nat.mul_pos (by omega) hx
  have hxy : x < y := by
    have e : y = x + (4*M)*x := by dsimp [y]; ring
    omega
  have ex : a + M*(2*a) = x := by dsimp [x]; ring
  have ey : a + M*(2*a+4*x) = y := by
    calc
      _ = (a+M*(2*a)) + (4*M)*x := by ring
      _ = y := by rw [ex]; dsimp [y]; ring
  refine ⟨2*a, 2*a+4*x, ?_⟩
  rw [ex, ey]
  refine ⟨hxy, (4*M+1)*b*x, ?_⟩
  calc
    k*x*y = ((2*M+1)*(k*a))*((4*M+1)*x) := by dsimp [x,y]; ring
    _ = (x+y)*((4*M+1)*b*x) := by rw [hb]; dsimp [y]; ring

theorem doubled (M a : ℕ) (hM : 0 < M) (ha : 0 < a) :
    ∃ i j : ℕ, (a+M*i < a+M*j) ∧
      (a+M*i)+(a+M*j) ∣ 2*(a+M*i)*(a+M*j) :=
  conflict 2 M a hM ha ⟨a,rfl⟩

theorem original_even (M a : ℕ) (hM : 0 < M) (ha : 0 < a) (he : 2 ∣ a) :
    ∃ i j : ℕ, (a+M*i < a+M*j) ∧
      (a+M*i)+(a+M*j) ∣ (a+M*i)*(a+M*j) := by
  simpa only [one_mul] using conflict 1 M a hM ha (by simpa only [one_mul] using he)

#print axioms conflict
#print axioms doubled
#print axioms original_even

end Erdos327.Progressions
