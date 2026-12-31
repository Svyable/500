import Gap

namespace Straus

/-- Exactly which inputs in this residue class attain the boundary, without assuming infinitely
many primes represented by the quadratic. -/
theorem equality (p : ℕ) (hr : p%24 = 1) :
    (∃ x y z, Solution p x y z ∧ 23*(p+1-2*x)^2 = 22*(p+1)) ↔
    ∃ u : ℕ, p+1 = 506*u^2 := by
  constructor
  · rintro ⟨x,y,z,_,eq⟩
    let a := p+1-2*x
    change 23*a^2 = 22*(p+1) at eq
    have d2 : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ a^2 by omega)
    have d11 : 11 ∣ a := (show Nat.Prime 11 by norm_num).dvd_of_dvd_pow
      (show 11 ∣ a^2 by omega)
    obtain ⟨u,hu⟩ : 22 ∣ a := by omega
    rw [hu] at eq
    exact ⟨u,by linarith only [eq]⟩
  rintro ⟨u,hu⟩
  let x := 253*u^2-11*u
  let y := 253*u^2+11*u
  let w := (23*p+1)/4
  have up : 0 < u := by
    by_contra! b
    rw [show u = 0 by omega] at hu
    omega
  have xp : 0 < x := by
    unfold x
    have : 11*u < 253*u^2 := by nlinarith [Nat.mul_le_mul_left u up]
    omega
  have ex : x+11*u = 253*u^2 := by unfold x at *; omega
  have ey : y = 253*u^2+11*u := rfl
  have sum : x+y = p+1 := by omega
  have diff : x+22*u = y := by omega
  have prod : 4*x*y+484*u^2 = (p+1)^2 := by
    linarith only [congrArg (· ^ 2) sum, congrArg (· ^ 2) diff, congrArg (· * x) diff]
  have hw : 4*w = 23*p+1 := by unfold w; omega
  have wp : 1 ≤ w := by omega
  have mult : 23*x*y = w*(x+y) := by
    linarith only [prod,hu,congrArg (· * (p+1)) hw,congrArg (w * ·) sum]
  refine ⟨x,y,p*w,⟨xp,by omega,?_,?_⟩,?_⟩
  · have := Nat.mul_le_mul_left p wp
    omega
  · linarith only [congrArg (· * (p*x*y)) hw, congrArg (· * (p^2)) mult]
  · rw [show p+1-2*x = 22*u by omega]
    linarith only [hu]

end Straus
