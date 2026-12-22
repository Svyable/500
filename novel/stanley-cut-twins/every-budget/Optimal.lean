import Init
namespace BridgeCost

/-- k = cuts + 2. Cost is 3 times rooted order minus one, or
3 times ordinary order plus two at a final bridge. -/
inductive Build : Nat → Nat → Prop where
  | two : Build 2 8
  | three : Build 3 17
  | four : Build 4 32
  | mix {i j a b} : Build i a → Build j b → Build (i+j) (2*a+2*b)

variable {k g : Nat}

private theorem basic (t : Build k g) :
    2 ≤ k ∧ 8*k ≤ g+8 ∧ 9*k ≤ g+10 ∧ 15*k ≤ g+28 := by
  induction t <;> omega

/-- Every parenthesization satisfies both supporting lines at every scale. -/
theorem support (t : Build k g) (r : Nat) :
    9*k*2^r ≤ g+10*(2^r)^2 ∧ 15*k*2^r ≤ g+28*(2^r)^2 := by
  induction r generalizing k g with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one, Nat.one_pow]
    exact (basic t).2.2
  | succ r ih =>
    have pos : 0 < 2^r := Nat.two_pow_pos r
    have sq : 2^r ≤ (2^r)^2 := by
      simpa [Nat.pow_two] using Nat.mul_le_mul_left (2^r) pos
    have strong : 2^r = 1 ∨ 2*2^r ≤ (2^r)^2 := by
      by_cases he : 2^r = 1
      · exact .inl he
      · exact .inr (by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega))
    have mul : (2^r*2)^2 = 4*(2^r)^2 := by grind
    cases t with
    | mix l h =>
      have := ih l
      have := ih h
      simp only [Nat.pow_succ, mul]
      grind
    | _ =>
      simp only [Nat.pow_succ, mul]
      grind

/-- Adjacent seed costs interpolate exactly on every dyadic interval. -/
theorem attain {x a p q : Nat} (lo : Build x a) (hi : Build (x+1) (a+p))
    (line : a+q = p*x) (r k : Nat) (l : x*2^r ≤ k) (h : k ≤ (x+1)*2^r) :
    ∃ g, Build k g ∧ g+q*(2^r)^2 = p*k*2^r := by
  induction r generalizing k with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one, Nat.one_pow] at *
    rcases show k = x ∨ k = x+1 by omega with rfl|rfl
    · exact ⟨_,lo,line⟩
    · exact ⟨_,hi,by rw [Nat.mul_add, Nat.mul_one]; omega⟩
  | succ r ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc] at l h
    obtain ⟨a₁,h₁,e₁⟩ := ih (k/2) (by omega) (by omega)
    obtain ⟨a₂,h₂,e₂⟩ := ih (k-k/2) (by omega) (by omega)
    have s : k/2 + (k-k/2) = k := by omega
    have t := Build.mix h₁ h₂
    rw [s] at t
    refine ⟨_,t,?_⟩
    rw [Nat.pow_succ]
    calc
      _ = 2*(a₁+q*(2^r)^2) + 2*(a₂+q*(2^r)^2) := by grind
      _ = p*(k/2+(k-k/2))*(2^r*2) := by rw [e₁,e₂]; grind
      _ = _ := by simp only [s, Nat.pow_succ]

/-- The exact optimum among recursive mixes, including all uneven splits. -/
theorem optimal (r k : Nat) (l : 2*2^r ≤ k) (h : k ≤ 4*2^r) :
    ∃ g, Build k g ∧ (∀ b, Build k b → g ≤ b) ∧
      g + (if k ≤ 3*2^r then 10 else 28)*(2^r)^2 =
        (if k ≤ 3*2^r then 9 else 15)*k*2^r := by
  by_cases m : k ≤ 3*2^r
  · obtain ⟨g,t,e⟩ := attain (p:=9) (q:=10) .two .three rfl r k l m
    refine ⟨g,t,fun b u => ?_,by simpa [m] using e⟩
    have := (support u r).1
    omega
  · obtain ⟨g,t,e⟩ := attain (p:=15) (q:=28) .three .four rfl r k (by omega) h
    refine ⟨g,t,fun b u => ?_,by simpa [m] using e⟩
    have := (support u r).2
    omega

end BridgeCost
#print axioms BridgeCost.optimal
