import Runner

-- Independent statement using the actual four speeds and every integer lift.
private def good (q p d t : ℝ) :=
  ∀ v : ℝ, v = q ∨ v = p-q ∨ v = p ∨ v = p+q → ∀ z : ℤ, d ≤ |v*t-z|

private theorem checkStatement (s k : ℕ) (hk : 0 < k) (lt : 8*k < 4*s+3)
    (cop : Nat.Coprime (4*s+3) (8*k)) :
    let p : ℝ := 4*s+3
    let q : ℝ := 8*k
    let d : ℝ := (2*(s+k)+1)/(8*(s+k)+6)
    (∃ t, good q p d t) ∧ ∀ r t, good q p r t → r ≤ d := by
  obtain ⟨⟨t,a,b,c,e⟩,u⟩ := Runner.family s k hk lt cop
  refine ⟨⟨t, ?_⟩, ?_⟩
  · rintro v (rfl | rfl | rfl | rfl)
    · exact a
    · exact b
    · exact c
    · exact e
  · intro r t h
    exact u r t ⟨h _ (.inl rfl), h _ (.inr (.inl rfl)),
      h _ (.inr (.inr (.inl rfl))), h _ (.inr (.inr (.inr rfl)))⟩

example : Runner.Exact 16 19 (13/54) := by
  have h := Runner.family 4 2 (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

example : Runner.Exact 8 11 (7/30) := Runner.counterexample.1

#print axioms checkStatement
#print axioms Runner.family
#print axioms Runner.familyCounterexamples
#print axioms Runner.fanSun
#print axioms Runner.offSpectrum
#print axioms Runner.atlasFamily
#print axioms Runner.counterexample

private theorem checkOdd (P Q : ℕ) (hp : P % 2 = 1) (hq : Q % 2 = 1)
    (lt : Q < P) (cop : Nat.Coprime P Q) :
    ∃ L : ℕ, (L = 2*P+Q ∨ L = P+2*Q ∨ L = 2*P-Q) ∧ L % 4 = 1 ∧
      (∀ n : ℕ, (n = 2*P+Q ∨ n = P+2*Q ∨ n = 2*P-Q) → n % 4 = 1 → n ≤ L) ∧
      (∃ t, good Q P (((L/4 : ℕ) : ℝ)/L) t) ∧
      ∀ r t, good Q P r t → r ≤ ((L/4 : ℕ) : ℝ)/L := by
  obtain ⟨L,⟨s,res⟩,best,⟨t,a,b,c,e⟩,u⟩ := Runner.oddSpectrum P Q hp hq lt cop
  refine ⟨L,s,res,fun n hn hr => best n ⟨hn,hr⟩,⟨t,?_⟩,?_⟩
  · rintro v (rfl | rfl | rfl | rfl)
    · exact a
    · exact b
    · exact c
    · exact e
  · intro r t h
    exact u r t ⟨h _ (.inl rfl), h _ (.inr (.inl rfl)),
      h _ (.inr (.inr (.inl rfl))), h _ (.inr (.inr (.inr rfl)))⟩

#print axioms checkOdd
#print axioms Runner.oddExact
#print axioms Runner.oddSpectrum

example : Runner.Exact 3 5 (3/13) := by
  have h := Runner.oddExact 5 3 13 (by decide) (by decide) (by decide) (by decide)
    (by unfold Runner.Eligible; omega) (by unfold Runner.Eligible; intro n hn; omega)
  norm_num at h ⊢
  exact h

example : Runner.Exact 5 7 (4/17) := by
  have h := Runner.oddExact 7 5 17 (by decide) (by decide) (by decide) (by decide)
    (by unfold Runner.Eligible; omega) (by unfold Runner.Eligible; intro n hn; omega)
  norm_num at h ⊢
  exact h

example : Runner.Exact 1 5 (2/9) := by
  have h := Runner.oddExact 5 1 9 (by decide) (by decide) (by decide) (by decide)
    (by unfold Runner.Eligible; omega) (by unfold Runner.Eligible; intro n hn; omega)
  norm_num at h ⊢
  exact h

#print axioms Runner.oddCollision
#print axioms Runner.noThree
#print axioms Runner.sharpTwo
