import Markov

open Markov

-- Expand the definitions independently in the target.
example {a b c d m p n : Nat}
    (hp : 1 < p ∧ ∀ r, r ∣ p → r = 1 ∨ r = p) (hp2 : 2 < p) (hn : 0 < n)
    (hd : p^n ∣ 3*m-2)
    (large : 3*m-2 ≤ 5*p^n ∨ 4*(3*m-2) ≤ 15*min a c*p^n)
    (h : 0 < a ∧ a ≤ b ∧ b ≤ m ∧ a*a+b*b+m*m = 3*m*a*b)
    (g : 0 < c ∧ c ≤ d ∧ d ≤ m ∧ c*c+d*d+m*m = 3*m*c*d) :
    a = c ∧ b = d :=
  unique_scaled hp hp2 hn hd large h g

private def trial (p : Nat) : Nat → Bool
  | 0 => true
  | k+1 => p % (k+2) != 0 && trial p k

private theorem test {p k : Nat} (h : trial p k = true) {d : Nat}
    (lo : 2 ≤ d) (hi : d ≤ k+1) : ¬ d ∣ p := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp [trial] at h
    by_cases e : d = k+2
    · subst d
      exact fun hd => h.1 (Nat.mod_eq_zero_of_dvd hd)
    · exact ih h.2 (by omega)

private theorem certify {p k : Nat} (hp : 1 < p) (hs : p < (k+2)*(k+2))
    (h : trial p k = true) : Prime p := by
  refine ⟨hp, ?_⟩
  intro d hd
  obtain ⟨e,he⟩ := hd
  have pd : 0 < d := by cases d <;> simp_all
  have pe : 0 < e := by cases e <;> simp_all
  by_cases a : d = 1
  · exact .inl a
  by_cases b : e = 1
  · simp_all
  have hd' : k+2 ≤ d := by
    apply Nat.le_of_not_gt
    intro lt
    exact test h (d := d) (by omega) (by omega) ⟨e,he⟩
  have he' : k+2 ≤ e := by
    apply Nat.le_of_not_gt
    intro lt
    exact test h (d := e) (by omega) (by omega) ⟨d, by rw [Nat.mul_comm, ← he]⟩
  have := Nat.mul_le_mul hd' he'
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem instanceFive {a b : Nat} (h : Triple a b 13782649) : a = 34 ∧ b = 135137 :=
  unique (p := 8269589) (n := 1)
    (certify (k := 2875) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide) h (by unfold Triple; decide)

#print axioms Markov.unique
#print axioms Markov.unique_scaled
#print axioms instanceFive
