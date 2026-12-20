import Coupled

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

example {a b c d m p r n k f g : Nat}
    (hp : 1 < p ∧ ∀ t, t ∣ p → t = 1 ∨ t = p) (hp2 : 2 < p) (hn : 0 < n)
    (hr : 1 < r ∧ ∀ t, t ∣ r → t = 1 ∨ t = r) (hr2 : 2 < r) (hk : 0 < k)
    (hm : 3*m-2 = p^n*f) (ht : 3*m+2 = r^k*g)
    (small : 8*(Nat.lcm f g)^4 < m)
    (h : 0 < a ∧ a ≤ b ∧ b ≤ m ∧ a*a+b*b+m*m = 3*m*a*b)
    (j : 0 < c ∧ c ≤ d ∧ d ≤ m ∧ c*c+d*d+m*m = 3*m*c*d) :
    a = c ∧ b = d :=
  unique_coupled hp hp2 hn hr hr2 hk hm ht small h j

set_option maxRecDepth 64000 in
set_option maxHeartbeats 16000000 in
theorem instanceCoupled {a b : Nat} (h : Triple a b 48928105) : a = 433 ∧ b = 37666 :=
  unique_coupled (p := 11291101) (r := 146784317) (n := 1) (k := 1) (f := 13) (g := 1)
    (certify (k := 3360) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide)
    (certify (k := 12116) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (by decide) (by decide) (by decide) h (by unfold Triple; decide)

#print axioms Markov.collision_bound
#print axioms Markov.unique_coupled
#print axioms instanceCoupled

private theorem prime_eq {p t : Nat} (hp : Prime p) (ht : Prime t) (h : p ∣ t) : p = t :=
  (ht.2 p h).resolve_left (by have := hp.1; omega)

/-- A real Markov triple outside the coupled size test for every choice of powers. -/
theorem coverage_limit : Triple 1 10946 28657 ∧
    ∀ p r n k f g : Nat, Prime p → Prime r → 0 < n → 0 < k →
    3*28657-2 = p^n*f → 3*28657+2 = r^k*g → 28657 ≤ 8*(Nat.lcm f g)^4 := by
  refine ⟨by unfold Triple; decide, ?_⟩
  intro p r n k f g _ hr _ hk hm ht
  have rd : r ∣ 149*577 := by
    have h : r ∣ r^k := by simpa using Nat.pow_dvd_pow r (show 1 ≤ k from hk)
    exact Nat.dvd_trans h ⟨g,ht⟩
  have casesR : r = 149 ∨ r = 577 :=
    (splitPrime hr rd).imp
      (prime_eq hr (certify (k := 12) (by decide) (by decide) (by decide +kernel)))
      (prime_eq hr (certify (k := 24) (by decide) (by decide) (by decide +kernel)))
  have one : k = 1 := by
    by_cases h : 2 ≤ k
    · have bad : r^2 ∣ 149*577 := Nat.dvd_trans (Nat.pow_dvd_pow r h) ⟨g,ht⟩
      exfalso
      rcases casesR with rfl|rfl <;> revert bad <;> decide
    · omega
  subst k
  have big : 149 ≤ g := by rcases casesR with rfl|rfl <;> simp at ht <;> omega
  have pos : 0 < f := by
    by_cases e : f = 0
    · subst f; simp at hm
    · omega
  have large := Nat.le_trans big (Nat.le_of_dvd (Nat.lcm_pos pos (by omega)) (Nat.dvd_lcm_right f g))
  exact Nat.le_trans (by decide : 28657 ≤ 8*149^4) (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left large 4))

#print axioms coverage_limit
