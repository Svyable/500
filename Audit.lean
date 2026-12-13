module

public import Zaremba

@[expose] public section

/-! Independent statement check via all iterates of Euclidean division. -/
namespace ProofAtlas500.Audit
open ProofAtlas500.Zaremba

/-- Stop at zero remainder. -/
def step (v : ℕ × ℕ) : ℕ × ℕ :=
  if v.2 = 0 then v else (v.2, v.1 % v.2)

private theorem occurs (i q a : ℕ) :
    let v := (step^[i]) (q,a)
    v.2 ≠ 0 → v.1 / v.2 ∈ quotients q a := by
  induction i generalizing q a with
  | zero =>
    intro v hv
    change a ≠ 0 at hv
    rw [quotients,ite_eq_right hv]
    exact List.mem_cons_self
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : a = 0
    · rw [show step (q,a) = (q,a) by simp [step,h]]
      exact ih q a
    rw [show step (q,a) = (a,q%a) by simp [step,h],quotients,ite_eq_right h]
    intro v hv
    exact List.mem_cons_of_mem _ (ih a (q%a) hv)

private theorem check {q k : ℕ} (h : Bound q k) :
    ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ Nat.gcd a q = 1 ∧ ∀ i : ℕ,
      let v := (step^[i]) (q,a)
      v.2 ≠ 0 → v.1 / v.2 ≤ k := by
  obtain ⟨a,ha,lt,co,ok⟩ := h
  exact ⟨a,ha,lt,co,fun i hv => ok _ (occurs i q a hv)⟩

theorem radical_exact (q : ℕ) (hq : 2 ≤ q)
    (h₂ : ∀ n : ℕ, q ≠ 2^n) (h₃ : ∀ n : ℕ, q ≠ 3^n) :
    ∃ a : ℕ, 1 ≤ a ∧ a < q ∧ Nat.gcd a q = 1 ∧ ∀ i : ℕ,
      let v := (step^[i]) (q,a)
      v.2 ≠ 0 → v.1 / v.2 ≤ (∏ p ∈ q.primeFactors, p) - 1 :=
  check (shulga q hq h₂ h₃)

theorem eleven_exact (n : ℕ) (hn : 1 ≤ n) :
    ∃ a : ℕ, 1 ≤ a ∧ a < 11^n ∧ Nat.gcd a (11^n) = 1 ∧ ∀ i : ℕ,
      let v := (step^[i]) (11^n,a)
      v.2 ≠ 0 → v.1 / v.2 ≤ 10 :=
  check (eleven_all n hn)

theorem five_exact (p c j : ℕ) (hc : 1 ≤ c)
    (hp : (p = 7 ∧ c ≤ 68) ∨ (p = 11 ∧ c ≤ 56)) :
    ∃ a : ℕ, 1 ≤ a ∧ a < p^(c*2^j) ∧ Nat.gcd a (p^(c*2^j)) = 1 ∧ ∀ i : ℕ,
      let v := (step^[i]) (p^(c*2^j),a)
      v.2 ≠ 0 → v.1 / v.2 ≤ 5 := by
  apply check
  rcases hp with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact seven_towers c j hc h
  · exact eleven_towers c j hc h

#print axioms radical_exact
#print axioms eleven_exact
#print axioms five_exact
end ProofAtlas500.Audit
