import Barrier

namespace PrimePatterns.Selection
open Finset

def Near (U : TestSeq) (P : ℕ → Prop) (p q : ℕ) : Prop :=
  ∀ L, ∃ k ≥ L, ∃ x : ℕ, q * toll (U k) (fun a => ¬ P (x+a)) < p*k

def TwinsIn (P : ℕ → Prop) : Prop :=
  ∀ N : ℕ, ∃ z ≥ N, P z ∧ P (z+2)

theorem subcritical {p q : ℕ} (hlt : 2*p < q) (e : ℕ → ℕ)
    (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    ∃ U : TestSeq, (∃ K, ∀ k ≥ K, Fits e k (U k)) ∧ TestsAll U ∧
      ∀ P, Near U P p q → TwinsIn P := by
  obtain ⟨U,hf,hg,hpair⟩ := boost (pair_admissible (d := 2) (by decide)) q e growth
  refine ⟨U,hf,guarded_iff hf hg,?_⟩
  rw [show ({0,2} : Finset ℕ).card = 2 by decide] at hpair
  have hs : (q*2+2)*p ≤ q*q := by
    have h := Nat.mul_le_mul_left q (show 2*p+1 ≤ q from hlt)
    rw [Nat.mul_succ,← Nat.mul_assoc] at h
    rw [Nat.add_mul]
    omega
  intro P hn N
  obtain ⟨K,hK⟩ := hpair N
  obtain ⟨k,hk,x,hx⟩ := hn K
  by_contra! hno
  have low : q*k ≤ (q*2+2)*toll (U k) (fun a => ¬ P (x+a)) := by
    apply hK k hk
    intro z hz
    by_cases h : P (x+z)
    · refine ⟨2,by simp,?_⟩
      rw [← Nat.add_assoc]
      exact hno (x+z) (by omega) h
    · exact ⟨0,by simp,by simpa using h⟩
  have bad := Nat.mul_lt_mul_of_pos_left hx (by omega : 0 < q*2+2)
  apply bad.not_ge
  calc
    (q*2+2)*(p*k) = (q*2+2)*p*k := (Nat.mul_assoc _ _ _).symm
    _ ≤ q*q*k := Nat.mul_le_mul_right _ hs
    _ = q*(q*k) := Nat.mul_assoc _ _ _
    _ ≤ q*((q*2+2)*toll (U k) (fun a => ¬ P (x+a))) := Nat.mul_le_mul_left _ low
    _ = _ := Nat.mul_left_comm _ _ _

/-- Exact threshold for the implication uniformly over all targets.
The sequence may depend on the requested fraction, never on P. -/
theorem threshold_iff (p q : ℕ) (hq : 0 < q) (e : ℕ → ℕ)
    (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    (∃ U : TestSeq, (∃ K, ∀ k ≥ K, Fits e k (U k)) ∧ TestsAll U ∧
      ∀ P, Near U P p q → TwinsIn P) ↔ 2*p < q := by
  refine ⟨?_,fun h => subcritical h e growth⟩
  rintro ⟨U,hf,hu,ht⟩
  by_contra! h
  obtain ⟨P,hno,_,K,hK⟩ := half_impossible hf hu
  have hn : Near U P p q := by
    intro L
    let k := K+L
    obtain ⟨x,hx⟩ := hK k (by unfold k; omega)
    let t := toll (U k) (fun a => ¬ P (x+a))
    have hl : 2*t < k := hx.1
    refine ⟨k,by unfold k; omega,x,?_⟩
    calc
      q*t ≤ 2*p*t := Nat.mul_le_mul_right _ h
      _ = p*(2*t) := by ac_rfl
      _ < p*k := Nat.mul_lt_mul_of_pos_left hl (by omega)
  obtain ⟨z,_,hz,hz'⟩ := ht P hn 0
  exact hno z hz hz'

theorem prime_test {p q : ℕ} (hlt : 2*p < q) (e : ℕ → ℕ)
    (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    ∃ U : TestSeq, (∃ K, ∀ k ≥ K, Fits e k (U k)) ∧ TestsAll U ∧
      ((∀ L, ∃ k ≥ L, ∃ x, q * (misses (U k) x).card < p*k) → PrimePairs 2) := by
  obtain ⟨U,hf,hu,ht⟩ := subcritical hlt e growth
  refine ⟨U,hf,hu,?_⟩
  intro h
  apply ht Nat.Prime
  have he (k x : ℕ) : toll (U k) (fun a => ¬ Nat.Prime (x+a)) = (misses (U k) x).card := by
    unfold toll misses
    exact congrArg Finset.card (Finset.ext fun a => by simp)
  simpa only [Near,he] using h

end PrimePatterns.Selection
