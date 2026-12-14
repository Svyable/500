import Consequences
import Sequence

namespace PrimePatterns.Selection
open Finset hiding pi
open Window (pi)

def ExcessAt (w r : ℕ) : Prop :=
  ∀ d L : ℕ, ∃ q ≥ max L w, ∃ S : Finset ℕ, Cube d S ∧ S.card = 2^d ∧
    ∀ N : ℕ, ∃ z ≥ N, ∀ i ∈ S, pi (z+i*q) + pi w + r ≤ pi (z+i*q+w)

def PrimeRate (U : ℕ → Finset ℕ) (a b : ℕ) : Prop :=
  ∀ d L : ℕ, ∃ k ≥ L, ∃ x : ℕ, d*(b*(misses (U k) x).card) ≤ d*(a*k)+k

theorem prime_rate_iff (U : ℕ → Finset ℕ) (a b : ℕ) :
    PrimeRate U a b ↔ AlongRate U Nat.Prime a b := by
  have ht (A : Finset ℕ) (x : ℕ) :
      toll A (fun t => ¬ Nat.Prime (x+t)) = (misses A x).card := by
    unfold toll misses
    exact congrArg Finset.card (Finset.ext fun t => by simp)
  simp only [AlongRate,PrimeRate,ht]

theorem CubeHits.excess {H : Finset ℕ} {a b w r : ℕ}
    (h : CubeHits Nat.Prime a b H) (hi : ∀ t ∈ H, 1 ≤ t ∧ t ≤ w)
    (gap : a*H.card + b*(pi w+r) < b*(H.card+1)) : ExcessAt w r := by
  intro d L
  obtain ⟨q,hq,S,hc,hs,hr⟩ := h d (max L w)
  refine ⟨q,hq,S,hc,hs,?_⟩
  intro N
  obtain ⟨z,hz,hh⟩ := hr N
  refine ⟨z,hz,?_⟩
  intro i hi'
  have ht (x : ℕ) : toll H (fun t => ¬ Nat.Prime (x+t)) = (misses H x).card := by
    unfold toll misses
    exact congrArg Finset.card (Finset.ext fun t => by simp)
  have cg := hh i hi'
  rw [Good,ht] at cg
  have aux := lt_of_le_of_lt (Nat.add_le_add_right cg _) gap
  rw [← Nat.mul_add] at aux
  have := Nat.lt_of_mul_lt_mul_left aux
  have := charged hi (z+i*q)
  omega

/-- The same sequence has all rates, including both reciprocal thresholds. -/
theorem prime_sequence {H : Finset ℕ} {w : ℕ}
    (ha : Admissible H) (hn : 0 < H.card) (hi : ∀ t ∈ H, 1 ≤ t ∧ t ≤ w)
    (e : ℕ → ℕ) (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) :
    ∃ U : ℕ → Finset ℕ, (∃ K, ∀ k ≥ K, Fits e k (U k)) ∧
      ∀ a b r : ℕ, a*H.card + b*(pi w+r) < b*(H.card+1) →
        PrimeRate U a b → ExcessAt w r := by
  obtain ⟨U,hU,hh⟩ := single_rate (H := H) ⟨ha,fun t h => (hi t h).1⟩ hn e growth
  exact ⟨U,hU,fun a b r gap ht =>
    (hh Nat.Prime a b ((prime_rate_iff U a b).mp ht)).excess hi gap⟩

end PrimePatterns.Selection
