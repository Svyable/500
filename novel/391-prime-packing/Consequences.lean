import Recurrence
import Rich

namespace PrimePatterns.Selection
open Finset hiding pi
open Window (pi Subadditive)

/-- A test only on cofinal sizes, with accuracy allowed to vary. -/
def Test40 (e : ℕ → ℕ) : Prop :=
  ∀ d L : ℕ, ∃ k ≥ L, ∀ A : Finset ℕ, Fits e k A →
    ∃ x : ℕ, d * (40 * (misses A x).card) ≤ d*k + k

def RecurrentExcess : Prop :=
  ∀ d L : ℕ, ∃ q ≥ max L 1665015, ∃ S : Finset ℕ, Cube d S ∧ S.card = 2^d ∧
    ∀ N : ℕ, ∃ z ≥ N, ∀ i ∈ S,
      pi (z+i*q) + pi 1665015 + 39 ≤ pi (z+i*q+1665015)

theorem recurrent_of_rate {H : Finset ℕ} (ha : Admissible H)
    (hi : ∀ t ∈ H, 1 ≤ t ∧ t ≤ 1665015) (hc : H.card = 128933)
    (hp : pi 1665015 ≤ 125671) {e : ℕ → ℕ}
    (growth : ∀ b, ∃ L, ∀ k ≥ L, b ≤ e k) (test : Test40 e) : RecurrentExcess := by
  have ht (A : Finset ℕ) (x : ℕ) :
      toll A (fun t => ¬ Nat.Prime (x+t)) = (misses A x).card := by
    unfold toll misses
    exact congrArg Finset.card (Finset.ext fun t => by simp)
  have box : BoxRate e Nat.Prime 1 40 := by
    simpa only [BoxRate,ht,Nat.one_mul,Test40] using test
  have tail := (rate_iff e growth Nat.Prime 1 40).mp box
  intro d L
  obtain ⟨q,hq,S,hcS,hs,hr⟩ := tail.cubes ha (fun t h => (hi t h).1) d (max L 1665015)
  refine ⟨q,hq,S,hcS,hs,?_⟩
  intro N
  obtain ⟨z,hz,hh⟩ := hr N
  refine ⟨z,hz,?_⟩
  intro i hi'
  have cg := hh i hi'
  rw [Good,ht,hc] at cg
  have bound := charged hi (z+i*q)
  rw [hc] at bound
  omega

theorem RecurrentExcess.incompatible (h : RecurrentExcess) : ¬ Subadditive := by
  intro sub
  obtain ⟨q,_,S,_,hs,hr⟩ := h 0 0
  obtain ⟨z,hz,hh⟩ := hr 2
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by rw [hs]; decide)
  have := sub (z+i*q) 1665015 (by omega) (by decide)
  have := hh i hi
  omega

end PrimePatterns.Selection
