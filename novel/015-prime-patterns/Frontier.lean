import Dense
import Gain
import Phase

namespace PrimePatterns.Dense
open Finset Intervals
set_option exponentiation.threshold 131072
open Window (pi Subadditive beats dense_hit)

theorem surplus : 225 ≤ H.card - pi 130951 := by
  rw [size]
  have := pi_le
  omega

/-- The successful windows and failures are evaluated at the very same x. -/
theorem many (N k : ℕ) :
    ∃ (A : Finset ℕ) (W : ℕ), A.card = k ∧ Admissible A ∧ max N 130951 < W ∧
      ∀ x, k / 12464 * 225 ≤ (misses A x).card +
        ∑ i ∈ range (k / 12464), Gain.extra (x+(i+1)*W) 130951 := by
  simpa only [size] using Gain.amplify admissible inside surplus N k

theorem loss (k : ℕ) :
    ∃ A : Finset ℕ, A.card = k ∧ Admissible A ∧
      ∀ B ⊆ A, Legal cap B → k / 12464 * 225 ≤ A.card - B.card := by
  simpa only [size] using Gain.legal_barrier admissible inside surplus (by decide) k

theorem miss_floor (hs : Subadditive) (k : ℕ) :
    ∃ A : Finset ℕ, A.card = k ∧ Admissible A ∧
      ∀ x, k / 12464 * 225 ≤ (misses A x).card := by
  simpa only [size] using Gain.barrier admissible inside surplus (by decide) hs k

/-- The constant beats eight times the old rate after accounting for floors. -/
theorem factor_eight (hs : Subadditive) {k : ℕ} (hk : 1445824 ≤ k) :
    ∃ A : Finset ℕ, A.card = k ∧ Admissible A ∧
      ∀ x, 8 * k < 447 * (misses A x).card := by
  obtain ⟨A,hc,ha,hm⟩ := miss_floor hs k
  refine ⟨A,hc,ha,fun x => ?_⟩
  have := hm x
  omega

theorem one_shift {x : ℕ} (hm : (misses H x).card ≤ 224) : beats x 130951 := by
  have hcnt := card_filter_add_card_filter_not (s := H) (fun a => Nat.Prime (x+a))
  change (primePart H x).card + (misses H x).card = H.card at hcnt
  rw [size] at hcnt
  have hi : ∀ a ∈ primePart H x, 1 ≤ a ∧ a ≤ 130951 :=
    fun a ha => inside a (mem_filter.mp ha).1
  exact dense_hit hi (by have := pi_le; omega) (fun _ ha => (mem_filter.mp ha).2)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem checked_columns : Phase.check pattern = true := by decide +kernel

theorem forced {x p : ℕ} (hm : (misses H x).card ≤ 224)
    (hp : p ∈ Phase.primes) (hl : p ≤ 53) : p ∣ x + 62990 :=
  Phase.forced checked_columns (by decide +kernel) hm hp hl

theorem near_phase {x : ℕ} (hm : (misses H x).card ≤ 224) :
    ∃ p ∈ Phase.primes, Phase.modulus ∣ p * (x+62990) :=
  Phase.restrict checked_columns (by decide +kernel) (fun a ha => (inside a ha).2) hm

/-- The cutoff concerns the specified pattern only, at the weaker
12240-of-12464 target. It does not exclude other patterns. -/
theorem near_bound {x : ℕ} (hm : (misses H x).card ≤ 224) :
    23768741896345550770650537601358310 ≤ x + 62990 :=
  Phase.bound (near_phase hm)

theorem target {x : ℕ} (hm : (misses H x).card ≤ 224) :
    2 ≤ x ∧ beats x 130951 := by
  have := near_bound hm
  exact ⟨by omega, one_shift hm⟩

end PrimePatterns.Dense
