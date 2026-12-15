import Frontier

/-!
The best window found inside the 12464-point certificate. Restriction
and translation preserve the original omitted residues up to a shift.
-/
namespace PrimePatterns.Interior
open Finset Intervals
open Window (pi Subadditive beats dense_hit)

set_option maxRecDepth 40000
set_option maxHeartbeats 32000000
set_option exponentiation.threshold 131072

def word : ℕ := (Dense.pattern >>> 3236) % 2^127574
def H := Bitmap.points (2^17) word

theorem size : H.card = 12173 := by
  rw [H, Bitmap.count]
  decide +kernel

theorem inside : ∀ a ∈ H, 1 ≤ a ∧ a ≤ 127573 :=
  Bitmap.inside (by decide +kernel) (by decide +kernel)

theorem embed {a : ℕ} (ha : a ∈ H) : 3236+a ∈ Dense.H := by
  have hl := (inside a ha).2
  have hb : word.testBit a = true := (mem_filter.mp ha).2
  rw [word, Nat.testBit_mod_two_pow, Bool.and_eq_true, Nat.testBit_shiftRight] at hb
  exact mem_filter.mpr ⟨mem_range.mpr (show 3236+a < 131072 by omega), hb.2⟩

theorem admissible : Admissible H := by
  intro p hp
  obtain ⟨r,hr,hn⟩ := Dense.admissible _ hp
  obtain ⟨u,_,hd⟩ := neg_residue 3236 p hp.pos
  refine ⟨(u+r)%p, Nat.mod_lt _ hp.pos, ?_⟩
  intro a ha he
  apply hn _ (embed ha)
  rw [← Nat.add_mod_mod, he, Nat.add_mod_mod, ← Nat.add_assoc,
    ← Nat.mod_add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_eq_of_lt hr]

theorem pi_le : pi 127573 ≤ 11944 := by
  exact le_trans (Bitmap.pi_bound (k := 17) (by decide) Dense.sieve) (by decide +kernel)

theorem surplus : 229 ≤ H.card - pi 127573 := by
  rw [size]
  have := pi_le
  omega

theorem loss (k : ℕ) :
    ∃ A : Finset ℕ, A.card = k ∧ Admissible A ∧
      ∀ B ⊆ A, Legal cap B → k / 12173 * 229 ≤ A.card - B.card := by
  simpa only [size] using Gain.legal_barrier admissible inside surplus (by decide) k

theorem many (N k : ℕ) :
    ∃ (A : Finset ℕ) (W : ℕ), A.card = k ∧ Admissible A ∧ max N 127573 < W ∧
      ∀ x, k / 12173 * 229 ≤ (misses A x).card +
        ∑ i ∈ range (k / 12173), Gain.extra (x+(i+1)*W) 127573 := by
  simpa only [size] using Gain.amplify admissible inside surplus N k

theorem miss_floor (hs : Subadditive) (k : ℕ) :
    ∃ A : Finset ℕ, A.card = k ∧ Admissible A ∧
      ∀ x, k / 12173 * 229 ≤ (misses A x).card := by
  simpa only [size] using Gain.barrier admissible inside surplus (by decide) hs k

theorem one_shift {x : ℕ} (hm : (misses H x).card ≤ 228) : beats x 127573 := by
  have hcnt := card_filter_add_card_filter_not (s := H) (fun a => Nat.Prime (x+a))
  change (primePart H x).card + (misses H x).card = H.card at hcnt
  rw [size] at hcnt
  have hi : ∀ a ∈ primePart H x, 1 ≤ a ∧ a ≤ 127573 :=
    fun a ha => inside a (mem_filter.mp ha).1
  exact dense_hit hi (by have := pi_le; omega) (fun _ ha => (mem_filter.mp ha).2)

/-- The shorter test works even if the outer window has no excess. -/
theorem inner_excess {x : ℕ} (hm : (misses Dense.H x).card ≤ 228) :
    2 ≤ x+3236 ∧ beats (x+3236) 127573 := by
  refine ⟨by omega, one_shift (le_trans ?_ hm)⟩
  apply card_le_card_of_injOn (3236 + ·) _ (fun _ _ _ _ h => Nat.add_left_cancel h)
  intro a ha
  obtain ⟨hat,hf⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨embed hat, by rwa [← Nat.add_assoc]⟩

end PrimePatterns.Interior
