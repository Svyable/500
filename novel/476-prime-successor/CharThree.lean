import FourProject
import RepeatedFour
import StarReplies

/-! Exact second-round thresholds over every field of characteristic three. -/
namespace Branching
open ThreeMarks Finset Equiv Matrix Function PrimeRota
open scoped Classical
local notation "D" => Option (ZMod 3)

section
variable {K : Type*} [Field K] [CharP K 3]

/-- Projection forces the star whenever there are fewer than nine scores.
But a star alone supplies eighteen nonzero scores. -/
theorem char_three_scores {a b : D} (ab : a ≠ b) (B : Matrix D D K) (nb : B.det ≠ 0) :
    9 ≤ (scored a b B).card := by
  rcases scores_nine_or_star ab B nb with h | ⟨x,i,star⟩
  · exact h
  exact le_trans (by decide : 9 ≤ 18)
    (Four.star_eighteen (by simp [ZMod.card]) ab B nb x i star)

/-- Nine placements work with one further veto on the third round. -/
theorem char_three_winners {a b : D} (ab : a ≠ b) (A B : Matrix D D K)
    (ha : A.det ≠ 0) (hb : B.det ≠ 0) (ρ : Perm D) :
    9 ≤ (univ.filter fun r : Perm D => Resilient 2 {b,a}
      (update (update (fun _ => 1) a A) b B)
      (update (update (fun _ => 1) a ρ) b r)).card := by
  by_contra! small
  obtain ⟨r,miss,win⟩ := upgrade ab A B ha hb ρ _ 9 small (char_three_scores ab)
  exact miss (mem_filter.mpr ⟨mem_univ _,win⟩)

end

/-- The largest uniform number of winning second placements in rank four
in characteristic three is nine, even with the later adaptive vetoes. -/
theorem char_three_adaptive_optimal (K : Type*) [Field K] [CharP K 3] (k : ℕ) :
    (∀ a b : D, a ≠ b → ∀ A B : Matrix D D K, A.det ≠ 0 → B.det ≠ 0 →
      ∀ ρ : Perm D, k ≤ (univ.filter fun r : Perm D => Resilient 2 {b,a}
        (update (update (fun _ => 1) a A) b B)
        (update (update (fun _ => 1) a ρ) b r)).card) ↔ k ≤ 9 := by
  constructor
  · intro h
    have c := h none (some 0) (by simp) 1 1 (by simp) (by simp) 1
    exact c.trans_eq (repeated_four_exact K (by simp))
  · intro hk _ _ ab A B ha hb ρ
    exact hk.trans (char_three_winners ab A B ha hb ρ)

/-- The same sharp answer in the ordinary game with no later bans. -/
theorem char_three_optimal (K : Type*) [Field K] [CharP K 3] (k : ℕ) :
    (∀ a b : D, a ≠ b → ∀ A B : Matrix D D K, A.det ≠ 0 → B.det ≠ 0 →
      ∀ ρ : Perm D, k ≤ (univ.filter fun r : Perm D => Wins 2 {b,a}
        (update (update (fun _ => 1) a A) b B)
        (update (update (fun _ => 1) a ρ) b r)).card) ↔ k ≤ 9 := by
  constructor
  · intro h
    have c := h none (some 0) (by simp) 1 1 (by simp) (by simp) 1
    exact c.trans (four_ceiling (K := K) (by simp [ZMod.card]) (by simp))
  · intro hk a b ab A B ha hb ρ
    refine ((char_three_adaptive_optimal K k).mpr hk a b ab A B ha hb ρ).trans (card_le_card ?_)
    intro r hr
    exact mem_filter.mpr ⟨mem_univ _,resilient_wins (mem_filter.mp hr).2⟩

end Branching
#print axioms Branching.char_three_scores
#print axioms Branching.char_three_winners
#print axioms Branching.char_three_adaptive_optimal
#print axioms Branching.char_three_optimal
