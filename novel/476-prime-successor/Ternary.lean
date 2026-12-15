import FourNine
import RepeatedFour

/-! An improved unconditional guarantee over the prime field at p = 3. -/
namespace Branching
open ThreeMarks Finset Equiv Matrix Function PrimeRota
open scoped Classical
local notation "D" => Option (ZMod 3)
local notation "F" => ZMod 3

theorem scores_eight_or_star {K : Type*} [Field K] [CharP K 3] {a b : D}
    (ab : a ≠ b) (B : Matrix D D K) (nb : B.det ≠ 0) :
    8 ≤ (scored a b B).card ∨
      ∃ x i : D, ∀ y j, B y j * B⁻¹ j y = if y = x ∨ j = i then 1 else -1 := by
  have size : Fintype.card D = 4 := by simp [ZMod.card]
  have three : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have inv := mul_nonsing_inv B (isUnit_iff_ne_zero.mpr nb)
  exact eight_or_star size three (odd_ne K (p := 3) (by decide))
    (fun x i => B x i * B⁻¹ i x) (transitions nb).1 (scored a b B)
    (cover (by decide) ab nb inv) (triples ab B)

theorem ternary_scores {a b : D} (ab : a ≠ b) (B : Matrix D D F) (nb : B.det ≠ 0) :
    9 ≤ (scored a b B).card := by
  have size : Fintype.card D = 4 := by simp [ZMod.card]
  have inv := mul_nonsing_inv B (isUnit_iff_ne_zero.mpr nb)
  have e := transitions nb
  rcases nine_or_star size (fun x i => B x i * B⁻¹ i x) e.1 e.2 (scored a b B)
      (cover (by decide) ab nb inv) (triples ab B) with h | ⟨x,i,star⟩
  · exact h
  have off (y z : D) (ne : y ≠ z) : ∑ j, B y j * B⁻¹ j z = 0 := by
    rw [← Matrix.mul_apply,inv,Matrix.one_apply_ne ne]
  exact (no_star_ternary size B (B⁻¹ : Matrix D D F) off x i star).elim

/-- The prime field in rank four permits at least eight simultaneous
second-round vetoes and retains its later quotas. -/
theorem ternary_winners {a b : D} (ab : a ≠ b) (A B : Matrix D D F)
    (ha : A.det ≠ 0) (hb : B.det ≠ 0) (ρ : Perm D) :
    9 ≤ (univ.filter fun r : Perm D => Resilient 2 {b,a}
      (update (update (fun _ => 1) a A) b B)
      (update (update (fun _ => 1) a ρ) b r)).card := by
  by_contra! small
  obtain ⟨r,miss,win⟩ := upgrade ab A B ha hb ρ _ 9 small (ternary_scores ab)
  exact miss (mem_filter.mpr ⟨mem_univ _,win⟩)

/-- The largest uniform number of winning second placements in rank four
over the prime field is nine, even with the later adaptive vetoes. -/
theorem ternary_optimal (k : ℕ) :
    (∀ a b : D, a ≠ b → ∀ A B : Matrix D D F, A.det ≠ 0 → B.det ≠ 0 →
      ∀ ρ : Perm D, k ≤ (univ.filter fun r : Perm D => Resilient 2 {b,a}
        (update (update (fun _ => 1) a A) b B)
        (update (update (fun _ => 1) a ρ) b r)).card) ↔ k ≤ 9 := by
  constructor
  · intro h
    have c := h none (some 0) (by simp) 1 1 (by simp) (by simp) 1
    exact c.trans_eq (repeated_four_exact F (by simp))
  · intro hk _ _ ab A B ha hb ρ
    exact hk.trans (ternary_winners ab A B ha hb ρ)

/-- The same sharp answer in the ordinary game with no later bans. -/
theorem ternary_online_optimal (k : ℕ) :
    (∀ a b : D, a ≠ b → ∀ A B : Matrix D D F, A.det ≠ 0 → B.det ≠ 0 →
      ∀ ρ : Perm D, k ≤ (univ.filter fun r : Perm D => Wins 2 {b,a}
        (update (update (fun _ => 1) a A) b B)
        (update (update (fun _ => 1) a ρ) b r)).card) ↔ k ≤ 9 := by
  constructor
  · intro h
    have c := h none (some 0) (by simp) 1 1 (by simp) (by simp) 1
    exact c.trans (four_ceiling (K := F) (by simp [ZMod.card]) (by simp))
  · intro hk a b ab A B ha hb ρ
    refine ((ternary_optimal k).mpr hk a b ab A B ha hb ρ).trans (card_le_card ?_)
    intro r hr
    exact mem_filter.mpr ⟨mem_univ _,resilient_wins (mem_filter.mp hr).2⟩

end Branching
#print axioms Branching.scores_eight_or_star
#print axioms Branching.ternary_scores
#print axioms Branching.ternary_winners
#print axioms Branching.ternary_optimal
#print axioms Branching.ternary_online_optimal
