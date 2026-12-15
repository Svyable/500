import SecondCeiling

/-! Exact equality in the repeated rank-four example, even with adaptive later vetoes. -/
namespace Branching
open ThreeMarks Finset Equiv Matrix Function PrimeRota
open scoped Classical
local notation "D" => Option (ZMod 3)
variable (K : Type*) [Field K] [CharP K 3]

/-- A fixed slot can take any of the other three labels. With each such
choice, the slot indexed by that label can take any of the three labels
still available. These are nine different two-image certificates. -/
theorem repeated_nine {a b : D} (ab : a ≠ b) :
    9 ≤ (scored a b (1 : Matrix D D K)).card := by
  let S := scored a b (1 : Matrix D D K)
  have three (x : D) : (univ.erase x).card = 3 := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
    simp [ZMod.card]
  have lb : ∑ _x ∈ univ.erase a, 3 ≤ S.card := by
    apply sum_lower S _ (fun r => r a)
    intro x hx
    have ax := (mem_erase.mp hx).1.symm
    have s : ∑ _y ∈ univ.erase x, 1 ≤ (S.filter fun r => r a = x).card := by
      apply sum_lower _ _ (fun r => r x)
      intro y hy
      have xy := (mem_erase.mp hy).1.symm
      have nz : (1 : Matrix D D K) x x * (1 : Matrix D D K) x x +
          (1 : Matrix D D K) y a * (1 : Matrix D D K) a y ≠ 0 := by
        by_cases ya : y = a
        · subst y
          simpa [one_add_one_eq_two] using odd_ne K (p := 3) (by decide)
        simp [Matrix.one_apply,ya]
      obtain ⟨r,hr,ra,rx⟩ := cover (p := 3) (by decide) ab
        (B := (1 : Matrix D D K)) (Y := 1) (by simp) (by simp) x a y x xy ax nz
      exact card_pos.mpr ⟨r,mem_filter.mpr ⟨mem_filter.mpr ⟨hr,ra⟩,rx⟩⟩
    simpa [three] using s
  simpa [three] using lb

/-- The upper bound of nine is attained on this input with all later vetoes. -/
theorem repeated_four_exact {a b : D} (ab : a ≠ b) :
    (univ.filter fun r : Perm D => Resilient 2 {b,a}
      (update (update (fun _ => 1) a (1 : Matrix D D K)) b 1)
      (update (update (fun _ => 1) a (1 : Perm D)) b r)).card = 9 := by
  apply Nat.le_antisymm
  · refine le_trans (card_le_card ?_) (four_ceiling (K := K) (by simp [ZMod.card]) ab)
    intro r hr
    exact mem_filter.mpr ⟨mem_univ _,resilient_wins (mem_filter.mp hr).2⟩
  refine (repeated_nine K ab).trans (card_le_card ?_)
  intro r hr
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  exact Branching.play 2 (by simp [ab.symm,ZMod.card]) ((pair_iff ab 1 1 r).mp (mem_filter.mp hr).2)

end Branching
#print axioms Branching.repeated_nine
#print axioms Branching.repeated_four_exact
