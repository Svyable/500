import BalancedGain
import RareGain

/-! A second gain in the online game. We count choices which keep all later vetoes. -/
namespace Branching
open ThreeMarks Finset Equiv Matrix Function PrimeRota PrimeRota.Two
open scoped Classical

def secondBound (m : ℕ) := (2*m^2 + 2*m - 2) * (m-1).factorial ^ 2

theorem gain_formula {m : ℕ} (hm : 3 ≤ m) :
    secondBound m = improved m + (m-1) * (m-1).factorial ^ 2 := by
  unfold secondBound improved
  rw [← Nat.add_mul]
  congr 1
  omega

theorem strict_gain {m : ℕ} (hm : 3 ≤ m) : improved m < secondBound m := by
  rw [gain_formula hm]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) (pow_pos (Nat.factorial_pos _) _))

/-- This strictly beats p(p+1)/2 at every prime in the stated range. -/
theorem beats_quadratic {m p : ℕ} (hm : 3 ≤ m) (shape : p+1 = 2*m) :
    p * ((p+1)/2) < secondBound m := by
  rw [shape, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have e : p*m + m = 2*m^2 := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,shape,sq,Nat.mul_assoc]
  refine lt_of_lt_of_le ?_ (Nat.le_mul_of_pos_right _ (pow_pos (Nat.factorial_pos (m-1)) 2))
  omega

variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]

/-- A uniform lower bound on the actual support of the normalized signed score. -/
theorem second_scores {m : ℕ} (hm : 3 ≤ m) (shape : p+1 = 2*m)
    {a b : D} (ab : a ≠ b) (B : Matrix D D K) (nb : B.det ≠ 0) :
    secondBound m ≤ (scored a b B).card := by
  have odd : 2 < p := by omega
  have size : Fintype.card D = 2*m := by simp [ZMod.card,shape]
  have cast : ((2*m:ℕ) : K) = 1 := by rw [← shape,Nat.cast_add,CharP.cast_eq_zero K p,zero_add,Nat.cast_one]
  have e := transitions nb
  let V := fun x i => B x i * B⁻¹ i x
  have cv := cover odd ab nb (mul_nonsing_inv B (isUnit_iff_ne_zero.mpr nb))
  by_cases h : ∃ x j, (univ.filter fun k => V x k = V x j).card < m
  · obtain ⟨x,j,r⟩ := h
    exact rare_gain hm size shape V e.1 e.2 (scored a b B) cv (triples ab B) x j r
  push Not at h
  exact balanced_gain hm size (odd_ne K odd) cast V e.1 e.2 (scored a b B) cv (triples ab B) h

/-- For p≥5, protect the second round against any set of fewer than
(2m²+2m−2)((m−1)!)² forbidden permutations. The order of the first row
is arbitrary, and all future rounds retain the adaptive guarantees. -/
theorem avoid_second {m : ℕ} (hm : 3 ≤ m) (shape : p+1 = 2*m)
    {a b : D} (ab : a ≠ b) (A B : Matrix D D K) (ha : A.det ≠ 0)
    (hb : B.det ≠ 0) (ρ : Perm D) (ban : Finset (Perm D)) (small : ban.card < secondBound m) :
    ∃ r ∉ ban, Resilient (p-1) {b,a} (update (update (fun _ => 1) a A) b B)
      (update (update (fun _ => 1) a ρ) b r) :=
  upgrade ab A B ha hb ρ ban (secondBound m) small (second_scores hm shape ab)

/-- At least this many distinct second moves support the full adaptive game. -/
theorem resilient_winners {m : ℕ} (hm : 3 ≤ m) (shape : p+1 = 2*m)
    {a b : D} (ab : a ≠ b) (A B : Matrix D D K) (ha : A.det ≠ 0)
    (hb : B.det ≠ 0) (ρ : Perm D) :
    secondBound m ≤ (univ.filter fun r : Perm D => Resilient (p-1) {b,a}
      (update (update (fun _ => 1) a A) b B)
      (update (update (fun _ => 1) a ρ) b r)).card := by
  by_contra! small
  obtain ⟨r,miss,win⟩ := avoid_second hm shape ab A B ha hb ρ _ small
  exact miss (mem_filter.mpr ⟨mem_univ _,win⟩)

section
variable {I : Type} [Fintype I] [DecidableEq I] {L : Type*} [Field L]

theorem resilient_wins {n : ℕ} {s : Finset I} {B : I → Matrix I I L} {σ : Board I}
    (h : Resilient n s B σ) : Wins n s B σ := by
  induction n generalizing s B σ with
  | zero => exact h
  | succ n ih =>
    intro i hi A ha
    have pos (k t : ℕ) : 0 < quota k t := by
      induction t with
      | zero => exact Nat.zero_lt_one
      | succ t ht => exact Nat.mul_pos (Nat.succ_pos _) ht
    obtain ⟨r,_,hr⟩ := h i hi A ha ∅ (pos _ _)
    exact ⟨r,ih hr⟩
end

/-- In particular the bound holds for the ordinary online game. -/
theorem second_winners {m : ℕ} (hm : 3 ≤ m) (shape : p+1 = 2*m)
    {a b : D} (ab : a ≠ b) (A B : Matrix D D K) (ha : A.det ≠ 0)
    (hb : B.det ≠ 0) (ρ : Perm D) :
    secondBound m ≤ (univ.filter fun r : Perm D => Wins (p-1) {b,a}
      (update (update (fun _ => 1) a A) b B)
      (update (update (fun _ => 1) a ρ) b r)).card := by
  refine (resilient_winners hm shape ab A B ha hb ρ).trans (card_le_card ?_)
  intro r h
  exact mem_filter.mpr ⟨mem_univ _,resilient_wins (mem_filter.mp h).2⟩

end Branching
#print axioms Branching.gain_formula
#print axioms Branching.strict_gain
#print axioms Branching.beats_quadratic
#print axioms Branching.second_scores
#print axioms Branching.avoid_second
#print axioms Branching.resilient_winners
#print axioms Branching.resilient_wins
#print axioms Branching.second_winners
