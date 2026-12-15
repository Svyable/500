import Adaptive
import CountFormula
import EveryOdd

namespace Branching
open ThreeMarks Finset Equiv Matrix Function PrimeRota.Two
open scoped Classical

section
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

/-- The second-row score with the first row in order is the ready predicate. -/
theorem pair_iff {a b : I} (ab : a ≠ b) (A B : Matrix I I K) (r : Perm I) :
    placed (couple a b A B r) ≠ 0 ↔
    ready (insert b (insert a ∅)) (update (update (fun _ => 1) a A) b B)
      (update (update (fun _ => 1) a 1) b r) := by
  have e : couple a b A B r = fun i j =>
      if i ∈ insert b (insert a (∅ : Finset I)) then
        lock (update (update (fun _ => (1 : Matrix I I K)) a A) b B i)
          (update (update (fun _ => (1 : Perm I)) a 1) b r i j) else 1 := by
    funext i j
    by_cases ia : i = a
    · subst i; simp [couple,ab]
    by_cases ib : i = b
    · subst i; simp [couple,ab.symm]
    simp [couple,ia,ib]
  unfold ready
  rw [e]

/-- Put the first row in an arbitrary prescribed order. -/
theorem first_order {a b : I} (ab : a ≠ b) (A B : Matrix I I K) (ρ r : Perm I)
    (nz : placed (couple a b (A.submatrix ρ id) B r) ≠ 0) :
    ready (insert b (insert a ∅)) (update (update (fun _ => 1) a A) b B)
      (update (update (fun _ => 1) a ρ) b r) := by
  let W : I → Matrix I I K := fun i => if i = a then (1 : Matrix I I K).submatrix ρ id else 1
  let G : Cells I K := fun i j =>
    if i ∈ insert b (insert a (∅ : Finset I)) then
      lock (update (update (fun _ => (1 : Matrix I I K)) a A) b B i)
        (update (update (fun _ => (1 : Perm I)) a ρ) b r i j) else 1
  have eq : (fun i j => W i * G i j) = couple a b (A.submatrix ρ id) B r := by
    funext i j
    by_cases ia : i = a
    · subst i
      ext x y
      simp [W,G,ab,couple,Matrix.mul_apply,Matrix.one_apply,lock]
      split <;> grind
    by_cases ib : i = b
    · subst i; simp [W,G,couple,ab.symm]
    simp [W,G,couple,ia,ib]
  rw [← eq, transfer] at nz
  exact right_ne_zero_of_mul nz

theorem reorder (A : Matrix I I K) (ha : A.det ≠ 0) (ρ : Perm I) :
    (A.submatrix ρ id).det ≠ 0 := by
  rw [Matrix.det_permute]
  exact mul_ne_zero (by rcases Int.units_eq_one_or (Perm.sign ρ) with e | e <;> simp [e]) ha

end

variable {p : ℕ} [hp : Fact p.Prime]
local notation "D" => Option (ZMod p)
variable {K : Type*} [Field K] [CharP K p]

/-- After any first placement, all remaining rounds have adaptive veto protection. -/
theorem after_first (h : 2 < p) (a : D) (A : Matrix D D K) (ha : A.det ≠ 0)
    (ρ : Perm D) : Resilient p (insert a ∅) (update (fun _ => 1) a A)
      (update (fun _ => 1) a ρ) := by
  have step (n : ℕ) (e : n+1 = p) :
      Resilient (n+1) (insert a ∅) (update (fun _ => 1) a A)
        (update (fun _ => 1) a ρ) := by
    intro b fresh B hb bad small
    have ab : a ≠ b := by simpa [eq_comm] using fresh
    obtain ⟨r,q⟩ := choose_second h a b ab _ B (reorder A ha ρ) hb
    obtain ⟨t,nb,ht⟩ := avoid fresh ⟨r,first_order ab A B ρ r q⟩ bad small
    exact ⟨t,nb,play n (by simp [ab.symm,ZMod.card]; omega) ht⟩
  simpa only [Nat.sub_add_cancel (show 1 ≤ p by omega)] using step (p-1) (by omega)

/-- Full game. At round k the forbidden set can have any size below
the product of ⌈j/k⌉ over j from 1 through p+1, including simultaneous
attacks in different rounds, with adversarially chosen new bases. -/
theorem all_rounds (K : Type*) [Field K] [CharP K p] (h : 2 < p) :
    Resilient (p+1) ∅ (fun _ => (1 : Matrix D D K)) (fun _ => 1) := by
  intro a _ A ha bad small
  have card : quota ((∅ : Finset D).card + 1) (Fintype.card D) =
      (univ : Finset (Perm D)).card := by
    simpa [Fintype.card_perm] using quota_formula (k := 1) (by decide)
      (Fintype.card D) 0 (by decide)
  rw [card] at small
  obtain ⟨ρ,_,hb⟩ := exists_mem_notMem_of_card_lt_card small
  exact ⟨ρ,hb,after_first h a A ha ρ⟩

end Branching
#print axioms Branching.first_order
#print axioms Branching.after_first
#print axioms Branching.all_rounds
