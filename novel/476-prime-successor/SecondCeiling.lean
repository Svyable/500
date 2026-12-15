import SecondGain
import Mathlib.Combinatorics.Derangements.Finite

/-! A ceiling for any uniform second-round theorem, using actual losses in the game. -/
namespace Branching
open ThreeMarks Finset Equiv Matrix Function PrimeRota
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

/-- No winning partial play contains two identical vectors in a column. -/
theorem different {n : ℕ} {s : Finset I} {B : I → Matrix I I K} {σ : Board I}
    {a b : I} (ab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s)
    (size : s.card + n = Fintype.card I) (w : Wins n s B σ) (j : I) :
    B a (σ a j) ≠ B b (σ b j) := by
  induction n generalizing s B σ with
  | zero =>
    intro eq
    exact w.2 j (det_zero_of_column_eq ab (fun k => congrFun eq k))
  | succ n ih =>
    have lt : s.card < (univ : Finset I).card := by rw [card_univ]; omega
    obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card lt
    obtain ⟨r,hr⟩ := w i hi 1 (by simp)
    have ai : a ≠ i := fun h => hi (h ▸ ha)
    have bi : b ≠ i := fun h => hi (h ▸ hb)
    have h := ih (mem_insert_of_mem ha) (mem_insert_of_mem hb)
      (by rw [card_insert_of_notMem hi]; omega) hr
    simpa only [update_of_ne ai, update_of_ne bi] using h

/-- A repeated basis with identity first order forces a derangement. -/
theorem repeated_ceiling {n : ℕ} (size : n+2 = Fintype.card I) {a b : I}
    (ab : a ≠ b) (A : Matrix I I K) :
    (univ.filter fun r : Perm I => Wins n {b,a}
      (update (update (fun _ => 1) a A) b A)
      (update (update (fun _ => 1) a (1 : Perm I)) b r)).card ≤
    numDerangements (Fintype.card I) := by
  let W := univ.filter fun r : Perm I => Wins n {b,a}
      (update (update (fun _ => 1) a A) b A)
      (update (update (fun _ => 1) a (1 : Perm I)) b r)
  have sub (r : ↥W) : r.val ∈ derangements I := by
    intro j hj
    have h := different ab (by simp : a ∈ ({b,a} : Finset I)) (by simp)
      (by simp [ab.symm]; omega) (mem_filter.mp r.property).2 j
    exact h (by simp [ab,hj])
  let f : ↥W → derangements I := fun r => ⟨r.val,sub r⟩
  have inj : Injective f := fun _ _ e => Subtype.ext (congrArg (fun t : derangements I => t.val) e)
  rw [← card_derangements_eq_numDerangements]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

/-- The opponent can present the coordinate basis twice. In rank four
this allows at most nine winning second moves over any field. -/
theorem four_ceiling (size : Fintype.card I = 4) {a b : I} (ab : a ≠ b) :
    (univ.filter fun r : Perm I => Wins 2 {b,a}
      (update (update (fun _ => 1) a (1 : Matrix I I K)) b 1)
      (update (update (fun _ => 1) a (1 : Perm I)) b r)).card ≤ 9 := by
  have h := repeated_ceiling (n := 2) size.symm ab (1 : Matrix I I K)
  rw [size] at h
  exact h.trans (by decide)

end Branching
#print axioms Branching.different
#print axioms Branching.repeated_ceiling
#print axioms Branching.four_ceiling
