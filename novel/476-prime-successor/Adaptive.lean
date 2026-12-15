import Count
import Fibers
import Polar
import Vanish

/-! A nonempty family of ready next placements supports a full round of vetoes. -/
namespace Branching
open ThreeMarks Finset Equiv Matrix Function
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

/-- Fix any ready choice. Every group of more than k slots admits
another ready choice changing only slots inside that group. -/
theorem local_swap {s : Finset I} {B : I → Matrix I I K} {p : Board I}
    {l : I} (hl : l ∉ s) {A : Matrix I I K} {a : Perm I}
    (ha : ready (insert l s) (update B l A) (update p l a)) (U : Finset I)
    (big : s.card + 1 < U.card) :
    ∃ t : Perm I, ready (insert l s) (update B l A) (update p l t) ∧
      t ≠ a ∧ ∀ j ∉ U, t j = a j := by
  let v := fun j => A (a j)
  have nz : placed (layer s B p l a v) ≠ 0 :=
    (layer_iff s B p l a A).mpr ha
  obtain ⟨t,ne,fix,alt⟩ := polar (fun g => placed (layer s B p l a g))
    (layer_add s B p l a) v U nz (vanish s B p l hl a v U big)
  refine ⟨a * t, ?_, ?_, ?_⟩
  · apply (layer_iff s B p l (a * t) A).mp
    exact relabel s B p l a (a * t) (fun j => v (t j)) alt
  · intro eq
    exact ne (mul_left_cancel (eq.trans (mul_one a).symm))
  · intro j hj
    exact congrArg a (fix j hj)

/-- No assumption about the characteristic or readiness before the move.
This also covers the second row when the one-row score vanishes. -/
theorem many {s : Finset I} {B : I → Matrix I I K} {p : Board I}
    {l : I} (hl : l ∉ s) {A : Matrix I I K}
    (seed : ∃ r, ready (insert l s) (update B l A) (update p l r)) :
    quota (s.card + 1) (Fintype.card I) ≤
      (univ.filter fun r => ready (insert l s) (update B l A) (update p l r)).card := by
  obtain ⟨r, hr⟩ := seed
  apply count (Nat.succ_pos _) _ ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩⟩
  intro a ha U big
  obtain ⟨t,ht,ne,fix⟩ := local_swap hl (mem_filter.mp ha).2 U big
  exact ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩,ne,fix⟩

theorem avoid {s : Finset I} {B : I → Matrix I I K} {p : Board I}
    {l : I} (hl : l ∉ s) {A : Matrix I I K}
    (seed : ∃ r, ready (insert l s) (update B l A) (update p l r))
    (bad : Finset (Perm I)) (small : bad.card < quota (s.card + 1) (Fintype.card I)) :
    ∃ r ∉ bad, ready (insert l s) (update B l A) (update p l r) := by
  obtain ⟨r,hr,nb⟩ := exists_mem_notMem_of_card_lt_card (small.trans_le (many hl seed))
  exact ⟨r,nb,(mem_filter.mp hr).2⟩

/-- The adversary sees the row placements so far. It may choose the next
row index, the next invertible basis and its forbidden permutations afresh. -/
def Resilient : ℕ → Finset I → (I → Matrix I I K) → Board I → Prop
  | 0, s, B, p => s = univ ∧ ∀ j, (Matrix.of fun x i => B i (p i j) x).det ≠ 0
  | n+1, s, B, p =>
    ∀ l ∉ s, ∀ A : Matrix I I K, A.det ≠ 0 →
    ∀ bad : Finset (Perm I), bad.card < quota (s.card + 1) (Fintype.card I) →
    ∃ r ∉ bad, Resilient n (insert l s) (update B l A) (update p l r)

/-- Every nonzero signed prefix supports simultaneous adaptive vetoes
in all subsequent rounds, even if their arrival order is adaptive. -/
theorem play {s : Finset I} {B : I → Matrix I I K} {p : Board I}
    (n : ℕ) (size : s.card + n = Fintype.card I) (h : ready s B p) :
    Resilient n s B p := by
  induction n generalizing s B p with
  | zero =>
    have e := eq_univ_of_card s (by simpa using size)
    subst s
    exact ⟨rfl,h.finish⟩
  | succ n ih =>
    intro l hl A ha bad small
    obtain ⟨r,nb,nz⟩ := avoid hl (h.step l hl A ha) bad small
    exact ⟨r,nb,ih (by rw [card_insert_of_notMem hl]; omega) nz⟩

end Branching
#print axioms Branching.local_swap
#print axioms Branching.many
#print axioms Branching.avoid
#print axioms Branching.play
