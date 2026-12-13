module

public import Projectors
public import Freeze

@[expose] public section

/-! Three initial rows followed by irrevocable placements in arbitrary arrival order. -/
namespace PrimeRota
open ThreeMarks Finset Matrix Function Equiv

section Play
variable {I : Type} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

/-- The opponent names a fresh row and supplies an invertible matrix.
The player must choose the permutation before the next move. -/
def Wins : ℕ → Finset I → (I → Matrix I I K) → (I → Equiv.Perm I) → Prop
  | 0, S, B, σ => S = univ ∧ ∀ j, (Matrix.of fun x i => B i (σ i j) x).det ≠ 0
  | n+1, S, B, σ =>
      ∀ i ∉ S, ∀ A : Matrix I I K, A.det ≠ 0 →
      ∃ r : Perm I, Wins n (insert i S) (update B i A) (update σ i r)

theorem play {S : Finset I} {B : I → Matrix I I K} {σ : Board I} (n : ℕ)
    (card : S.card + n = Fintype.card I) (h : ready S B σ) : Wins n S B σ := by
  induction n generalizing S B σ with
  | zero =>
    have eq : S = univ := eq_univ_of_card S (by simpa using card)
    subst S
    exact ⟨rfl,h.finish⟩
  | succ n ih =>
    intro i hi A ha
    obtain ⟨r,hr⟩ := h.step i hi A ha
    exact ⟨r,ih (by rw [card_insert_of_notMem hi]; omega) hr⟩
end Play

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [CharP K p]
local notation "D" => Option (ZMod p)

def seen (s : Site D) : Finset D := {s.a,s.b,s.c}

def start (s : Site D) (B : D → Matrix D D K) : D → Matrix D D K :=
  fun i => if i ∈ seen s then B i else 1

/-- Only the three rows indexed by the site are inspected initially. -/
theorem online (h : 2 < p) (s : Site D) (B : D → Matrix D D K)
    (hB : ∀ i ∈ seen s, (B i).det ≠ 0) :
    ∃ σ, Wins (p-2) (seen s) (start s B) σ := by
  have ok (i : D) : (start s B i).det ≠ 0 := by
    by_cases e : i ∈ seen s
    · simpa [start,e] using hB i e
    · simp [start,e]
  obtain ⟨a,ha⟩ := nonzero (start s B) s h ok
  let W := fun i => (start s B i)⁻¹
  have bw (i : D) : start s B i * W i = 1 :=
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ok i))
  have init : ∃ σ, ready (seen s) (start s B) σ := by
    refine freeze_mask _ _ _ (mask (start s B) W s bw a) ?_ ?_
    · intro i hi j
      have m := hi
      simp [seen] at m
      simp [start,hi,masked,Site.mark,m.1,m.2.1,m.2.2]
    · rw [transfer]
      exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => ok i) ha
  obtain ⟨σ,r⟩ := init
  refine ⟨σ,play _ ?_ r⟩
  simp [seen,s.ab,s.ac,s.bc,ZMod.card]
  omega

end PrimeRota
