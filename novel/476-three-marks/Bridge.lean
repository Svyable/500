import Flag
import Large

namespace LastPair
open ThreeMarks Matrix Equiv Function
variable {K : Type*} [Field K]

def test (B : D → M K) (p : Board D) := half (forms (start B p) 4 5) 1

/-- Only the first four rows of B and p matter. The fifth permutation is
chosen before disclosure of the sixth basis. -/
theorem finish (B : D → M K) (p : Board D) (h : test B p ≠ 0)
    (X : M K) (hx : X.det ≠ 0) :
    ∃ u : Perm D, Perm.sign u = 1 ∧ ∀ Y : M K, Y.det ≠ 0 → ∃ v : Perm D,
    ∀ j, (start (update (update B 4 X) 5 Y) (update (update p 4 u) 5 v) j).det ≠ 0 := by
  obtain ⟨u,he,hu⟩ := complete (start B p) 4 5 (by decide) h X hx
  refine ⟨u,he,fun Y hy => ?_⟩
  obtain ⟨v,hv⟩ := hu Y hy
  refine ⟨v,fun j => ?_⟩
  have eq : start (update (update B 4 X) 5 Y) (update (update p 4 u) 5 v) j =
      (((start B p j).updateCol 4 (X (u j))).updateCol 5 (Y (v j))) := by
    ext t i
    by_cases h5 : i = 5
    · simp [start,ThreeMarks.col,h5]
    by_cases h4 : i = 4
    · simp [start,ThreeMarks.col,h4]
    simp [start,ThreeMarks.col,h4,h5]
  rw [eq]
  exact hv j

/-- Over any field, the first four inputs may arrive individually in a
fixed common flag. The last two inputs are unrestricted. -/
theorem flag_online (B : D → M K) (h : Flag B) (X : M K) (hx : X.det ≠ 0) :
    ∃ u : Perm D, Perm.sign u = 1 ∧ ∀ Y : M K, Y.det ≠ 0 → ∃ v : Perm D,
    ∀ j, (start (update (update B 4 X) 5 Y) (update (update shift 4 u) 5 v) j).det ≠ 0 :=
  finish B shift (cycle _ (flag_support B h)) X hx

theorem via_test (B : D → M K) (hb : ∀ i, (B i).det ≠ 0)
    (pass : ∃ p, test B p ≠ 0) :
    ∃ p : Board D, ∀ j, (Matrix.of fun x i => B i (p i j) x).det ≠ 0 := by
  obtain ⟨p,hp⟩ := pass
  obtain ⟨u,_,hu⟩ := finish B p hp (B 4) (hb 4)
  obtain ⟨v,hv⟩ := hu (B 5) (hb 5)
  simp only [update_eq_self] at hv
  exact ⟨_,hv⟩

/-- A counterexample would have to make *every* four-row test vanish,
in *every* row order. -/
theorem obstruction (B : D → M K) (hb : ∀ i, (B i).det ≠ 0)
    (fail : ¬ ∃ p : Board D, ∀ j, (Matrix.of fun x i => B i (p i j) x).det ≠ 0) :
    ((2:K) = 0 ∨ (3:K) = 0) ∧ ∀ r : Perm D, ∀ p, test (B ∘ r) p = 0 := by
  constructor
  · by_cases h : (2:K) = 0
    · exact Or.inl h
    exact Or.inr (by by_contra n; exact fail (away_two_three h n B hb))
  intro r p
  by_contra hn
  obtain ⟨q,hq⟩ := via_test (B ∘ r) (fun i => hb (r i)) ⟨p,hn⟩
  apply fail
  refine ⟨fun i => q (r.symm i), fun j => ?_⟩
  have e : (Matrix.of fun x i => B i (q (r.symm i) j) x) =
      (Matrix.of fun x i => B (r i) (q i j) x).submatrix id r.symm := by
    ext x i
    simp
  rw [e,det_permute']
  exact mul_ne_zero (sign_ne _) (hq j)

end LastPair
#print axioms LastPair.flag_online
#print axioms LastPair.obstruction
