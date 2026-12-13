import Frames
set_option autoImplicit false
namespace Distinction.Capacity
open Distinction.Quantum
variable {k d : Nat}

theorem noisy_sharp (hd : 0 < d) (le : d ≤ k) :
    ∃ (P : Fin k → Fin d → Rat) (D : Fin d → Fin k → Rat),
      (∀ a h, 0 ≤ P a h ∧ P a h ≤ 1) ∧ (∀ a, all (P a) = 1) ∧
      (∀ h a, 0 ≤ D h a) ∧ (∀ h, all (D h) = 1) ∧
      all (fun a => all (fun h => P a h * D h a)) = (d:Rat) := by
  let embed := fun h : Fin d => (⟨h.val,by omega⟩ : Fin k)
  let store := fun a : Fin k => if h : a.val < d then (⟨a.val,h⟩ : Fin d) else ⟨0,hd⟩
  have left (h : Fin d) : store (embed h) = h := by simp [store,embed,h.isLt]
  let P := fun a h => if h = store a then (1:Rat) else 0
  let D := fun h a => if a = embed h then (1:Rat) else 0
  refine ⟨P,D,?_,?_,?_,?_,?_⟩
  · intro a h; unfold P; split <;> decide
  · intro a; exact spike (store a) (fun _ => 1)
  · intro h a; unfold D; split <;> decide
  · intro h; exact spike (embed h) (fun _ => 1)
  · unfold all
    rw [transpose]
    have one (h : Fin d) : all (fun a => P a h * D h a) = 1 := by
      have e : (fun a => P a h * D h a) = D h := by
        funext a
        by_cases eq : a = embed h
        · subst a; simp [P,D,left]
        · simp [D,eq]
      rw [e]
      exact spike (embed h) (fun _ => 1)
    change all (fun b => all (fun a => P a b * D b a)) = _
    rw [funext one,const_all]
    grind

-- A positive expected increment in a normalized row requires some improving successor.
theorem improving_edge (p s : Fin d → Rat) (current : Rat)
    (pos : ∀ j, 0 ≤ p j) (row : all p = 1)
    (gain : current < all (fun j => p j * s j)) :
    ∃ j, 0 < p j ∧ current < s j := by
  apply Classical.byContradiction
  intro no
  have h := mono (List.finRange d) (fun j => p j * s j) (fun j => current * p j) (by
    intro j
    have a := pos j
    by_cases g : 0 < p j
    · have u : s j ≤ current := by
        by_cases b : current < s j
        · exact False.elim (no ⟨j,g,b⟩)
        · grind
      have := Rat.mul_le_mul_of_nonneg_right u a
      grind
    · have e : p j = 0 := by grind
      rw [e]; grind)
  unfold all at row gain
  rw [scale,row] at h
  grind

-- Rank-one tests for noisy quantum decoding. Effects may be subnormalized.
-- Bessel is replaced by Cauchy-Schwarz with a unit input vector.
theorem overlap (x y : Fin d → Rat) (unit : all (fun i => x i*x i) = 1) :
    all (fun i => x i*y i) * all (fun i => x i*y i) ≤ all (fun i => y i*y i) := by
  let c := all (fun i => x i*y i)
  have h := mono (List.finRange d) (fun _ => (0:Rat))
    (fun i => y i*y i + ((-2*c)*(x i*y i) + (c*c)*(x i*x i))) (by
      intro i
      let t := y i-c*x i
      have h : 0 ≤ t*t := by
        by_cases g : 0 ≤ t
        · exact Rat.mul_nonneg g g
        · have z : 0 ≤ -t := by grind
          have := Rat.mul_nonneg z z
          grind
      unfold t at h
      grind)
  rw [constant,add,add,scale,scale] at h
  unfold all at unit ⊢
  unfold c at h
  unfold all at h
  rw [unit,Rat.mul_one,Rat.mul_zero] at h
  grind

theorem noisy_quantum (x y : Fin k → Fin d → Rat)
    (unit : ∀ a, all (fun j => x a j*x a j) = 1)
    (budget : ∀ j, all (fun a => y a j*y a j) ≤ 1) :
    all (fun a => let c := all (fun j => x a j*y a j); c*c) ≤ (d:Rat) := by
  have b := mono (List.finRange d) (fun j => all (fun a => y a j*y a j)) (fun _ => 1) budget
  unfold all at b
  rw [transpose,constant,List.length_finRange,Rat.mul_one] at b
  exact Rat.le_trans (mono _ _ _ (fun a => overlap (x a) (y a) (unit a))) b
end Distinction.Capacity
