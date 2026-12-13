import Capacity
set_option autoImplicit false
namespace Distinction.Capacity
open Distinction.Quantum
variable {k d : Nat}

theorem spike (a : Fin k) (f : Fin k → Rat) :
    all (fun j => if j = a then f j else 0) = f a := by
  have aux (l : List (Fin k)) (nd : l.Nodup) :
      sum l (fun j => if j = a then f j else 0) = if a ∈ l then f a else 0 := by
    induction l with
    | nil => simp [sum]
    | cons b l ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      change (if b = a then f b else 0) + sum l _ = _
      rw [ih tail]
      by_cases e : b = a
      · subst b; simp [fresh]; grind
      · simp [e,Ne.symm e]; grind
  rw [all,aux _ (List.nodup_finRange k),ite_eq_left (List.mem_finRange _)]

def orthogonal (u : Fin k → Fin d → Rat) :=
  ∀ a b, all (fun j => u a j * u b j) = if a = b then 1 else 0

-- Orthogonal projection of coordinate e_r onto the column span.
theorem row_cap (u : Fin k → Fin d → Rat) (ort : orthogonal u) (r : Fin d) :
    all (fun a => u a r * u a r) ≤ 1 := by
  let w := fun j => all (fun a => u a r * u a j)
  have project (b : Fin k) : all (fun j => w j * u b j) = u b r := by
    have eq (j : Fin d) : w j * u b j = all (fun a => u a r * (u a j * u b j)) := by
      unfold w all
      rw [Rat.mul_comm,← scale]
      congr 1
      funext a
      grind
    rw [funext eq]
    unfold all
    rw [transpose]
    change all _ = _
    have innerEq (a : Fin k) :
        all (fun j => u a r * (u a j * u b j)) = if a = b then u a r else 0 := by
      have e := ort a b
      unfold all at *
      rw [scale,e]
      split <;> grind
    exact (congrArg all (funext innerEq)).trans (spike b (fun a => u a r))
  have energy : all (fun j => w j * w j) = w r := by
    have eq (j : Fin d) : w j * w j = all (fun a => u a r * (w j * u a j)) := by
      conv => lhs; rhs; unfold w all
      unfold all
      rw [← scale]
      congr 1
      funext a
      grind
    rw [funext eq]
    unfold all
    rw [transpose]
    apply congrArg (sum (List.finRange k))
    funext a
    rw [scale]
    exact congrArg (fun x => u a r * x) (project a)
  have bound : all (fun j => if j = r then w j * w j else 0) ≤ all (fun j => w j * w j) := by
    apply mono
    intro j
    split
    · exact Rat.le_refl
    · by_cases h : 0 ≤ w j
      · exact Rat.mul_nonneg h h
      · have t : 0 ≤ -w j := by grind
        have := Rat.mul_nonneg t t
        grind
  rw [spike r (fun j => w j*w j),energy] at bound
  change w r ≤ 1
  by_cases h : 1 < w r
  · have := Rat.mul_lt_mul_of_pos_right h (show 0 < w r by grind)
    grind
  · grind

theorem frame_of_orthogonal (u : Fin k → Fin d → Rat) (ort : orthogonal u) :
    Frame (fun a j => u a j*u a j) := by
  exact ⟨fun a => by simpa using ort a a,row_cap u ort⟩

theorem orthogonal_cost (u v : Fin k → Fin d → Rat)
    (h : orthogonal u) (g : orthogonal v) (hk : 0 < k)
    (s : Fin d → Rat) (pos : ∀ j, 0 ≤ s j) (cap : ∀ j, s j ≤ 1)
    (gain : ∀ a, all (fun j => s j * (u a j*u a j)) <
        all (fun j => s j * (v a j*v a j))) : k < d :=
  extra_dimension _ _ (frame_of_orthogonal u h) (frame_of_orthogonal v g) hk s pos cap gain
end Distinction.Capacity
