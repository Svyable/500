import Std

namespace ReciprocalMatching

/-- Count the entries of a list excluded by a candidate set. -/
def missing (A : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => (if A x then 0 else 1) + missing A xs

theorem perm_missing (A : Nat → Bool) {xs ys : List Nat} (h : xs.Perm ys) :
    missing A xs = missing A ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [missing, ih]
  | swap => simp only [missing]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem prefix_missing (A : Nat → Bool) (xs ys : List Nat) :
    missing A xs ≤ missing A (xs ++ ys) := by
  induction xs with
  | nil => simp [missing]
  | cons x xs ih => simpa only [List.cons_append, missing] using
      Nat.add_le_add_left ih (if A x then 0 else 1)

def avoids (k : Nat) (A : Nat → Bool) : Prop :=
  ∀ x y, A x = true → A y = true → x ≠ y → ¬ x + y ∣ k * x * y

/-- Each edge of a matching in the bipartite double cover charges at least one omission.
The two endpoint lists separately extend to permutations of the same ambient list. -/
theorem double_cover {k : Nat} {A : Nat → Bool} (ha : avoids k A)
    (ambient left right : List Nat) (edges : List (Nat × Nat))
    (hl : (edges.map Prod.fst ++ left).Perm ambient)
    (hr : (edges.map Prod.snd ++ right).Perm ambient)
    (valid : ∀ e ∈ edges, e.1 ≠ e.2 ∧ e.1 + e.2 ∣ k * e.1 * e.2) :
    edges.length ≤ 2 * missing A ambient := by
  have charge : edges.length ≤ missing A (edges.map Prod.fst) +
      missing A (edges.map Prod.snd) := by
    clear hl hr
    induction edges with
    | nil => simp
    | cons e es ih =>
      obtain ⟨hne, hd⟩ := valid e (by simp)
      have h := ih (fun f hf => valid f (List.mem_cons_of_mem _ hf))
      have hn := fun hx hy => ha e.1 e.2 hx hy hne hd
      simp only [List.length_cons, List.map_cons, missing]
      split <;> split <;> first | omega | contradiction | exact False.elim (hn (by assumption) (by assumption))
  have l := prefix_missing A (edges.map Prod.fst) left
  have r := prefix_missing A (edges.map Prod.snd) right
  rw [perm_missing A hl] at l
  rw [perm_missing A hr] at r
  omega

/-- Restricting to multiples of a positive integer and scaling back preserves avoidance. -/
theorem scale {k m : Nat} {A : Nat → Bool} (ha : avoids k A) (hm : 0 < m) :
    avoids k (fun x => A (m * x)) := by
  intro x y hx hy hne hd
  apply ha _ _ hx hy (fun e => hne (Nat.eq_of_mul_eq_mul_left hm e))
  obtain ⟨t, ht⟩ := hd
  refine ⟨m * t, ?_⟩
  rw [← Nat.left_distrib]
  calc
    _ = m * m * (k * x * y) := by ac_rfl
    _ = _ := by rw [ht]; ac_rfl

#print axioms scale
#print axioms double_cover
end ReciprocalMatching
