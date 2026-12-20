import Rotation
namespace Ryser.Exchange

variable {n : Nat} {p q : Order n}

private def inversions (p : Order n) : List (Fin n) → Nat
  | [] => 0
  | x :: xs => xs.countP (fun y => decide (p y < p x)) + inversions p xs

private theorem reorder {xs ys : List (Fin n)} (pm : xs.Perm ys) (nd : xs.Nodup)
    (v : Valid p) (w : Valid q) :
    (inversions p xs + inversions q xs) % 2 = (inversions p ys + inversions q ys) % 2 := by
  induction pm with
  | nil => rfl
  | cons a pm ih =>
    simp only [inversions,pm.countP_eq]
    have := ih (List.nodup_cons.mp nd).2
    omega
  | swap a b l =>
    have ne : b ≠ a := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
    have pa : p b ≠ p a := fun e => ne (inj v e)
    have qa : q b ≠ q a := fun e => ne (inj w e)
    simp only [inversions,List.countP_cons,decide_eq_true_eq]
    split <;> split <;> split <;> split <;> omega
  | trans h _ ih jh => exact (ih nd).trans (jh (h.nodup_iff.mp nd))

private theorem same_inv {xs : List (Fin n)} (h : ∀ i ∈ xs, p i = q i) :
    inversions p xs = inversions q xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [inversions, h a (by simp),ih (fun i hi => h i (by simp [hi]))]
    congr 1
    apply List.countP_congr
    intro i hi
    simp [h i (List.mem_cons_of_mem _ hi)]

def signBit (p : Order n) := inversions p (List.finRange n) % 2

theorem swap_parity (v : Valid p) {i j : Fin n} (ne : i ≠ j) :
    signBit p + signBit (swap p i j) = 1 := by
  let xs := ((List.finRange n).erase i).erase j
  have sub : (List.finRange n).Perm (i :: j :: xs) :=
    (List.perm_cons_erase (List.mem_finRange i)).trans
      (.cons i (List.perm_cons_erase ((List.mem_erase_of_ne ne.symm).mpr (List.mem_finRange j))))
  have nd := sub.nodup_iff.mp (List.nodup_finRange _)
  have eq : ∀ a ∈ xs, swap p i j a = p a := by
    intro a ha
    have ai : a ≠ i := by rintro rfl; exact (List.nodup_cons.mp nd).1 (by simp [ha])
    have aj : a ≠ j := by rintro rfl; exact (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 ha
    simp [swap,ai,aj]
  have cnt (x : Fin n) :
      xs.countP (fun y => decide (swap p i j y < p x)) =
        xs.countP (fun y => decide (p y < p x)) := by
    apply List.countP_congr
    intro a ha
    simp [eq a ha]
  have e := reorder sub (List.nodup_finRange _) v (swap_valid v i j)
  have a : swap p i j i = p j := by simp [swap]
  have b : swap p i j j = p i := by simp [swap,ne.symm]
  have diff : p i ≠ p j := fun h => ne (inj v h)
  simp only [inversions,a,b,List.countP_cons,decide_eq_true_eq,cnt,same_inv eq] at e
  unfold signBit
  split at e <;> split at e <;> omega

end Ryser.Exchange

namespace Ryser.Exchange

/-- Remove a unit of unused budget when endpoint parity forces it. -/
theorem Route.trim {n d : Nat} {L : Square n} {p t : Order n} (h : Route L t p (d+1))
    (e : (signBit p + signBit t) % 2 = d % 2) : Route L t p d := by
  induction d generalizing p with
  | zero =>
    cases h with
    | stop v cap => exact .stop v cap
    | step v _ _ _ ne tail =>
      have bit := swap_parity v ne
      cases tail with
      | stop => omega
  | succ d ih =>
    cases h with
    | stop v cap => exact .stop v cap
    | step v cap i j ne tail =>
      have bit := swap_parity v ne
      exact .step v cap i j ne (ih tail (by omega))

end Ryser.Exchange
