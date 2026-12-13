import Rectangle

/-! Atlas 320. A direct parity obstruction to cyclic order-12 planes.
No hypothesis on a general plane having a cyclic automorphism is made. -/
namespace Atlas.Plane
open Rect

theorem parity (l : IDs) (f g : Nat → Nat) (h : ∀ a ∈ l, f a % 2 = g a % 2) :
    total l f % 2 = total l g % 2 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have p := h a (by simp)
    have q := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    simp only [total,List.map_cons,List.sum_cons] at q ⊢
    omega

theorem diagonal (l : IDs) (f : Nat → Nat → Nat)
    (sym : ∀ a b, f a b = f b a) :
    total l (fun a => total l (f a)) % 2 = total l (fun a => f a a) % 2 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (f a a + total l (f a) +
      total l (fun b => f b a + total l (f b))) % 2 =
      (f a a + total l (fun b => f b b)) % 2
    rw [add, same l (f := fun b => f b a) (g := f a) (fun b _ => sym b a)]
    omega

def hit (z : Int) : Nat := if z % 157 = 0 then 1 else 0
def corr (D : IDs) (k x : Int) :=
  total D fun a => total D fun b => hit (x + a - k * b)

def DifferenceSet12 (D : IDs) : Prop :=
  D.length = 13 ∧ ∀ x, corr D 1 x = if x % 157 = 0 then 13 else 1

theorem double (D : IDs) (size : D.length = 13) (k : Int)
    (h : ∀ x, corr D k x % 2 = 1) (x : Int) : corr D (2*k) x % 2 = 1 := by
  have e : total D (fun b => corr D k (x - k*b)) % 2 = 1 := by
    rw [parity D (fun b => corr D k (x - k*b)) (fun _ => 1) (fun b _ => h (x - k*b)), const, size]
    <;> decide
  unfold corr at e ⊢
  rw [swap D D (fun b a => total D fun c => hit (x - k*b + a - k*c))] at e
  refine Eq.trans ?_ e
  apply parity
  intro a _
  symm
  have sym (b c : Nat) : hit (x - k*b + a - k*c) = hit (x - k*c + a - k*b) := by
    congr 1; omega
  rw [diagonal D (fun b c => hit (x - k*b + a - k*c)) sym]
  apply congrArg (fun n : Nat => n % 2)
  apply same
  intro b _
  rw [Int.mul_assoc 2 k, Int.two_mul]
  congr 1; omega

theorem odd_powers (D : IDs) (h : DifferenceSet12 D) (t : Nat) (x : Int) :
    corr D (2^t) x % 2 = 1 := by
  induction t generalizing x with
  | zero => rw [Int.pow_zero, h.2]; split <;> decide
  | succ t ih => rw [Int.pow_succ']; exact double D h.1 _ ih x

theorem all_residues (D : IDs) (h : DifferenceSet12 D) (x : Int) :
    total D (fun a => hit (x + a + a)) % 2 = 1 := by
  have e := odd_powers D h 26 x
  have p : (2: Int)^26 = 67108864 := by decide
  rw [p] at e
  have eq : corr D 67108864 x = total D (fun a => total D fun b => hit (x + a + b)) := by
    apply same
    intro a _
    apply same
    intro b _
    unfold hit
    have r : (x + a - 67108864 * (b : Int)) % 157 = (x + a + b) % 157 := by omega
    rw [r]
  rw [eq, diagonal D (fun a b => hit (x + a + b)) (by intro a b; congr 1; omega)] at e
  exact e

/-- Every residue would have to occur as twice an element of a 13-entry list. -/
theorem no_cyclic12 (D : IDs) : ¬ DifferenceSet12 D := by
  intro h
  have sub : List.range 157 ⊆ D.map (fun a => (a+a)%157) := by
    intro x hx
    have small := List.mem_range.mp hx
    apply Classical.byContradiction
    intro no
    have zero : total D (fun a => hit (-(x : Int) + a + a)) = total D (fun _ => 0) := by
      apply same
      intro a ha
      unfold hit
      split
      · exfalso
        exact no (List.mem_map.mpr ⟨a, ha, by omega⟩)
      · rfl
    have e := all_residues D h (-(x : Int))
    rw [zero, const, Nat.mul_zero] at e
    omega
  have bad := List.nodup_range.length_le_of_subset sub
  rw [List.length_range, List.length_map, h.1] at bad
  omega

#print axioms double
#print axioms no_cyclic12
end Atlas.Plane
