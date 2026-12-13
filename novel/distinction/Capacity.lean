import Quantum
set_option autoImplicit false
namespace Distinction.Capacity
open Distinction.Quantum
variable {A B : Type} {k d : Nat}

theorem add (l : List A) (f g : A → Rat) :
    sum l (fun a => f a + g a) = sum l f + sum l g := by
  induction l <;> simp only [sum,List.map_cons,List.foldr_cons,List.map_nil,List.foldr_nil] at * <;> grind

theorem scale (l : List A) (f : A → Rat) (c : Rat) :
    sum l (fun a => c*f a) = c * sum l f := by
  induction l <;> simp only [sum,List.map_cons,List.foldr_cons,List.map_nil,List.foldr_nil] at * <;> grind

theorem constant (l : List A) (c : Rat) : sum l (fun _ => c) = (l.length:Rat)*c := by
  induction l <;> simp only [sum,List.map_cons,List.foldr_cons,List.map_nil,List.foldr_nil,
    List.length_cons,List.length_nil] at * <;> grind

theorem transpose (l : List A) (m : List B) (f : A → B → Rat) :
    sum l (fun a => sum m (f a)) = sum m (fun b => sum l (fun a => f a b)) := by
  induction l with
  | nil =>
    change (0:Rat) = sum m (fun _ => 0)
    rw [constant]; grind
  | cons a l ih =>
    change sum m (f a) + sum l (fun x => sum m (f x)) =
      sum m (fun b => f a b + sum l (fun x => f x b))
    rw [add,ih]

theorem mono (l : List A) (f g : A → Rat) (h : ∀ a, f a ≤ g a) : sum l f ≤ sum l g := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    change f a + sum l f ≤ g a + sum l g
    have := h a
    grind

theorem strict (a : A) (l : List A) (f g : A → Rat) (h : ∀ x, f x < g x)
    (mem : a ∈ l) : sum l f < sum l g := by
  cases l with
  | nil => simp at mem
  | cons b l =>
    have u := h b
    have v := mono l f g (fun x => Rat.le_of_lt (h x))
    change f b + sum l f < g b + sum l g
    grind

def all (f : Fin k → Rat) := sum (List.finRange k) f

theorem const_all (c : Rat) : all (fun _ : Fin k => c) = k*c := by
  rw [all,constant,List.length_finRange]

-- Decoder rows have unit mass. Priors are uniform, success is summed over messages.
theorem noisy_bound (P : Fin k → Fin d → Rat) (D : Fin d → Fin k → Rat)
    (cap : ∀ a h, P a h ≤ 1) (pos : ∀ h a, 0 ≤ D h a)
    (row : ∀ h, all (D h) ≤ 1) :
    all (fun a => all (fun h => P a h * D h a)) ≤ (d:Rat) := by
  unfold all
  rw [transpose]
  have z := mono (List.finRange d) (fun h => sum (List.finRange k) (fun a => P a h * D h a))
    (fun _ => 1) (by
      intro h
      apply Rat.le_trans _ (row h)
      apply mono
      intro a
      have := Rat.mul_le_mul_of_nonneg_right (cap a h) (pos h a)
      grind)
  rw [constant,List.length_finRange] at z
  grind

-- A trace budget for a k-column probability matrix. Row caps model
-- distinguishability in one fixed measurement basis.
def Frame (p : Fin k → Fin d → Rat) :=
  (∀ a, all (p a) = 1) ∧ ∀ j, all (fun a => p a j) ≤ 1

theorem trace (p : Fin k → Fin d → Rat) (h : Frame p) :
    all (fun j => all (fun a => p a j)) = (k:Rat) := by
  unfold all
  rw [← transpose (List.finRange k) (List.finRange d) p]
  have e : (fun a => sum (List.finRange d) (p a)) = fun _ => (1:Rat) := funext h.1
  rw [e,constant,List.length_finRange]
  grind

def value (p : Fin k → Fin d → Rat) (s : Fin d → Rat) (a : Fin k) :=
  all (fun j => s j * p a j)

theorem budget (p : Fin k → Fin d → Rat) (h : Frame p) (s : Fin d → Rat)
    (pos : ∀ j, 0 ≤ s j) : all (value p s) ≤ all s := by
  unfold value all
  rw [transpose]
  apply mono
  intro j
  rw [scale]
  have u := Rat.mul_le_mul_of_nonneg_left (h.2 j) (pos j)
  unfold all at u
  grind

theorem extra_dimension (p q : Fin k → Fin d → Rat) (hp : Frame p) (hq : Frame q)
    (hk : 0 < k) (s : Fin d → Rat) (pos : ∀ j, 0 ≤ s j) (cap : ∀ j, s j ≤ 1)
    (gain : ∀ a, value p s a < value q s a) : k < d := by
  have hi := budget q hq s pos
  have lo := budget p hp (fun j => 1-s j) (fun j => by have := cap j; grind)
  have inc := strict ⟨0,hk⟩ (List.finRange k) _ _ gain (List.mem_finRange _)
  have e (a : Fin k) : value p (fun j => 1-s j) a + value p s a = 1 := by
    unfold value all
    rw [← add]
    have eq : (fun j => (1-s j)*p a j + s j*p a j) = p a := by funext j; grind
    rw [eq]
    exact hp.1 a
  have e1 : all (value p (fun j => 1-s j)) + all (value p s) = (k:Rat) := by
    unfold all
    rw [← add,funext e,constant,List.length_finRange]
    grind
  have e2 : all (fun j => 1-s j) + all s = (d:Rat) := by
    unfold all
    rw [← add,show (fun j => 1-s j+s j) = (fun _ => (1:Rat)) by funext j; grind,
        constant,List.length_finRange]
    grind
  apply Rat.natCast_lt_natCast.mp
  change all _ < all _ at inc
  grind
end Distinction.Capacity

namespace Distinction.Capacity
open Distinction.Quantum
variable {k N : Nat}

theorem linear_step (p : Step N) (x y : Vec k) (r : Rat) :
    evolve p ((fun j => x.1 j+r*y.1 j), x.2+r*y.2) =
    ((fun j => (evolve p x).1 j+r*(evolve p y).1 j), (evolve p x).2+r*(evolve p y).2) := by
  apply Prod.ext
  · funext j
    simp only [evolve,spin,project,total,add,scale]
    grind
  · simp only [evolve,spin,project,total,add,scale]
    grind

-- The orbit is covariant under every injective relabeling of the coordinates.
theorem label_symmetry (p : Step N) (f : Fin k → Fin k)
    (inj : ∀ a b, f a = f b → a = b) (a j : Fin k) (n : Nat) :
    (state p (f a) n).1 (f j) = (state p a n).1 j ∧
    (state p (f a) n).2 = (state p a n).2 := by
  induction n with
  | zero =>
    by_cases e : j = a
    · simp [state,ket,e]
    · have ne : f j ≠ f a := fun h => e (inj _ _ h)
      simp [state,ket,e,ne]
  | succ n ih =>
    have e : total (state p (f a) n) = total (state p a n) :=
      congrArg Prod.fst ((trajectory p (f a) n).trans (trajectory p a n).symm)
    simp only [state,evolve,trajectory,e,ih.1,and_self]
end Distinction.Capacity
