import Cyclic12

/-! Atlas 426. Exact cyclic tilings remain exact after every dyadic
dilation of an odd-cardinality factor. Uses the parity argument from #320. -/
namespace Atlas.Tiling
open Rect Plane

def unitAt (n : Nat) (z : Int) : Nat := if z % (n : Int) = 0 then 1 else 0
def reps (n : Nat) (A B : IDs) (k x : Int) :=
  total A fun a => total B fun b => unitAt n (x - a - k*b)
def Tiles (n : Nat) (A B : IDs) (k : Int) := ∀ x, reps n A B k x = 1

theorem odd_double {n : Nat} {A B : IDs} {k : Int}
    (odd : B.length % 2 = 1) (h : ∀ x, reps n A B k x % 2 = 1) (x : Int) :
    reps n A B (2*k) x % 2 = 1 := by
  have e : total B (fun b => reps n A B k (x - k*b)) % 2 = 1 := by
    rw [parity B (fun b => reps n A B k (x - k*b)) (fun _ => 1) (fun b _ => h (x - k*b)),
      const, Nat.mul_one, odd]
  unfold reps at e ⊢
  rw [swap A B (fun b a => total B fun c => unitAt n (x - k*b - a - k*c))] at e
  refine Eq.trans ?_ e
  apply parity
  intro a _
  symm
  have sym (b c : Nat) : unitAt n (x - k*b - a - k*c) = unitAt n (x - k*c - a - k*b) := by
    congr 1; omega
  rw [diagonal B (fun b c => unitAt n (x - k*b - a - k*c)) sym]
  apply congrArg (fun u : Nat => u % 2)
  apply same
  intro b _
  rw [Int.mul_assoc 2 k, Int.two_mul]
  congr 1; omega

theorem point_mass (m : Nat) (y : Int) (hy : 0 ≤ y) :
    total (List.range m) (fun i => if (i : Int) = y then 1 else 0) =
      if y < (m : Int) then 1 else 0 := by
  induction m with
  | zero => simp [total]; omega
  | succ m ih =>
    rw [List.range_succ]
    simp only [total,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero] at ih ⊢
    rw [ih]
    split <;> split <;> split <;> omega

theorem mass {n : Nat} (hn : 0 < n) (A B : IDs) (k : Int) :
    total (List.range n) (fun i => reps n A B k i) = A.length * B.length := by
  have pos : (0 : Int) < n := by omega
  have single (z : Int) : total (List.range n) (fun i => unitAt n (i-z)) = 1 := by
    have low := Int.emod_nonneg z (show (n : Int) ≠ 0 by omega)
    have high := Int.emod_lt_of_pos z pos
    have eq : total (List.range n) (fun i => unitAt n (i-z)) =
        total (List.range n) (fun i => if (i : Int) = z % (n : Int) then 1 else 0) := by
      apply same
      intro i hi
      have bound : (i : Int) < n := by have := List.mem_range.mp hi; omega
      have e : ((i : Int)-z) % (n : Int) = 0 ↔ (i : Int) = z % (n : Int) := by
        rw [Int.sub_emod, Int.emod_eq_of_lt (by omega) bound]
        constructor
        · intro e
          have zero : (n : Int) ∣ (i : Int) - z % (n : Int) := Int.dvd_of_emod_eq_zero e
          obtain ⟨w,hw⟩ := zero
          have small : -(n : Int) < (n : Int)*w ∧ (n : Int)*w < n := by omega
          have eqw : w = 0 := by
            by_cases p : 1 ≤ w
            · have := Int.mul_le_mul_of_nonneg_left p (show (0 : Int) ≤ n by omega)
              rw [Int.mul_one] at this
              omega
            by_cases q : w ≤ -1
            · have := Int.mul_le_mul_of_nonneg_left q (show (0 : Int) ≤ n by omega)
              rw [Int.mul_neg_one] at this
              omega
            omega
          rw [eqw, Int.mul_zero] at hw
          omega
        · intro eq; rw [eq, Int.sub_self, Int.zero_emod]
      simp only [unitAt, e]
    rw [eq, point_mass n _ low]
    simp [high]
  unfold reps
  rw [swap A (List.range n) (fun i a => total B fun b => unitAt n (i - a - k*b)), ← const A B.length]
  apply same
  intro a _
  rw [swap B (List.range n) (fun i b => unitAt n (i - a - k*b))]
  have eq : total B (fun b => total (List.range n) (fun i => unitAt n (i - a - k*b))) =
      total B (fun _ => 1) := by
    apply same
    intro b _
    simp only [Int.sub_sub]
    exact single _
  rw [eq,const,Nat.mul_one]

theorem exact_of_mass (l : IDs) (f : Nat → Nat)
    (lo : ∀ a, 1 ≤ f a) (eq : total l f = l.length) : ∀ a ∈ l, f a = 1 := by
  have lower (s : IDs) : s.length ≤ total s f := by
    induction s with
    | nil => exact Nat.le_refl 0
    | cons a s ih =>
      have := lo a
      simp only [total,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
      omega
  induction l with
  | nil => simp
  | cons a s ih =>
    have := lower s
    have ha := lo a
    change f a + total s f = s.length + 1 at eq
    intro b hb
    rcases List.mem_cons.mp hb with e|e
    · subst b; omega
    exact ih (by omega) _ e

theorem dyadic {n : Nat} (hn : 0 < n) {A B : IDs}
    (odd : B.length % 2 = 1) (h : Tiles n A B 1) (t : Nat) :
    ∀ x ∈ List.range n, reps n A B (2^t) x = 1 := by
  have par (j : Nat) : ∀ x, reps n A B (2^j) x % 2 = 1 := by
    induction j with
    | zero => intro x; rw [Int.pow_zero, h x]
    | succ j ih => rw [Int.pow_succ']; exact odd_double odd ih
  have sz := mass hn A B 1
  have eq := same (List.range n) (f := fun i => reps n A B 1 i) (g := fun _ => 1)
    (fun i _ => h i)
  rw [eq, const, Nat.mul_one] at sz
  exact exact_of_mass _ (fun i => reps n A B (2^t) i)
    (fun i => by have := par t i; omega) ((mass hn A B _).trans sz.symm)

#print axioms odd_double
#print axioms dyadic
end Atlas.Tiling
