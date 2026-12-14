import Return
import Noise
import ClassicalCost
set_option autoImplicit false
namespace Distinction.Dephase
open Distinction.Capacity Distinction.Quantum Distinction.ClassicalCost
variable {k d : Nat}

-- The label is i. Only coordinates i and j have support.
structure Block where
  a : Rat
  b : Rat
  c : Rat

def form (x : Block) (u v : Rat) := x.a*u*u + 2*x.c*u*v + x.b*v*v
def half (x : Block) : Block := ⟨x.a,x.b,x.c/2⟩
def path (e : Rat) (n : Nat) : Block := ⟨1-e,e,e*low n⟩
def valid (x : Block) := x.a+x.b = 1 ∧ ∀ u v, 0 ≤ form x u v

private theorem square (a : Rat) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have b : 0 ≤ -a := by grind
    have := Rat.mul_nonneg b b
    grind

theorem convex (x : Block) (u v : Rat) :
    form (half x) u v = (form x u v + (x.a*u*u+x.b*v*v))/2 := by
  simp only [form,half]
  grind

theorem evolve (e : Rat) (n : Nat) : path e (n+1) = half (path e n) := by
  simp only [path,half,low]
  congr 1
  grind

theorem density (e : Rat) (he : 0 < e) (small : 2*e ≤ 1) (n : Nat) :
    valid (path e n) := by
  have a := rising_forever n
  have g := Rat.mul_le_mul_of_nonneg_left a.2.1 (Rat.le_of_lt he)
  have c := Rat.mul_pos he a.1
  constructor
  · simp only [path]; grind
  · intro u v
    have p := Rat.mul_nonneg (show 0 ≤ 1-e-e*low n by grind) (square u)
    have q := Rat.mul_nonneg (show 0 ≤ e-e*low n by grind) (square v)
    have r := Rat.mul_nonneg (Rat.le_of_lt c) (square (u+v))
    simp only [form,path]
    grind

def nextLabel (hk : 2 ≤ k) (i : Fin k) : Fin k :=
  if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩

theorem other (hk : 2 ≤ k) (i : Fin k) : nextLabel hk i ≠ i := by
  unfold nextLabel
  split <;> intro e <;> have := congrArg Fin.val e <;> simp only at this <;> omega

def output (hk : 2 ≤ k) (i : Fin k) (x : Block) (j : Fin k) :=
  (if j = i then x.a else 0) + (if j = nextLabel hk i then x.b else 0)

theorem decode (hk : 2 ≤ k) (i : Fin k) (e : Rat) (n : Nat) :
    output hk i (path e n) i = 1-e ∧ all (output hk i (path e n)) = 1 := by
  constructor
  · simp [output,path,Ne.symm (other hk i)]; grind
  · unfold output all
    rw [add]
    have a := spike i (fun _ => (path e n).a)
    have b := spike (nextLabel hk i) (fun _ => (path e n).b)
    unfold all at a b
    rw [a,b]
    simp only [path]
    grind

-- Expectation of the complement of the uniform-vector projector.
def score (k : Nat) (x : Block) := 1-(x.a+x.b+2*x.c)*(k:Rat)⁻¹

theorem infinite_gain (hk : 2 ≤ k) (e : Rat) (he : 0 < e) (n : Nat) :
    score k (path e n) < score k (path e (n+1)) := by
  have h := rising_forever n
  have m := Rat.mul_lt_mul_of_pos_left (show low (n+1) < low n by grind) he
  have v := Rat.mul_lt_mul_of_pos_right m
    (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (show 0 < k by omega)))
  simp only [score,path]
  grind

theorem bounded_score (hk : 2 ≤ k) (e : Rat) (he : 0 < e) (small : 2*e ≤ 1) (n : Nat) :
    0 ≤ score k (path e n) ∧ score k (path e n) < 1 := by
  have h := rising_forever n
  have high := Rat.mul_le_mul_of_nonneg_left h.2.1 (Rat.le_of_lt he)
  have lo := Rat.mul_pos he h.1
  have a : (2:Rat) ≤ k := Rat.natCast_le_natCast.mpr hk
  have hp : (0:Rat) < k := by grind
  have inv := Rat.inv_pos.mpr hp
  have cancel := Rat.mul_inv_cancel _ (Rat.ne_of_gt hp)
  have b := Rat.mul_le_mul_of_nonneg_right (show 1+2*(e*low n) ≤ (k:Rat) by grind)
    (Rat.le_of_lt inv)
  have c := Rat.mul_pos (show 0 < 1+2*(e*low n) by grind) inv
  simp only [score,path]
  grind

theorem dimension (e : Rat) (tiny : (k:Rat)*e < 1)
    (success : Fin k → Rat) (budget : all success ≤ d)
    (recovery : ∀ a, 1-e ≤ success a) : k ≤ d := by
  have t := mono (List.finRange k) _ _ recovery
  rw [constant,List.length_finRange] at t
  unfold all at budget
  have lt : (k:Rat) < (d:Rat)+1 := by grind
  have v : k < d+1 := Rat.natCast_lt_natCast.mp (by simpa using lt)
  omega

-- No closed finite-dimensional isometric dilation can reproduce this score forever.
theorem no_closed_clock (hk : 2 ≤ k) (e : Rat) (he : 0 < e)
    (x : Nat → Fin d → Rat) (bounded : ∀ i r, -1 ≤ x i r ∧ x i r ≤ 1)
    (iso : ∀ i j, Return.gap (x (i+1)) (x (j+1)) = Return.gap (x i) (x j))
    (cont : ∀ δ : Rat, 0 < δ → ∃ ε : Rat, 0 < ε ∧ ∀ n, Return.gap (x 0) (x n) < ε →
      score k (path e n) < score k (path e 0)+δ) : False := by
  have up (i j : Nat) (le : i ≤ j) : score k (path e i) ≤ score k (path e j) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
    clear le
    induction n with
    | zero => exact Rat.le_refl
    | succ n ih => exact Rat.le_trans ih (Rat.le_of_lt (infinite_gain hk e he _))
  have eq := Return.no_arrow x bounded iso (fun n => score k (path e n)) up cont 1
  have := infinite_gain hk e he 0
  rw [eq] at this
  exact Rat.lt_irrefl this
end Distinction.Dephase
