import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.Perm

/-! Two-row completion in rank six. A bit denotes the half of a balanced
partition selected by an entry. We use the same bit in both rows. -/
namespace ProofAtlas500.Rota
open Finset

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

abbrev I := Fin 6
abbrev Word := I → Bool
abbrev Side := I → Word

def bit (a b c d e f : Bool) : Word := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

def code (k : Fin 64) : Word := fun i => k.val.testBit i.val
def plus (x y : Word) : Word := fun i => xor (x i) (y i)
def single (j : I) : Word := fun i => decide (i = j)
def fiber (s : Word) (b : Bool) : Finset I := univ.filter fun i => s i = b
def balanced (s : Word) : Prop := ∀ b, (fiber s b).card = 3
instance (s : Word) : Decidable (balanced s) := by unfold balanced; infer_instance
def misses (s v : Word) : Finset I := univ.filter fun i => s i ≠ v i
def fee (s v : Word) : ℕ := (misses s v).card - 4
def sphere : Finset (Fin 64) := univ.filter fun k => balanced (code k)

private theorem on_words (p : Word → Prop)
    (hp : ∀ a b c d e f, p (bit a b c d e f)) (v : Word) : p v := by
  have eq : v = bit (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
    funext i
    fin_cases i <;> rfl
  rw [eq]
  apply hp

private theorem cube_cost : ∀ v : Word, ∑ k : Fin 64, fee (code k) v = 8 := by
  apply on_words
  decide +kernel

private theorem sphere_size : sphere.card = 20 := by decide +kernel

private theorem sphere_cost : ∀ v : Word, ∑ k ∈ sphere, fee (code k) v ≤ 4 := by
  apply on_words
  decide +kernel

private theorem spheres : ∀ v : Word, ∀ j : I, ∃ k : Fin 64,
    balanced (code k) ∧
    (balanced (plus v (code k)) ∨ balanced (plus (plus v (single j)) (code k))) := by
  apply on_words
  decide +kernel

private theorem shift_fee (u v w : Word) : fee (plus u v) w = fee v (plus u w) := by
  have h : misses (plus u v) w = misses v (plus u w) := by
    ext i
    simp only [misses, mem_filter, mem_univ, true_and, plus]
    cases u i <;> cases v i <;> cases w i <;> decide
  unfold fee
  rw [h]

def Half (F : Side) : Prop := ∀ i, balanced (F i)
def Slots (F : Side) (s : Word) (i : I) := fiber (F i) (s i)
def Fits (F : Side) (s : Word) : Prop :=
  ∃ p : Equiv.Perm I, ∀ i, F i (p i) = s i

def bill (F : Side) (s : Word) := ∑ x : I, fee s (fun i => F i x)

private theorem cheap_pair (F G : Side) : ∃ s, bill F s < 2 ∧ bill G s < 2 := by
  have tot (H : Side) : ∑ k : Fin 64, bill H (code k) = 48 := by
    unfold bill
    rw [Finset.sum_comm]
    simp [cube_cost]
  by_contra! h
  have hi : ∑ _k : Fin 64, 2 ≤ ∑ k : Fin 64, (bill F (code k) + bill G (code k)) := by
    refine sum_le_sum fun k _ => ?_
    have := h (code k)
    omega
  rw [sum_add_distrib, tot, tot] at hi
  simp at hi

private theorem cheap_sphere (F : Side) (u : Word) :
    ∃ v, balanced v ∧ bill F (plus u v) < 2 := by
  have tot : ∑ k ∈ sphere, bill F (plus u (code k)) ≤ 24 := by
    unfold bill
    rw [Finset.sum_comm]
    simp only [shift_fee]
    have h : (∑ x : I, ∑ k ∈ sphere, fee (code k) (plus u fun i => F i x)) ≤
        ∑ _x : I, 4 := sum_le_sum fun _ _ => sphere_cost _
    simpa using h
  by_contra! h
  have hi : (∑ _k ∈ sphere, 2) ≤ ∑ k ∈ sphere, bill F (plus u (code k)) :=
    sum_le_sum fun k hk => h _ (mem_filter.mp hk).2
  simp [sphere_size] at hi
  omega

#print axioms cheap_sphere
#print axioms cheap_pair
#print axioms spheres

end ProofAtlas500.Rota
