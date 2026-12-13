import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! Order 12. An exterior point selects a partial parallel class in
each of three nine-point groups. A regular group has six lines of
its principal colour and three of each other colour. -/
namespace ProofAtlas500.Plane12
open Finset

set_option maxHeartbeats 8000000

/-- A count at one exterior point, measured relative to the most common colour. -/
structure Counts (t z p n : ℤ) : Prop where
  size : z + p + n = t
  zero : 0 ≤ z
  pos : 0 ≤ p ∧ p ≤ 1
  neg : 0 ≤ n ∧ n ≤ 1

private theorem aligned {t a b c u v w x y z : ℤ}
    (ht : 0 ≤ t ∧ t ≤ 3)
    (A : Counts t a u x) (B : Counts t b v y) (C : Counts t c w z)
    (h : (u+v+w-(x+y+z)) % 3 = 0) :
    a+b+c ≤ a*b + a*c + b*c + (u+v+w)*(x+y+z) := by
  obtain ⟨_, _, _, _⟩ := A
  obtain ⟨_, _, _, _⟩ := B
  obtain ⟨_, _, _, _⟩ := C
  generalize hu : u+v+w = p at *
  generalize hx : x+y+z = n at *
  have hp : 0 ≤ p ∧ p ≤ 3 := by omega
  have hn : 0 ≤ n ∧ n ≤ 3 := by omega
  by_cases he : p = n
  · subst n
    have hh : a+b+c = 3*t - 2*p := by omega
    have ha : a ≤ t := by omega
    have hb : b ≤ t := by omega
    have hc : c ≤ t := by omega
    have ha' : 0 ≤ a := by omega
    have hb' : 0 ≤ b := by omega
    have hc' : 0 ≤ c := by omega
    interval_cases t <;> interval_cases p <;> try omega
    all_goals interval_cases a <;> interval_cases b <;> interval_cases c <;> omega
  · have ha : a = t-1 := by omega
    have hb : b = t-1 := by omega
    have hc : c = t-1 := by omega
    have e : p*n = 0 := by
      rcases (show p = 0 ∨ n = 0 by omega) with h'|h' <;> simp [h']
    rw [ha, hb, hc, e]
    interval_cases t <;> omega

/-- When the three principal colours sum to one, the compensating
colour in the last group has multiplicity three. -/
private theorem shifted {t a b c u v w x y z : ℤ}
    (ht : 0 ≤ t ∧ t ≤ 3)
    (A : Counts t a u x) (B : Counts t b v y) (C : Counts t c w z)
    (h : (u+v+w-(x+y+z)+t) % 3 = 0) :
    3*z*(t-1) + 2*a*b ≤ 2*(a+b)*(t-1) + (a+b)*z := by
  obtain ⟨_, _, _, _⟩ := A
  obtain ⟨_, _, _, _⟩ := B
  obtain ⟨_, _, _, _⟩ := C
  have ha : a ≤ t := by omega
  have hb : b ≤ t := by omega
  have ha' : 0 ≤ a := by omega
  have hb' : 0 ≤ b := by omega
  have hz : 0 ≤ z ∧ z ≤ 1 := by omega
  interval_cases t <;> interval_cases a <;> interval_cases b <;> interval_cases z <;> omega

variable {P L : Type}

structure Measure (P : Type) where
  pts : Finset P
  weight : P → ℤ
  nonneg : ∀ i, 0 ≤ weight i
  scale : ℤ
  positive : 0 < scale

def mass (M : Measure P) (f : P → ℤ) : ℤ :=
  ∑ i ∈ M.pts, M.weight i * f i

def dot (M : Measure P) (f g : P → ℤ) : ℤ :=
  mass M fun i => f i * g i

def load (I : L → P → ℤ) (B : Finset L) (i : P) : ℤ :=
  ∑ l ∈ B, I l i

theorem mass_load {M : Measure P} {I : L → P → ℤ} {B : Finset L}
    (h : ∀ l ∈ B, mass M (I l) = 10*M.scale) :
    mass M (load I B) = B.card * (10*M.scale) := by
  unfold mass load
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl h).trans (by simp)

theorem dot_load {M : Measure P} {I : L → P → ℤ} {A B : Finset L}
    (h : ∀ l ∈ A, ∀ k ∈ B, dot M (I l) (I k) = M.scale) :
    dot M (load I A) (load I B) = (A.card : ℤ) * (B.card : ℤ) * M.scale := by
  unfold dot mass load
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _l ∈ A, ∑ _k ∈ B, M.scale := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (h l hl)
    _ = _ := by simp [mul_assoc]

#print axioms aligned
#print axioms shifted
end ProofAtlas500.Plane12
