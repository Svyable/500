/- Copyright 2026 Frontier contributors. Apache-2.0.
Adaptive five-rotation trace counts. A tied pair has table (a,b,b,d). -/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Logic.Relation

namespace UnionClosed.Adaptive

structure Pair where
  a : ℕ
  b : ℕ
  d : ℕ
def Pair.size (p : Pair) := p.a + 2*p.b + p.d
def Pair.hits (p : Pair) := p.b + p.d
def Pair.high (p : Pair) := 2*p.size ≤ 3*p.hits
def Pair.mode (p : Pair) := p.a ≤ p.d ∧ p.b ≤ p.d

theorem mode_of_high {p : Pair} (h : p.high) : p.mode := by
  unfold Pair.high Pair.size Pair.hits at h
  unfold Pair.mode
  omega

/-- The two orbit inventories of the six permutations with 0 fixed. -/
def rows (s : Bool) (a b d : ℕ) :=
  if s then 5*a*b^4 + 10*b^3*d^2 + 10*b*d^4 + d^5
  else 5*a*b^4 + 5*b^4*d + 5*b^2*d^3 + d^5

def hits (s : Bool) (a b d : ℕ) :=
  if s then 2*a*b^4 + 7*b^3*d^2 + 9*b*d^4 + d^5
  else 2*a*b^4 + 3*b^4*d + 4*b^2*d^3 + d^5

theorem spread (a b d : ℕ) (ha : a ≤ d) (hb : b ≤ d) :
    2 * rows true a b d ≤ 3 * hits true a b d := by
  have e : a*b^4 ≤ b*d^4 := by
    calc
      _ = b*(a*b^3) := by ring
      _ ≤ b*(d*d^3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha (Nat.pow_le_pow_left hb _))
      _ = _ := by ring
  simp [rows, hits]
  linarith only [e, Nat.zero_le (b*d^4), Nat.zero_le (b^3*d^2), Nat.zero_le (d^5)]

theorem adjacent (a b d : ℕ) (ha : 2*a ≤ d) (hb : b ≤ d) :
    2 * rows false a b d ≤ 3 * hits false a b d := by
  have e : 2*a*b^4 ≤ b^2*d^3 := by
    calc
      _ = b^2*(2*a*b^2) := by ring
      _ ≤ b^2*(d*d^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ha (Nat.pow_le_pow_left hb _))
      _ = _ := by ring
  have f : d*b^4 ≤ d^5 := by
    calc
      _ ≤ d*d^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
      _ = _ := by ring
  simp [rows, hits]
  linarith only [e, f]

/-- The next maximum need only dominate the copied test coordinate.
No independence or overlap constraint is imposed on the new maximizing pair. -/
def Step (p q : Pair) : Prop :=
  ∃ (s : Bool) (r : ℕ),
    q.size = rows s (p.a^(r+1)) (p.b^(r+1)) (p.d^(r+1)) ∧
    hits s (p.a^(r+1)) (p.b^(r+1)) (p.d^(r+1)) ≤ q.hits

theorem enter {p q : Pair} (ha : 2*p.a ≤ p.d) (hb : p.b ≤ p.d)
    (e : Step p q) : q.high := by
  obtain ⟨s,r,sz,le⟩ := e
  unfold Pair.high
  rw [sz]
  apply le_trans _ (Nat.mul_le_mul_left 3 le)
  cases s
  · apply adjacent _ _ _ _ (Nat.pow_le_pow_left hb _)
    rw [pow_succ, pow_succ, Nat.mul_comm (p.a^r), ← Nat.mul_assoc, Nat.mul_comm (p.d^r)]
    exact Nat.mul_le_mul ha (Nat.pow_le_pow_left (by omega) _)
  · exact spread _ _ _ (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left hb _)

theorem preserve {p q : Pair} (h : p.high) (e : Step p q) : q.high := by
  unfold Pair.high Pair.size Pair.hits at h
  exact enter (by omega) (by omega) e

theorem adaptive {p q : Pair} (hp : p.high) (path : Relation.ReflTransGen Step p q) :
    q.high := by
  induction path with
  | refl => exact hp
  | tail _ h ih => exact preserve ih h


theorem warm_start {p q z : Pair} (m : p.size = 25681) (v : p.hits = 16717)
    (lo : 8359 ≤ p.d) (hi : p.d ≤ 15506) (first : Step p q)
    (path : Relation.ReflTransGen Step q z) : z.high := by
  unfold Pair.size at m
  unfold Pair.hits at v
  exact adaptive (enter (by omega) (by omega) first) path

theorem six_start {z : Pair} (path : Relation.ReflTransGen Step ⟨1,1,3⟩ z) : z.high :=
  adaptive (by unfold Pair.high Pair.hits Pair.size; decide) path

end UnionClosed.Adaptive
