import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Both
noncomputable section
set_option maxHeartbeats 1500000

/-- Probabilities in the + and - local reference parity classes. -/
structure Pair where
  p : ℝ
  m : ℝ

def Pair.sum (x : Pair) := x.p + x.m
def Pair.diff (x : Pair) := x.p - x.m

def avg (g : ℝ → ℝ) := (g 1+g (-1))/2

/-- Fix one split bit. The other three specify the first three edge
parities freely, and the fourth closes their product to t = ±1. -/
def cycle (x y z w : Pair) (t : ℝ) :=
  avg fun a => avg fun b => avg fun c =>
    (x.sum+a*x.diff)/2*((y.sum+b*y.diff)/2)*((z.sum+c*z.diff)/2)*
      ((w.sum+t*a*b*c*w.diff)/2)

theorem exact_cycle (x y z w : Pair) (t : ℝ) :
    16*cycle x y z w t = x.sum*y.sum*z.sum*w.sum + t*x.diff*y.diff*z.diff*w.diff := by
  unfold cycle avg
  ring

def Pair.complement (x : Pair) : Pair := ⟨1-x.p,1-x.m⟩
def Pair.formal (x : Pair) : Pair := ⟨x.sum,0⟩

theorem square_change (x y z w : Pair) :
    16*(cycle x.complement y.complement z.complement w.complement (-1) -
      cycle x.formal.complement y.formal.complement z.formal.complement w.formal.complement (-1))
      = x.sum*y.sum*z.sum*w.sum - x.diff*y.diff*z.diff*w.diff := by
  rw [mul_sub,exact_cycle,exact_cycle]
  unfold Pair.complement Pair.formal Pair.diff Pair.sum
  ring

theorem rectangle_change (x y z w : Pair) :
    16*(cycle x.formal y.formal z.formal w.formal 1 - cycle x y z w 1)
      = x.sum*y.sum*z.sum*w.sum - x.diff*y.diff*z.diff*w.diff := by
  rw [mul_sub,exact_cycle,exact_cycle]
  unfold Pair.formal Pair.diff Pair.sum
  ring

#print axioms square_change
#print axioms rectangle_change
end
end Both
