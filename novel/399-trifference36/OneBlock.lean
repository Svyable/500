import Closure
namespace TrifferenceMoment
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def base9 : List Nat :=  [0, 86359, 172718, 35426, 101856, 128437, 50923, 77504, 143934]

def plus11 (x y : Nat) : Nat :=
  (List.range 11).foldl (fun s i => s + (digit x i + digit y i) % 3 * 3^i) 0

-- Parallel population count in 262144 bits, doubling the lane width per round.
def weight (x : Nat) : Nat :=
  (List.range 18).foldl (fun a i =>
    let k := 2^i
    let m := ((1 <<< 262144) - 1) / ((1 <<< k) + 1)
    (a &&& m) + ((a >>> k) &&& m)) x

theorem candidates : weight (pool base9) = 51408 := by decide +kernel
#print axioms candidates
def doubleSize (r : Nat) : Nat :=
  weight (pool (base9 ++ base9.map (plus11 r)))

theorem pairSizes0 : ([43, 4688, 383, 313, 341] : List Nat).map doubleSize = [0, 0, 387, 369, 0] := by decide +kernel
#print axioms pairSizes0
theorem pairSizes5 : ([394, 395, 356, 367, 338] : List Nat).map doubleSize = [369, 351, 387, 513, 144] := by decide +kernel
#print axioms pairSizes5
theorem pairSizes10 : ([6928, 286, 329, 259, 124] : List Nat).map doubleSize = [216, 513, 0, 0, 0] := by decide +kernel
#print axioms pairSizes10
theorem pairSizes15 : ([368, 340, 149, 365, 4769] : List Nat).map doubleSize = [405, 0, 144, 513, 0] := by decide +kernel
#print axioms pairSizes15
theorem pairSizes20 : ([2501, 2312, 314, 125, 312] : List Nat).map doubleSize = [369, 0, 369, 0, 0] := by decide +kernel
#print axioms pairSizes20
theorem pairSizes25 : ([2339, 8900, 140, 98, 353] : List Nat).map doubleSize = [0, 0, 0, 0, 0] := by decide +kernel
#print axioms pairSizes25
end TrifferenceMoment
