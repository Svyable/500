/-! # Trifference: support relaxation witness and singleton bridge.
Candidate core-only Lean source; independent kernel replay required.
The family is NOT a ternary code; it falsifies support-only obstruction.
-/
namespace TrifferenceLift

def bit (m i : Nat) : Bool := (m / 2 ^ i) % 2 == 1
def weight (m : Nat) : Nat := ((List.range 10).filter (bit m)).length
def supports : List Nat :=
  [35,70,97,140,194,280,388,529,560,776,
   73,137,145,146,274,290,292,548,580,584,
   23,46,92,184,368,449,523,736,773,898,
   43,86,172,344,353,389,533,688,706,778]

def count (F : List Nat) (i : Nat) : Nat :=
  (F.filter fun m => bit m i).length
def pairCount (F : List Nat) (i j : Nat) : Nat :=
  (F.filter fun m => bit m i && bit m j).length
def singleton (a b c i : Nat) : Bool :=
  let x := bit a i
  let y := bit b i
  let z := bit c i
  (x && !y && !z) || (!x && y && !z) || (!x && !y && z)

def thin (F : List Nat) : Bool :=
  (List.range F.length).all fun i =>
    (List.range F.length).all fun j =>
      (List.range F.length).all fun k =>
        !(i < j && j < k) ||
        (List.range 10).any (singleton (F.getD i 0) (F.getD j 0) (F.getD k 0))

theorem supports_size : supports.length = 40 := by decide
theorem supports_distinct : supports.Nodup := by decide
theorem support_weights :
    (supports.filter fun m => weight m == 3).length = 20 ∧
    (supports.filter fun m => weight m == 4).length = 20 := by decide
theorem support_margins :
    ((List.range 10).all fun i => count supports i == 14) = true := by decide
theorem support_pair_margins :
    ((List.range 10).all fun i =>
      (List.range 10).all fun j =>
        i == j || pairCount supports i j == 4) = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem support_thin : thin supports = true := by decide

theorem duplicate_falsifier : thin [35,35,35] = false := by decide

/-- All three symbols at a coordinate imply exactly one heavy symbol (2). -/
theorem rainbow_has_singleton_heavy :
    ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      (a = 2 ∧ b ≠ 2 ∧ c ≠ 2) ∨
      (a ≠ 2 ∧ b = 2 ∧ c ≠ 2) ∨
      (a ≠ 2 ∧ b ≠ 2 ∧ c = 2) := by decide

/-- At a sole possible rainbow coordinate with the first word heavy,
    the other two must have opposite light symbols. -/
theorem rainbow_lights_opposite :
    ∀ a b c : Fin 3, a = 2 → a ≠ b → b ≠ c → a ≠ c →
      (b = 0 ∧ c = 1) ∨ (b = 1 ∧ c = 0) := by decide

end TrifferenceLift

#print axioms TrifferenceLift.support_thin
#print axioms TrifferenceLift.rainbow_has_singleton_heavy
#print axioms TrifferenceLift.rainbow_lights_opposite
