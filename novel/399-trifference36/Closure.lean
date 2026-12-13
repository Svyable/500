import Code36
namespace TrifferenceMoment
set_option maxHeartbeats 0
set_option maxRecDepth 10000

-- Bit w denotes the ternary word encoded by w. Digit i repeats every 3^(i+1).
def allBits : Nat := (1 <<< 177147) - 1
def stripe (i d : Nat) : Nat :=
  let r := 3^i
  (allBits / ((1 <<< (3*r)) - 1) * ((1 <<< r) - 1)) <<< (d*r)

def passPair (a b : Nat) : Nat :=
  (List.range 11).foldl (fun m i =>
    let x := digit a i
    let y := digit b i
    if x == y then m else m ||| stripe i (3-x-y)) 0

def pool (s : List Nat) : Nat :=
  s.foldl (fun m a => s.foldl (fun u b =>
    if a < b then u &&& passPair a b else u) m) allBits

def bits (s : List Nat) : Nat := s.foldl (fun m w => m ||| (1 <<< w)) 0
def block (j : Nat) := (code36.drop (9*j)).take 9
def rest (j : Nat) := code36.take (9*j) ++ code36.drop (9*j+9)

theorem closure0 : pool (rest 0) = bits (block 0) := by decide +kernel
theorem closure1 : pool (rest 1) = bits (block 1) := by decide +kernel
theorem closure2 : pool (rest 2) = bits (block 2) := by decide +kernel
theorem closure3 : pool (rest 3) = bits (block 3) := by decide +kernel
#print axioms closure0
#print axioms closure1
#print axioms closure2
#print axioms closure3
end TrifferenceMoment

namespace TrifferenceMoment
-- Run 177147 greedy matching searches in parallel, one bit per candidate.
-- For each vertex, the mask stores candidates where it has already been used.
structure State where
  used : List Nat
  one : Nat
  two : Nat
  three : Nat

def step (s : State) (i j : Nat) : State :=
  let u := s.used.getD i 0
  let v := s.used.getD j 0
  let good := passPair (code36.getD i 0) (code36.getD j 0)
  let take := allBits ^^^ (good ||| u ||| v)
  ⟨(s.used.set i (u ||| take)).set j (v ||| take),
   s.one ||| take, s.two ||| (s.one &&& take), s.three ||| (s.two &&& take)⟩

def greedy : State :=
  (List.range 36).foldl (fun s i =>
    (List.range 36).foldl (fun t j => if i < j then step t i j else t) s)
    ⟨List.replicate 36 0,0,0,0⟩

theorem threeDisjoint : greedy.three = (allBits ^^^ bits code36) := by decide +kernel
#print axioms threeDisjoint
end TrifferenceMoment
