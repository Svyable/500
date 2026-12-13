set_option maxHeartbeats 0
namespace TrifferenceMoment

/-! ## The explicit 36-word length-11 code -/

/-- Digit `i` of the base-3 encoding of a word. -/
def digit (w i : Nat) : Nat := (w / 3 ^ i) % 3

/-- Three words triffer if some coordinate shows all three symbols. -/
def triffers (a b c : Nat) : Bool :=
  (List.range 11).any fun i =>
    let x := digit a i
    let y := digit b i
    let z := digit c i
    x != y && y != z && x != z

def code36 : List Nat :=
  [61222, 144422, 53595, 95592, 160081, 9965, 111092, 136212, 24976, 41186, 66306, 151666, 17317, 81077, 167406, 32247, 116176, 123776, 138161, 47370, 73708, 173260, 3011, 89367, 129222, 38191, 104867, 136413, 25942, 109844, 145352, 54561, 59245, 161092, 10283, 94425]

/-- Every triple of distinct positions triffers. -/
def checkCode (code : List Nat) : Bool :=
  (List.range code.length).all fun i =>
    (List.range code.length).all fun j =>
      (List.range code.length).all fun k =>
        !(i < j && j < k) ||
          triffers (code.getD i 0) (code.getD j 0) (code.getD k 0)

theorem code36_length : code36.length = 36 := by decide

theorem code36_nodup : code36.Nodup := by decide

theorem code36_bounded : ∀ w ∈ code36, w < 3 ^ 11 := by decide

/-- **Lower bound core:** the 36 words form a trifferent code, so the
    construction side of `36 ≤ T(11)` is kernel-checked. -/
theorem code36_trifferent : checkCode code36 = true := by decide


#print axioms code36_trifferent
end TrifferenceMoment
#print axioms TrifferenceMoment.code36_length
#print axioms TrifferenceMoment.code36_nodup
#print axioms TrifferenceMoment.code36_bounded
