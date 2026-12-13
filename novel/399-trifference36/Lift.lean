import Code36
namespace TrifferenceMoment
set_option maxHeartbeats 0

-- Duplicate the first word. Its copies receive 0 and 1, all others 2.
def code37at12 : List Nat :=
  [61222, 61222 + 3^11] ++ code36.tail.map (fun x => x + 2*3^11)

def check12 (c : List Nat) : Bool :=
  (List.range c.length).all fun i =>
    (List.range c.length).all fun j =>
      (List.range c.length).all fun k =>
        !(i < j && j < k) || (List.range 12).any fun t =>
          let a := digit (c.getD i 0) t
          let b := digit (c.getD j 0) t
          let d := digit (c.getD k 0) t
          a != b && b != d && a != d

theorem lift37 : code37at12.length = 37 ∧ code37at12.Nodup ∧
    (∀ w ∈ code37at12, w < 3^12) ∧ check12 code37at12 = true := by decide +kernel
#print axioms lift37
end TrifferenceMoment
