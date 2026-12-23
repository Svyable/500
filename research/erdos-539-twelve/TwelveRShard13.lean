/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRNode13
import TwelveRNode29
import TwelveRNode45
import TwelveRNode61
import TwelveRNode77
import TwelveRNode93
import TwelveRNode109
import TwelveRNode125
import TwelveRNode141
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def rshard13 : List RNode := [rn13,rn29,rn45,rn61,rn77,rn93,rn109,rn125,rn141]
theorem rshard13_ok : rshard13.all rcheck=true := by
  simp only [rshard13,List.all_cons,List.all_nil,rn13_ok,rn29_ok,rn45_ok,rn61_ok,rn77_ok,rn93_ok,rn109_ok,rn125_ok,rn141_ok,Bool.and_self]
end Erdos539Twelve
