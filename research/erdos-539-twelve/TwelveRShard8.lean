/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRNode8
import TwelveRNode24
import TwelveRNode40
import TwelveRNode56
import TwelveRNode72
import TwelveRNode88
import TwelveRNode104
import TwelveRNode120
import TwelveRNode136
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def rshard8 : List RNode := [rn8,rn24,rn40,rn56,rn72,rn88,rn104,rn120,rn136]
theorem rshard8_ok : rshard8.all rcheck=true := by
  simp only [rshard8,List.all_cons,List.all_nil,rn8_ok,rn24_ok,rn40_ok,rn56_ok,rn72_ok,rn88_ok,rn104_ok,rn120_ok,rn136_ok,Bool.and_self]
end Erdos539Twelve
