/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRNode10
import TwelveRNode26
import TwelveRNode42
import TwelveRNode58
import TwelveRNode74
import TwelveRNode90
import TwelveRNode106
import TwelveRNode122
import TwelveRNode138
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def rshard10 : List RNode := [rn10,rn26,rn42,rn58,rn74,rn90,rn106,rn122,rn138]
theorem rshard10_ok : rshard10.all rcheck=true := by
  simp only [rshard10,List.all_cons,List.all_nil,rn10_ok,rn26_ok,rn42_ok,rn58_ok,rn74_ok,rn90_ok,rn106_ok,rn122_ok,rn138_ok,Bool.and_self]
end Erdos539Twelve
