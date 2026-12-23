/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRNode9
import TwelveRNode25
import TwelveRNode41
import TwelveRNode57
import TwelveRNode73
import TwelveRNode89
import TwelveRNode105
import TwelveRNode121
import TwelveRNode137
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def rshard9 : List RNode := [rn9,rn25,rn41,rn57,rn73,rn89,rn105,rn121,rn137]
theorem rshard9_ok : rshard9.all rcheck=true := by
  simp only [rshard9,List.all_cons,List.all_nil,rn9_ok,rn25_ok,rn41_ok,rn57_ok,rn73_ok,rn89_ok,rn105_ok,rn121_ok,rn137_ok,Bool.and_self]
end Erdos539Twelve
