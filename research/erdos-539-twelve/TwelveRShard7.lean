/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRNode7
import TwelveRNode23
import TwelveRNode39
import TwelveRNode55
import TwelveRNode71
import TwelveRNode87
import TwelveRNode103
import TwelveRNode119
import TwelveRNode135
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def rshard7 : List RNode := [rn7,rn23,rn39,rn55,rn71,rn87,rn103,rn119,rn135]
theorem rshard7_ok : rshard7.all rcheck=true := by
  simp only [rshard7,List.all_cons,List.all_nil,rn7_ok,rn23_ok,rn39_ok,rn55_ok,rn71_ok,rn87_ok,rn103_ok,rn119_ok,rn135_ok,Bool.and_self]
end Erdos539Twelve
