/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRNode2
import TwelveRNode18
import TwelveRNode34
import TwelveRNode50
import TwelveRNode66
import TwelveRNode82
import TwelveRNode98
import TwelveRNode114
import TwelveRNode130
import TwelveRNode146
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def rshard2 : List RNode := [rn2,rn18,rn34,rn50,rn66,rn82,rn98,rn114,rn130,rn146]
theorem rshard2_ok : rshard2.all rcheck=true := by
  simp only [rshard2,List.all_cons,List.all_nil,rn2_ok,rn18_ok,rn34_ok,rn50_ok,rn66_ok,rn82_ok,rn98_ok,rn114_ok,rn130_ok,rn146_ok,Bool.and_self]
end Erdos539Twelve
