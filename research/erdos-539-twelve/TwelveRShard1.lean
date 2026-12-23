/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRNode1
import TwelveRNode17
import TwelveRNode33
import TwelveRNode49
import TwelveRNode65
import TwelveRNode81
import TwelveRNode97
import TwelveRNode113
import TwelveRNode129
import TwelveRNode145
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def rshard1 : List RNode := [rn1,rn17,rn33,rn49,rn65,rn81,rn97,rn113,rn129,rn145]
theorem rshard1_ok : rshard1.all rcheck=true := by
  simp only [rshard1,List.all_cons,List.all_nil,rn1_ok,rn17_ok,rn33_ok,rn49_ok,rn65_ok,rn81_ok,rn97_ok,rn113_ok,rn129_ok,rn145_ok,Bool.and_self]
end Erdos539Twelve
