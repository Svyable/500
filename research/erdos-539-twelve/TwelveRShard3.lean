/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRNode3
import TwelveRNode19
import TwelveRNode35
import TwelveRNode51
import TwelveRNode67
import TwelveRNode83
import TwelveRNode99
import TwelveRNode115
import TwelveRNode131
import TwelveRNode147
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def rshard3 : List RNode := [rn3,rn19,rn35,rn51,rn67,rn83,rn99,rn115,rn131,rn147]
theorem rshard3_ok : rshard3.all rcheck=true := by
  simp only [rshard3,List.all_cons,List.all_nil,rn3_ok,rn19_ok,rn35_ok,rn51_ok,rn67_ok,rn83_ok,rn99_ok,rn115_ok,rn131_ok,rn147_ok,Bool.and_self]
end Erdos539Twelve
