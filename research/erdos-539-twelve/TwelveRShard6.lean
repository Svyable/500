/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRNode6
import TwelveRNode22
import TwelveRNode38
import TwelveRNode54
import TwelveRNode70
import TwelveRNode86
import TwelveRNode102
import TwelveRNode118
import TwelveRNode134
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def rshard6 : List RNode := [rn6,rn22,rn38,rn54,rn70,rn86,rn102,rn118,rn134]
theorem rshard6_ok : rshard6.all rcheck=true := by
  simp only [rshard6,List.all_cons,List.all_nil,rn6_ok,rn22_ok,rn38_ok,rn54_ok,rn70_ok,rn86_ok,rn102_ok,rn118_ok,rn134_ok,Bool.and_self]
end Erdos539Twelve
