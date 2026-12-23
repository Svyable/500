/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRNode15
import TwelveRNode31
import TwelveRNode47
import TwelveRNode63
import TwelveRNode79
import TwelveRNode95
import TwelveRNode111
import TwelveRNode127
import TwelveRNode143
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def rshard15 : List RNode := [rn15,rn31,rn47,rn63,rn79,rn95,rn111,rn127,rn143]
theorem rshard15_ok : rshard15.all rcheck=true := by
  simp only [rshard15,List.all_cons,List.all_nil,rn15_ok,rn31_ok,rn47_ok,rn63_ok,rn79_ok,rn95_ok,rn111_ok,rn127_ok,rn143_ok,Bool.and_self]
end Erdos539Twelve
