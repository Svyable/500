/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRNode0
import TwelveRNode16
import TwelveRNode32
import TwelveRNode48
import TwelveRNode64
import TwelveRNode80
import TwelveRNode96
import TwelveRNode112
import TwelveRNode128
import TwelveRNode144
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def rshard0 : List RNode := [rn0,rn16,rn32,rn48,rn64,rn80,rn96,rn112,rn128,rn144]
theorem rshard0_ok : rshard0.all rcheck=true := by
  simp only [rshard0,List.all_cons,List.all_nil,rn0_ok,rn16_ok,rn32_ok,rn48_ok,rn64_ok,rn80_ok,rn96_ok,rn112_ok,rn128_ok,rn144_ok,Bool.and_self]
end Erdos539Twelve
