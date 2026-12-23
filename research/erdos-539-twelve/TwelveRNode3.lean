/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn3_b0 : checkBlockP rn3.node (block0.take 1)=true := by decide +kernel
theorem rn3_ok : rcheck rn3=true := by
  apply rcheck_blocks rn3 prefix0
  · exact prefix0_ok
  · simp only [prefix0,List.all_cons,List.all_nil,rn3_b0,Bool.and_self]
#print axioms rn3_ok
end Erdos539Twelve
