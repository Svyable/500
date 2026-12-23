/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn0_b0 : checkBlockP rn0.node block0=true := by decide +kernel
theorem rn0_b1 : checkBlockP rn0.node (block1.take 1)=true := by decide +kernel
theorem rn0_ok : rcheck rn0=true := by
  apply rcheck_blocks rn0 prefix8
  · exact prefix8_ok
  · simp only [prefix8,List.all_cons,List.all_nil,rn0_b0,rn0_b1,Bool.and_self]
#print axioms rn0_ok
end Erdos539Twelve
