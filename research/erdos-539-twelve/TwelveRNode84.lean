/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn84_b0 : checkBlockP rn84.node block0=true := by decide +kernel
theorem rn84_b1 : checkBlockP rn84.node (block1.take 5)=true := by decide +kernel
theorem rn84_ok : rcheck rn84=true := by
  apply rcheck_blocks rn84 prefix12
  · exact prefix12_ok
  · simp only [prefix12,List.all_cons,List.all_nil,rn84_b0,rn84_b1,Bool.and_self]
#print axioms rn84_ok
end Erdos539Twelve
