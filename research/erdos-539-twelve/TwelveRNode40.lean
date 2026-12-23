/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn40_b0 : checkBlockP rn40.node block0=true := by decide +kernel
theorem rn40_b1 : checkBlockP rn40.node block1=true := by decide +kernel
theorem rn40_b2 : checkBlockP rn40.node (block2.take 6)=true := by decide +kernel
theorem rn40_ok : rcheck rn40=true := by
  apply rcheck_blocks rn40 prefix21
  · exact prefix21_ok
  · simp only [prefix21,List.all_cons,List.all_nil,rn40_b0,rn40_b1,rn40_b2,Bool.and_self]
#print axioms rn40_ok
end Erdos539Twelve
