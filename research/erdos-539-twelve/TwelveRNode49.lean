/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn49_b0 : checkBlockP rn49.node block0=true := by decide +kernel
theorem rn49_b1 : checkBlockP rn49.node block1=true := by decide +kernel
theorem rn49_b2 : checkBlockP rn49.node (block2.take 2)=true := by decide +kernel
theorem rn49_ok : rcheck rn49=true := by
  apply rcheck_blocks rn49 prefix17
  · exact prefix17_ok
  · simp only [prefix17,List.all_cons,List.all_nil,rn49_b0,rn49_b1,rn49_b2,Bool.and_self]
#print axioms rn49_ok
end Erdos539Twelve
