/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn41_b0 : checkBlockP rn41.node block0=true := by decide +kernel
theorem rn41_b1 : checkBlockP rn41.node block1=true := by decide +kernel
theorem rn41_b2 : checkBlockP rn41.node (block2.take 7)=true := by decide +kernel
theorem rn41_ok : rcheck rn41=true := by
  apply rcheck_blocks rn41 prefix22
  · exact prefix22_ok
  · simp only [prefix22,List.all_cons,List.all_nil,rn41_b0,rn41_b1,rn41_b2,Bool.and_self]
#print axioms rn41_ok
end Erdos539Twelve
