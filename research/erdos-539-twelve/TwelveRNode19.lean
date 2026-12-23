/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn19_b0 : checkBlockP rn19.node block0=true := by decide +kernel
theorem rn19_b1 : checkBlockP rn19.node block1=true := by decide +kernel
theorem rn19_b2 : checkBlockP rn19.node block2=true := by decide +kernel
theorem rn19_b3 : checkBlockP rn19.node (block3.take 6)=true := by decide +kernel
theorem rn19_ok : rcheck rn19=true := by
  apply rcheck_blocks rn19 prefix29
  · exact prefix29_ok
  · simp only [prefix29,List.all_cons,List.all_nil,rn19_b0,rn19_b1,rn19_b2,rn19_b3,Bool.and_self]
#print axioms rn19_ok
end Erdos539Twelve
