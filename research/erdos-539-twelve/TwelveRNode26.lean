/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn26_b0 : checkBlockP rn26.node block0=true := by decide +kernel
theorem rn26_b1 : checkBlockP rn26.node block1=true := by decide +kernel
theorem rn26_b2 : checkBlockP rn26.node block2=true := by decide +kernel
theorem rn26_b3 : checkBlockP rn26.node (block3.take 3)=true := by decide +kernel
theorem rn26_ok : rcheck rn26=true := by
  apply rcheck_blocks rn26 prefix26
  · exact prefix26_ok
  · simp only [prefix26,List.all_cons,List.all_nil,rn26_b0,rn26_b1,rn26_b2,rn26_b3,Bool.and_self]
#print axioms rn26_ok
end Erdos539Twelve
