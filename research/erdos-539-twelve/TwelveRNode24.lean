/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn24_b0 : checkBlockP rn24.node block0=true := by decide +kernel
theorem rn24_b1 : checkBlockP rn24.node block1=true := by decide +kernel
theorem rn24_b2 : checkBlockP rn24.node block2=true := by decide +kernel
theorem rn24_b3 : checkBlockP rn24.node (block3.take 5)=true := by decide +kernel
theorem rn24_ok : rcheck rn24=true := by
  apply rcheck_blocks rn24 prefix28
  · exact prefix28_ok
  · simp only [prefix28,List.all_cons,List.all_nil,rn24_b0,rn24_b1,rn24_b2,rn24_b3,Bool.and_self]
#print axioms rn24_ok
end Erdos539Twelve
