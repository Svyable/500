/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn16_b0 : checkBlockP rn16.node block0=true := by decide +kernel
theorem rn16_b1 : checkBlockP rn16.node block1=true := by decide +kernel
theorem rn16_b2 : checkBlockP rn16.node block2=true := by decide +kernel
theorem rn16_b3 : checkBlockP rn16.node block3=true := by decide +kernel
theorem rn16_b4 : checkBlockP rn16.node (block4.take 2)=true := by decide +kernel
theorem rn16_ok : rcheck rn16=true := by
  apply rcheck_blocks rn16 prefix33
  · exact prefix33_ok
  · simp only [prefix33,List.all_cons,List.all_nil,rn16_b0,rn16_b1,rn16_b2,rn16_b3,rn16_b4,Bool.and_self]
#print axioms rn16_ok
end Erdos539Twelve
