/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn93_b0 : checkBlockP rn93.node block0=true := by decide +kernel
theorem rn93_b1 : checkBlockP rn93.node block1=true := by decide +kernel
theorem rn93_b2 : checkBlockP rn93.node block2=true := by decide +kernel
theorem rn93_b3 : checkBlockP rn93.node block3=true := by decide +kernel
theorem rn93_b4 : checkBlockP rn93.node block4=true := by decide +kernel
theorem rn93_b5 : checkBlockP rn93.node block5=true := by decide +kernel
theorem rn93_ok : rcheck rn93=true := by
  apply rcheck_blocks rn93 prefix47
  · exact prefix47_ok
  · simp only [prefix47,List.all_cons,List.all_nil,rn93_b0,rn93_b1,rn93_b2,rn93_b3,rn93_b4,rn93_b5,Bool.and_self]
#print axioms rn93_ok
end Erdos539Twelve
