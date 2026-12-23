/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn7_b0 : checkBlockP rn7.node block0=true := by decide +kernel
theorem rn7_b1 : checkBlockP rn7.node block1=true := by decide +kernel
theorem rn7_b2 : checkBlockP rn7.node block2=true := by decide +kernel
theorem rn7_b3 : checkBlockP rn7.node block3=true := by decide +kernel
theorem rn7_b4 : checkBlockP rn7.node block4=true := by decide +kernel
theorem rn7_b5 : checkBlockP rn7.node (block5.take 1)=true := by decide +kernel
theorem rn7_ok : rcheck rn7=true := by
  apply rcheck_blocks rn7 prefix40
  · exact prefix40_ok
  · simp only [prefix40,List.all_cons,List.all_nil,rn7_b0,rn7_b1,rn7_b2,rn7_b3,rn7_b4,rn7_b5,Bool.and_self]
#print axioms rn7_ok
end Erdos539Twelve
