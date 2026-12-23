/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn36_b0 : checkBlockP rn36.node block0=true := by decide +kernel
theorem rn36_b1 : checkBlockP rn36.node block1=true := by decide +kernel
theorem rn36_b2 : checkBlockP rn36.node block2=true := by decide +kernel
theorem rn36_b3 : checkBlockP rn36.node block3=true := by decide +kernel
theorem rn36_b4 : checkBlockP rn36.node block4=true := by decide +kernel
theorem rn36_b5 : checkBlockP rn36.node block5=true := by decide +kernel
theorem rn36_b6 : checkBlockP rn36.node block6=true := by decide +kernel
theorem rn36_b7 : checkBlockP rn36.node block7=true := by decide +kernel
theorem rn36_b8 : checkBlockP rn36.node (block8.take 7)=true := by decide +kernel
theorem rn36_ok : rcheck rn36=true := by
  apply rcheck_blocks rn36 prefix70
  · exact prefix70_ok
  · simp only [prefix70,List.all_cons,List.all_nil,rn36_b0,rn36_b1,rn36_b2,rn36_b3,rn36_b4,rn36_b5,rn36_b6,rn36_b7,rn36_b8,Bool.and_self]
#print axioms rn36_ok
end Erdos539Twelve
