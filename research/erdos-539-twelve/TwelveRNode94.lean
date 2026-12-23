/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn94_b0 : checkBlockP rn94.node block0=true := by decide +kernel
theorem rn94_b1 : checkBlockP rn94.node block1=true := by decide +kernel
theorem rn94_b2 : checkBlockP rn94.node block2=true := by decide +kernel
theorem rn94_b3 : checkBlockP rn94.node block3=true := by decide +kernel
theorem rn94_b4 : checkBlockP rn94.node block4=true := by decide +kernel
theorem rn94_b5 : checkBlockP rn94.node block5=true := by decide +kernel
theorem rn94_b6 : checkBlockP rn94.node block6=true := by decide +kernel
theorem rn94_b7 : checkBlockP rn94.node block7=true := by decide +kernel
theorem rn94_b8 : checkBlockP rn94.node (block8.take 2)=true := by decide +kernel
theorem rn94_ok : rcheck rn94=true := by
  apply rcheck_blocks rn94 prefix65
  · exact prefix65_ok
  · simp only [prefix65,List.all_cons,List.all_nil,rn94_b0,rn94_b1,rn94_b2,rn94_b3,rn94_b4,rn94_b5,rn94_b6,rn94_b7,rn94_b8,Bool.and_self]
#print axioms rn94_ok
end Erdos539Twelve
