/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn46_b0 : checkBlockP rn46.node block0=true := by decide +kernel
theorem rn46_b1 : checkBlockP rn46.node block1=true := by decide +kernel
theorem rn46_b2 : checkBlockP rn46.node block2=true := by decide +kernel
theorem rn46_b3 : checkBlockP rn46.node block3=true := by decide +kernel
theorem rn46_b4 : checkBlockP rn46.node block4=true := by decide +kernel
theorem rn46_b5 : checkBlockP rn46.node block5=true := by decide +kernel
theorem rn46_b6 : checkBlockP rn46.node block6=true := by decide +kernel
theorem rn46_b7 : checkBlockP rn46.node (block7.take 3)=true := by decide +kernel
theorem rn46_ok : rcheck rn46=true := by
  apply rcheck_blocks rn46 prefix58
  · exact prefix58_ok
  · simp only [prefix58,List.all_cons,List.all_nil,rn46_b0,rn46_b1,rn46_b2,rn46_b3,rn46_b4,rn46_b5,rn46_b6,rn46_b7,Bool.and_self]
#print axioms rn46_ok
end Erdos539Twelve
