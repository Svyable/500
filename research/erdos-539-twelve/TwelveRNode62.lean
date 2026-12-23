/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn62_b0 : checkBlockP rn62.node block0=true := by decide +kernel
theorem rn62_b1 : checkBlockP rn62.node block1=true := by decide +kernel
theorem rn62_b2 : checkBlockP rn62.node block2=true := by decide +kernel
theorem rn62_b3 : checkBlockP rn62.node block3=true := by decide +kernel
theorem rn62_b4 : checkBlockP rn62.node block4=true := by decide +kernel
theorem rn62_b5 : checkBlockP rn62.node block5=true := by decide +kernel
theorem rn62_b6 : checkBlockP rn62.node block6=true := by decide +kernel
theorem rn62_b7 : checkBlockP rn62.node block7=true := by decide +kernel
theorem rn62_b8 : checkBlockP rn62.node (block8.take 4)=true := by decide +kernel
theorem rn62_ok : rcheck rn62=true := by
  apply rcheck_blocks rn62 prefix67
  · exact prefix67_ok
  · simp only [prefix67,List.all_cons,List.all_nil,rn62_b0,rn62_b1,rn62_b2,rn62_b3,rn62_b4,rn62_b5,rn62_b6,rn62_b7,rn62_b8,Bool.and_self]
#print axioms rn62_ok
end Erdos539Twelve
