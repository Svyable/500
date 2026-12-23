/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn58_b0 : checkBlockP rn58.node block0=true := by decide +kernel
theorem rn58_b1 : checkBlockP rn58.node block1=true := by decide +kernel
theorem rn58_b2 : checkBlockP rn58.node block2=true := by decide +kernel
theorem rn58_b3 : checkBlockP rn58.node block3=true := by decide +kernel
theorem rn58_b4 : checkBlockP rn58.node block4=true := by decide +kernel
theorem rn58_b5 : checkBlockP rn58.node block5=true := by decide +kernel
theorem rn58_b6 : checkBlockP rn58.node block6=true := by decide +kernel
theorem rn58_b7 : checkBlockP rn58.node block7=true := by decide +kernel
theorem rn58_b8 : checkBlockP rn58.node block8=true := by decide +kernel
theorem rn58_b9 : checkBlockP rn58.node block9=true := by decide +kernel
theorem rn58_b10 : checkBlockP rn58.node block10=true := by decide +kernel
theorem rn58_b11 : checkBlockP rn58.node (block11.take 5)=true := by decide +kernel
theorem rn58_ok : rcheck rn58=true := by
  apply rcheck_blocks rn58 prefix92
  · exact prefix92_ok
  · simp only [prefix92,List.all_cons,List.all_nil,rn58_b0,rn58_b1,rn58_b2,rn58_b3,rn58_b4,rn58_b5,rn58_b6,rn58_b7,rn58_b8,rn58_b9,rn58_b10,rn58_b11,Bool.and_self]
#print axioms rn58_ok
end Erdos539Twelve
