/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn64_b0 : checkBlockP rn64.node block0=true := by decide +kernel
theorem rn64_b1 : checkBlockP rn64.node block1=true := by decide +kernel
theorem rn64_b2 : checkBlockP rn64.node block2=true := by decide +kernel
theorem rn64_b3 : checkBlockP rn64.node block3=true := by decide +kernel
theorem rn64_b4 : checkBlockP rn64.node block4=true := by decide +kernel
theorem rn64_b5 : checkBlockP rn64.node block5=true := by decide +kernel
theorem rn64_b6 : checkBlockP rn64.node block6=true := by decide +kernel
theorem rn64_b7 : checkBlockP rn64.node block7=true := by decide +kernel
theorem rn64_b8 : checkBlockP rn64.node block8=true := by decide +kernel
theorem rn64_b9 : checkBlockP rn64.node block9=true := by decide +kernel
theorem rn64_b10 : checkBlockP rn64.node block10=true := by decide +kernel
theorem rn64_b11 : checkBlockP rn64.node (block11.take 2)=true := by decide +kernel
theorem rn64_ok : rcheck rn64=true := by
  apply rcheck_blocks rn64 prefix89
  · exact prefix89_ok
  · simp only [prefix89,List.all_cons,List.all_nil,rn64_b0,rn64_b1,rn64_b2,rn64_b3,rn64_b4,rn64_b5,rn64_b6,rn64_b7,rn64_b8,rn64_b9,rn64_b10,rn64_b11,Bool.and_self]
#print axioms rn64_ok
end Erdos539Twelve
