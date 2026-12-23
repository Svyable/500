/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn59_b0 : checkBlockP rn59.node block0=true := by decide +kernel
theorem rn59_b1 : checkBlockP rn59.node block1=true := by decide +kernel
theorem rn59_b2 : checkBlockP rn59.node block2=true := by decide +kernel
theorem rn59_b3 : checkBlockP rn59.node block3=true := by decide +kernel
theorem rn59_b4 : checkBlockP rn59.node block4=true := by decide +kernel
theorem rn59_b5 : checkBlockP rn59.node block5=true := by decide +kernel
theorem rn59_b6 : checkBlockP rn59.node block6=true := by decide +kernel
theorem rn59_b7 : checkBlockP rn59.node block7=true := by decide +kernel
theorem rn59_b8 : checkBlockP rn59.node block8=true := by decide +kernel
theorem rn59_b9 : checkBlockP rn59.node block9=true := by decide +kernel
theorem rn59_b10 : checkBlockP rn59.node block10=true := by decide +kernel
theorem rn59_b11 : checkBlockP rn59.node block11=true := by decide +kernel
theorem rn59_b12 : checkBlockP rn59.node block12=true := by decide +kernel
theorem rn59_b13 : checkBlockP rn59.node (block13.take 4)=true := by decide +kernel
theorem rn59_ok : rcheck rn59=true := by
  apply rcheck_blocks rn59 prefix107
  · exact prefix107_ok
  · simp only [prefix107,List.all_cons,List.all_nil,rn59_b0,rn59_b1,rn59_b2,rn59_b3,rn59_b4,rn59_b5,rn59_b6,rn59_b7,rn59_b8,rn59_b9,rn59_b10,rn59_b11,rn59_b12,rn59_b13,Bool.and_self]
#print axioms rn59_ok
end Erdos539Twelve
