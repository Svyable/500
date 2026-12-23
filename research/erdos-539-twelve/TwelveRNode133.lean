/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn133_b0 : checkBlockP rn133.node block0=true := by decide +kernel
theorem rn133_b1 : checkBlockP rn133.node block1=true := by decide +kernel
theorem rn133_b2 : checkBlockP rn133.node block2=true := by decide +kernel
theorem rn133_b3 : checkBlockP rn133.node block3=true := by decide +kernel
theorem rn133_b4 : checkBlockP rn133.node block4=true := by decide +kernel
theorem rn133_b5 : checkBlockP rn133.node block5=true := by decide +kernel
theorem rn133_b6 : checkBlockP rn133.node block6=true := by decide +kernel
theorem rn133_b7 : checkBlockP rn133.node block7=true := by decide +kernel
theorem rn133_b8 : checkBlockP rn133.node block8=true := by decide +kernel
theorem rn133_b9 : checkBlockP rn133.node block9=true := by decide +kernel
theorem rn133_b10 : checkBlockP rn133.node block10=true := by decide +kernel
theorem rn133_b11 : checkBlockP rn133.node (block11.take 6)=true := by decide +kernel
theorem rn133_ok : rcheck rn133=true := by
  apply rcheck_blocks rn133 prefix93
  · exact prefix93_ok
  · simp only [prefix93,List.all_cons,List.all_nil,rn133_b0,rn133_b1,rn133_b2,rn133_b3,rn133_b4,rn133_b5,rn133_b6,rn133_b7,rn133_b8,rn133_b9,rn133_b10,rn133_b11,Bool.and_self]
#print axioms rn133_ok
end Erdos539Twelve
