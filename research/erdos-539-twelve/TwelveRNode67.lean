/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn67_b0 : checkBlockP rn67.node block0=true := by decide +kernel
theorem rn67_b1 : checkBlockP rn67.node block1=true := by decide +kernel
theorem rn67_b2 : checkBlockP rn67.node block2=true := by decide +kernel
theorem rn67_b3 : checkBlockP rn67.node block3=true := by decide +kernel
theorem rn67_b4 : checkBlockP rn67.node block4=true := by decide +kernel
theorem rn67_b5 : checkBlockP rn67.node block5=true := by decide +kernel
theorem rn67_b6 : checkBlockP rn67.node block6=true := by decide +kernel
theorem rn67_b7 : checkBlockP rn67.node block7=true := by decide +kernel
theorem rn67_b8 : checkBlockP rn67.node block8=true := by decide +kernel
theorem rn67_b9 : checkBlockP rn67.node block9=true := by decide +kernel
theorem rn67_b10 : checkBlockP rn67.node block10=true := by decide +kernel
theorem rn67_ok : rcheck rn67=true := by
  apply rcheck_blocks rn67 prefix87
  · exact prefix87_ok
  · simp only [prefix87,List.all_cons,List.all_nil,rn67_b0,rn67_b1,rn67_b2,rn67_b3,rn67_b4,rn67_b5,rn67_b6,rn67_b7,rn67_b8,rn67_b9,rn67_b10,Bool.and_self]
#print axioms rn67_ok
end Erdos539Twelve
