/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn33_b0 : checkBlockP rn33.node block0=true := by decide +kernel
theorem rn33_b1 : checkBlockP rn33.node block1=true := by decide +kernel
theorem rn33_b2 : checkBlockP rn33.node block2=true := by decide +kernel
theorem rn33_b3 : checkBlockP rn33.node block3=true := by decide +kernel
theorem rn33_b4 : checkBlockP rn33.node block4=true := by decide +kernel
theorem rn33_b5 : checkBlockP rn33.node block5=true := by decide +kernel
theorem rn33_b6 : checkBlockP rn33.node block6=true := by decide +kernel
theorem rn33_b7 : checkBlockP rn33.node block7=true := by decide +kernel
theorem rn33_b8 : checkBlockP rn33.node block8=true := by decide +kernel
theorem rn33_ok : rcheck rn33=true := by
  apply rcheck_blocks rn33 prefix71
  · exact prefix71_ok
  · simp only [prefix71,List.all_cons,List.all_nil,rn33_b0,rn33_b1,rn33_b2,rn33_b3,rn33_b4,rn33_b5,rn33_b6,rn33_b7,rn33_b8,Bool.and_self]
#print axioms rn33_ok
end Erdos539Twelve
