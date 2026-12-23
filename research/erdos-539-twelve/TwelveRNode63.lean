/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn63_b0 : checkBlockP rn63.node block0=true := by decide +kernel
theorem rn63_b1 : checkBlockP rn63.node block1=true := by decide +kernel
theorem rn63_b2 : checkBlockP rn63.node block2=true := by decide +kernel
theorem rn63_b3 : checkBlockP rn63.node block3=true := by decide +kernel
theorem rn63_b4 : checkBlockP rn63.node block4=true := by decide +kernel
theorem rn63_b5 : checkBlockP rn63.node block5=true := by decide +kernel
theorem rn63_b6 : checkBlockP rn63.node block6=true := by decide +kernel
theorem rn63_b7 : checkBlockP rn63.node block7=true := by decide +kernel
theorem rn63_b8 : checkBlockP rn63.node (block8.take 3)=true := by decide +kernel
theorem rn63_ok : rcheck rn63=true := by
  apply rcheck_blocks rn63 prefix66
  · exact prefix66_ok
  · simp only [prefix66,List.all_cons,List.all_nil,rn63_b0,rn63_b1,rn63_b2,rn63_b3,rn63_b4,rn63_b5,rn63_b6,rn63_b7,rn63_b8,Bool.and_self]
#print axioms rn63_ok
end Erdos539Twelve
