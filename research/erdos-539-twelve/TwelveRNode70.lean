/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn70_b0 : checkBlockP rn70.node block0=true := by decide +kernel
theorem rn70_b1 : checkBlockP rn70.node block1=true := by decide +kernel
theorem rn70_b2 : checkBlockP rn70.node block2=true := by decide +kernel
theorem rn70_b3 : checkBlockP rn70.node block3=true := by decide +kernel
theorem rn70_b4 : checkBlockP rn70.node block4=true := by decide +kernel
theorem rn70_b5 : checkBlockP rn70.node block5=true := by decide +kernel
theorem rn70_b6 : checkBlockP rn70.node block6=true := by decide +kernel
theorem rn70_b7 : checkBlockP rn70.node block7=true := by decide +kernel
theorem rn70_b8 : checkBlockP rn70.node block8=true := by decide +kernel
theorem rn70_b9 : checkBlockP rn70.node block9=true := by decide +kernel
theorem rn70_b10 : checkBlockP rn70.node (block10.take 7)=true := by decide +kernel
theorem rn70_ok : rcheck rn70=true := by
  apply rcheck_blocks rn70 prefix86
  · exact prefix86_ok
  · simp only [prefix86,List.all_cons,List.all_nil,rn70_b0,rn70_b1,rn70_b2,rn70_b3,rn70_b4,rn70_b5,rn70_b6,rn70_b7,rn70_b8,rn70_b9,rn70_b10,Bool.and_self]
#print axioms rn70_ok
end Erdos539Twelve
