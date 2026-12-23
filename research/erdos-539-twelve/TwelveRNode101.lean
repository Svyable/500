/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn101_b0 : checkBlockP rn101.node block0=true := by decide +kernel
theorem rn101_b1 : checkBlockP rn101.node block1=true := by decide +kernel
theorem rn101_b2 : checkBlockP rn101.node block2=true := by decide +kernel
theorem rn101_b3 : checkBlockP rn101.node block3=true := by decide +kernel
theorem rn101_b4 : checkBlockP rn101.node block4=true := by decide +kernel
theorem rn101_b5 : checkBlockP rn101.node block5=true := by decide +kernel
theorem rn101_b6 : checkBlockP rn101.node block6=true := by decide +kernel
theorem rn101_b7 : checkBlockP rn101.node block7=true := by decide +kernel
theorem rn101_b8 : checkBlockP rn101.node block8=true := by decide +kernel
theorem rn101_b9 : checkBlockP rn101.node block9=true := by decide +kernel
theorem rn101_b10 : checkBlockP rn101.node (block10.take 1)=true := by decide +kernel
theorem rn101_ok : rcheck rn101=true := by
  apply rcheck_blocks rn101 prefix80
  · exact prefix80_ok
  · simp only [prefix80,List.all_cons,List.all_nil,rn101_b0,rn101_b1,rn101_b2,rn101_b3,rn101_b4,rn101_b5,rn101_b6,rn101_b7,rn101_b8,rn101_b9,rn101_b10,Bool.and_self]
#print axioms rn101_ok
end Erdos539Twelve
