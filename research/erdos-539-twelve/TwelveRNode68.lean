/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn68_b0 : checkBlockP rn68.node block0=true := by decide +kernel
theorem rn68_b1 : checkBlockP rn68.node block1=true := by decide +kernel
theorem rn68_b2 : checkBlockP rn68.node block2=true := by decide +kernel
theorem rn68_b3 : checkBlockP rn68.node block3=true := by decide +kernel
theorem rn68_b4 : checkBlockP rn68.node block4=true := by decide +kernel
theorem rn68_b5 : checkBlockP rn68.node block5=true := by decide +kernel
theorem rn68_b6 : checkBlockP rn68.node block6=true := by decide +kernel
theorem rn68_b7 : checkBlockP rn68.node block7=true := by decide +kernel
theorem rn68_b8 : checkBlockP rn68.node block8=true := by decide +kernel
theorem rn68_b9 : checkBlockP rn68.node block9=true := by decide +kernel
theorem rn68_b10 : checkBlockP rn68.node block10=true := by decide +kernel
theorem rn68_b11 : checkBlockP rn68.node (block11.take 1)=true := by decide +kernel
theorem rn68_ok : rcheck rn68=true := by
  apply rcheck_blocks rn68 prefix88
  · exact prefix88_ok
  · simp only [prefix88,List.all_cons,List.all_nil,rn68_b0,rn68_b1,rn68_b2,rn68_b3,rn68_b4,rn68_b5,rn68_b6,rn68_b7,rn68_b8,rn68_b9,rn68_b10,rn68_b11,Bool.and_self]
#print axioms rn68_ok
end Erdos539Twelve
