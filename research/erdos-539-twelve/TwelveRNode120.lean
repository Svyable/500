/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn120_b0 : checkBlockP rn120.node block0=true := by decide +kernel
theorem rn120_b1 : checkBlockP rn120.node block1=true := by decide +kernel
theorem rn120_b2 : checkBlockP rn120.node block2=true := by decide +kernel
theorem rn120_b3 : checkBlockP rn120.node block3=true := by decide +kernel
theorem rn120_b4 : checkBlockP rn120.node block4=true := by decide +kernel
theorem rn120_b5 : checkBlockP rn120.node block5=true := by decide +kernel
theorem rn120_b6 : checkBlockP rn120.node block6=true := by decide +kernel
theorem rn120_b7 : checkBlockP rn120.node block7=true := by decide +kernel
theorem rn120_b8 : checkBlockP rn120.node block8=true := by decide +kernel
theorem rn120_b9 : checkBlockP rn120.node block9=true := by decide +kernel
theorem rn120_b10 : checkBlockP rn120.node block10=true := by decide +kernel
theorem rn120_b11 : checkBlockP rn120.node block11=true := by decide +kernel
theorem rn120_b12 : checkBlockP rn120.node block12=true := by decide +kernel
theorem rn120_b13 : checkBlockP rn120.node block13=true := by decide +kernel
theorem rn120_ok : rcheck rn120=true := by
  apply rcheck_blocks rn120 prefix111
  · exact prefix111_ok
  · simp only [prefix111,List.all_cons,List.all_nil,rn120_b0,rn120_b1,rn120_b2,rn120_b3,rn120_b4,rn120_b5,rn120_b6,rn120_b7,rn120_b8,rn120_b9,rn120_b10,rn120_b11,rn120_b12,rn120_b13,Bool.and_self]
#print axioms rn120_ok
end Erdos539Twelve
