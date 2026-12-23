/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn71_b0 : checkBlockP rn71.node block0=true := by decide +kernel
theorem rn71_b1 : checkBlockP rn71.node block1=true := by decide +kernel
theorem rn71_b2 : checkBlockP rn71.node block2=true := by decide +kernel
theorem rn71_b3 : checkBlockP rn71.node block3=true := by decide +kernel
theorem rn71_b4 : checkBlockP rn71.node block4=true := by decide +kernel
theorem rn71_b5 : checkBlockP rn71.node block5=true := by decide +kernel
theorem rn71_b6 : checkBlockP rn71.node block6=true := by decide +kernel
theorem rn71_b7 : checkBlockP rn71.node block7=true := by decide +kernel
theorem rn71_b8 : checkBlockP rn71.node block8=true := by decide +kernel
theorem rn71_b9 : checkBlockP rn71.node block9=true := by decide +kernel
theorem rn71_b10 : checkBlockP rn71.node block10=true := by decide +kernel
theorem rn71_b11 : checkBlockP rn71.node block11=true := by decide +kernel
theorem rn71_b12 : checkBlockP rn71.node block12=true := by decide +kernel
theorem rn71_b13 : checkBlockP rn71.node block13=true := by decide +kernel
theorem rn71_b14 : checkBlockP rn71.node block14=true := by decide +kernel
theorem rn71_b15 : checkBlockP rn71.node block15=true := by decide +kernel
theorem rn71_b16 : checkBlockP rn71.node (block16.take 4)=true := by decide +kernel
theorem rn71_ok : rcheck rn71=true := by
  apply rcheck_blocks rn71 prefix131
  · exact prefix131_ok
  · simp only [prefix131,List.all_cons,List.all_nil,rn71_b0,rn71_b1,rn71_b2,rn71_b3,rn71_b4,rn71_b5,rn71_b6,rn71_b7,rn71_b8,rn71_b9,rn71_b10,rn71_b11,rn71_b12,rn71_b13,rn71_b14,rn71_b15,rn71_b16,Bool.and_self]
#print axioms rn71_ok
end Erdos539Twelve
