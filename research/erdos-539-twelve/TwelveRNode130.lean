/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn130_b0 : checkBlockP rn130.node block0=true := by decide +kernel
theorem rn130_b1 : checkBlockP rn130.node block1=true := by decide +kernel
theorem rn130_b2 : checkBlockP rn130.node block2=true := by decide +kernel
theorem rn130_b3 : checkBlockP rn130.node block3=true := by decide +kernel
theorem rn130_b4 : checkBlockP rn130.node block4=true := by decide +kernel
theorem rn130_b5 : checkBlockP rn130.node block5=true := by decide +kernel
theorem rn130_b6 : checkBlockP rn130.node block6=true := by decide +kernel
theorem rn130_b7 : checkBlockP rn130.node block7=true := by decide +kernel
theorem rn130_b8 : checkBlockP rn130.node block8=true := by decide +kernel
theorem rn130_b9 : checkBlockP rn130.node block9=true := by decide +kernel
theorem rn130_b10 : checkBlockP rn130.node block10=true := by decide +kernel
theorem rn130_b11 : checkBlockP rn130.node block11=true := by decide +kernel
theorem rn130_b12 : checkBlockP rn130.node block12=true := by decide +kernel
theorem rn130_b13 : checkBlockP rn130.node block13=true := by decide +kernel
theorem rn130_b14 : checkBlockP rn130.node block14=true := by decide +kernel
theorem rn130_b15 : checkBlockP rn130.node block15=true := by decide +kernel
theorem rn130_b16 : checkBlockP rn130.node block16=true := by decide +kernel
theorem rn130_b17 : checkBlockP rn130.node (block17.take 3)=true := by decide +kernel
theorem rn130_ok : rcheck rn130=true := by
  apply rcheck_blocks rn130 prefix138
  · exact prefix138_ok
  · simp only [prefix138,List.all_cons,List.all_nil,rn130_b0,rn130_b1,rn130_b2,rn130_b3,rn130_b4,rn130_b5,rn130_b6,rn130_b7,rn130_b8,rn130_b9,rn130_b10,rn130_b11,rn130_b12,rn130_b13,rn130_b14,rn130_b15,rn130_b16,rn130_b17,Bool.and_self]
#print axioms rn130_ok
end Erdos539Twelve
