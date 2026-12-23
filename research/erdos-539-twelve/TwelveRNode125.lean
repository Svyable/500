/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn125_b0 : checkBlockP rn125.node block0=true := by decide +kernel
theorem rn125_b1 : checkBlockP rn125.node block1=true := by decide +kernel
theorem rn125_b2 : checkBlockP rn125.node block2=true := by decide +kernel
theorem rn125_b3 : checkBlockP rn125.node block3=true := by decide +kernel
theorem rn125_b4 : checkBlockP rn125.node block4=true := by decide +kernel
theorem rn125_b5 : checkBlockP rn125.node block5=true := by decide +kernel
theorem rn125_b6 : checkBlockP rn125.node block6=true := by decide +kernel
theorem rn125_b7 : checkBlockP rn125.node block7=true := by decide +kernel
theorem rn125_b8 : checkBlockP rn125.node block8=true := by decide +kernel
theorem rn125_b9 : checkBlockP rn125.node block9=true := by decide +kernel
theorem rn125_b10 : checkBlockP rn125.node block10=true := by decide +kernel
theorem rn125_b11 : checkBlockP rn125.node block11=true := by decide +kernel
theorem rn125_b12 : checkBlockP rn125.node block12=true := by decide +kernel
theorem rn125_b13 : checkBlockP rn125.node block13=true := by decide +kernel
theorem rn125_b14 : checkBlockP rn125.node block14=true := by decide +kernel
theorem rn125_b15 : checkBlockP rn125.node block15=true := by decide +kernel
theorem rn125_b16 : checkBlockP rn125.node block16=true := by decide +kernel
theorem rn125_b17 : checkBlockP rn125.node (block17.take 5)=true := by decide +kernel
theorem rn125_ok : rcheck rn125=true := by
  apply rcheck_blocks rn125 prefix140
  · exact prefix140_ok
  · simp only [prefix140,List.all_cons,List.all_nil,rn125_b0,rn125_b1,rn125_b2,rn125_b3,rn125_b4,rn125_b5,rn125_b6,rn125_b7,rn125_b8,rn125_b9,rn125_b10,rn125_b11,rn125_b12,rn125_b13,rn125_b14,rn125_b15,rn125_b16,rn125_b17,Bool.and_self]
#print axioms rn125_ok
end Erdos539Twelve
