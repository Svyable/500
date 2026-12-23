/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn132_b0 : checkBlockP rn132.node block0=true := by decide +kernel
theorem rn132_b1 : checkBlockP rn132.node block1=true := by decide +kernel
theorem rn132_b2 : checkBlockP rn132.node block2=true := by decide +kernel
theorem rn132_b3 : checkBlockP rn132.node block3=true := by decide +kernel
theorem rn132_b4 : checkBlockP rn132.node block4=true := by decide +kernel
theorem rn132_b5 : checkBlockP rn132.node block5=true := by decide +kernel
theorem rn132_b6 : checkBlockP rn132.node block6=true := by decide +kernel
theorem rn132_b7 : checkBlockP rn132.node block7=true := by decide +kernel
theorem rn132_b8 : checkBlockP rn132.node block8=true := by decide +kernel
theorem rn132_b9 : checkBlockP rn132.node block9=true := by decide +kernel
theorem rn132_b10 : checkBlockP rn132.node block10=true := by decide +kernel
theorem rn132_b11 : checkBlockP rn132.node block11=true := by decide +kernel
theorem rn132_b12 : checkBlockP rn132.node block12=true := by decide +kernel
theorem rn132_b13 : checkBlockP rn132.node block13=true := by decide +kernel
theorem rn132_b14 : checkBlockP rn132.node block14=true := by decide +kernel
theorem rn132_b15 : checkBlockP rn132.node block15=true := by decide +kernel
theorem rn132_b16 : checkBlockP rn132.node block16=true := by decide +kernel
theorem rn132_b17 : checkBlockP rn132.node (block17.take 1)=true := by decide +kernel
theorem rn132_ok : rcheck rn132=true := by
  apply rcheck_blocks rn132 prefix136
  · exact prefix136_ok
  · simp only [prefix136,List.all_cons,List.all_nil,rn132_b0,rn132_b1,rn132_b2,rn132_b3,rn132_b4,rn132_b5,rn132_b6,rn132_b7,rn132_b8,rn132_b9,rn132_b10,rn132_b11,rn132_b12,rn132_b13,rn132_b14,rn132_b15,rn132_b16,rn132_b17,Bool.and_self]
#print axioms rn132_ok
end Erdos539Twelve
