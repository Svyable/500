/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn78_b0 : checkBlockP rn78.node block0=true := by decide +kernel
theorem rn78_b1 : checkBlockP rn78.node block1=true := by decide +kernel
theorem rn78_b2 : checkBlockP rn78.node block2=true := by decide +kernel
theorem rn78_b3 : checkBlockP rn78.node block3=true := by decide +kernel
theorem rn78_b4 : checkBlockP rn78.node block4=true := by decide +kernel
theorem rn78_b5 : checkBlockP rn78.node block5=true := by decide +kernel
theorem rn78_b6 : checkBlockP rn78.node block6=true := by decide +kernel
theorem rn78_b7 : checkBlockP rn78.node block7=true := by decide +kernel
theorem rn78_b8 : checkBlockP rn78.node block8=true := by decide +kernel
theorem rn78_b9 : checkBlockP rn78.node block9=true := by decide +kernel
theorem rn78_b10 : checkBlockP rn78.node block10=true := by decide +kernel
theorem rn78_b11 : checkBlockP rn78.node block11=true := by decide +kernel
theorem rn78_b12 : checkBlockP rn78.node block12=true := by decide +kernel
theorem rn78_b13 : checkBlockP rn78.node block13=true := by decide +kernel
theorem rn78_b14 : checkBlockP rn78.node block14=true := by decide +kernel
theorem rn78_b15 : checkBlockP rn78.node block15=true := by decide +kernel
theorem rn78_b16 : checkBlockP rn78.node (block16.take 1)=true := by decide +kernel
theorem rn78_ok : rcheck rn78=true := by
  apply rcheck_blocks rn78 prefix128
  · exact prefix128_ok
  · simp only [prefix128,List.all_cons,List.all_nil,rn78_b0,rn78_b1,rn78_b2,rn78_b3,rn78_b4,rn78_b5,rn78_b6,rn78_b7,rn78_b8,rn78_b9,rn78_b10,rn78_b11,rn78_b12,rn78_b13,rn78_b14,rn78_b15,rn78_b16,Bool.and_self]
#print axioms rn78_ok
end Erdos539Twelve
