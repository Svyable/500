/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn135_b0 : checkBlockP rn135.node block0=true := by decide +kernel
theorem rn135_b1 : checkBlockP rn135.node block1=true := by decide +kernel
theorem rn135_b2 : checkBlockP rn135.node block2=true := by decide +kernel
theorem rn135_b3 : checkBlockP rn135.node block3=true := by decide +kernel
theorem rn135_b4 : checkBlockP rn135.node block4=true := by decide +kernel
theorem rn135_b5 : checkBlockP rn135.node block5=true := by decide +kernel
theorem rn135_b6 : checkBlockP rn135.node block6=true := by decide +kernel
theorem rn135_b7 : checkBlockP rn135.node block7=true := by decide +kernel
theorem rn135_b8 : checkBlockP rn135.node block8=true := by decide +kernel
theorem rn135_b9 : checkBlockP rn135.node block9=true := by decide +kernel
theorem rn135_b10 : checkBlockP rn135.node block10=true := by decide +kernel
theorem rn135_b11 : checkBlockP rn135.node block11=true := by decide +kernel
theorem rn135_b12 : checkBlockP rn135.node block12=true := by decide +kernel
theorem rn135_b13 : checkBlockP rn135.node block13=true := by decide +kernel
theorem rn135_b14 : checkBlockP rn135.node (block14.take 3)=true := by decide +kernel
theorem rn135_ok : rcheck rn135=true := by
  apply rcheck_blocks rn135 prefix114
  · exact prefix114_ok
  · simp only [prefix114,List.all_cons,List.all_nil,rn135_b0,rn135_b1,rn135_b2,rn135_b3,rn135_b4,rn135_b5,rn135_b6,rn135_b7,rn135_b8,rn135_b9,rn135_b10,rn135_b11,rn135_b12,rn135_b13,rn135_b14,Bool.and_self]
#print axioms rn135_ok
end Erdos539Twelve
