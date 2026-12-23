/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn128_b0 : checkBlockP rn128.node block0=true := by decide +kernel
theorem rn128_b1 : checkBlockP rn128.node block1=true := by decide +kernel
theorem rn128_b2 : checkBlockP rn128.node block2=true := by decide +kernel
theorem rn128_b3 : checkBlockP rn128.node block3=true := by decide +kernel
theorem rn128_b4 : checkBlockP rn128.node block4=true := by decide +kernel
theorem rn128_b5 : checkBlockP rn128.node block5=true := by decide +kernel
theorem rn128_b6 : checkBlockP rn128.node block6=true := by decide +kernel
theorem rn128_b7 : checkBlockP rn128.node block7=true := by decide +kernel
theorem rn128_b8 : checkBlockP rn128.node block8=true := by decide +kernel
theorem rn128_b9 : checkBlockP rn128.node block9=true := by decide +kernel
theorem rn128_b10 : checkBlockP rn128.node block10=true := by decide +kernel
theorem rn128_b11 : checkBlockP rn128.node block11=true := by decide +kernel
theorem rn128_b12 : checkBlockP rn128.node block12=true := by decide +kernel
theorem rn128_b13 : checkBlockP rn128.node block13=true := by decide +kernel
theorem rn128_b14 : checkBlockP rn128.node (block14.take 6)=true := by decide +kernel
theorem rn128_ok : rcheck rn128=true := by
  apply rcheck_blocks rn128 prefix117
  · exact prefix117_ok
  · simp only [prefix117,List.all_cons,List.all_nil,rn128_b0,rn128_b1,rn128_b2,rn128_b3,rn128_b4,rn128_b5,rn128_b6,rn128_b7,rn128_b8,rn128_b9,rn128_b10,rn128_b11,rn128_b12,rn128_b13,rn128_b14,Bool.and_self]
#print axioms rn128_ok
end Erdos539Twelve
