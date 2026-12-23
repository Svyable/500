/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn138_b0 : checkBlockP rn138.node block0=true := by decide +kernel
theorem rn138_b1 : checkBlockP rn138.node block1=true := by decide +kernel
theorem rn138_b2 : checkBlockP rn138.node block2=true := by decide +kernel
theorem rn138_b3 : checkBlockP rn138.node block3=true := by decide +kernel
theorem rn138_b4 : checkBlockP rn138.node block4=true := by decide +kernel
theorem rn138_b5 : checkBlockP rn138.node block5=true := by decide +kernel
theorem rn138_b6 : checkBlockP rn138.node block6=true := by decide +kernel
theorem rn138_b7 : checkBlockP rn138.node block7=true := by decide +kernel
theorem rn138_b8 : checkBlockP rn138.node block8=true := by decide +kernel
theorem rn138_b9 : checkBlockP rn138.node block9=true := by decide +kernel
theorem rn138_b10 : checkBlockP rn138.node block10=true := by decide +kernel
theorem rn138_b11 : checkBlockP rn138.node block11=true := by decide +kernel
theorem rn138_b12 : checkBlockP rn138.node block12=true := by decide +kernel
theorem rn138_b13 : checkBlockP rn138.node block13=true := by decide +kernel
theorem rn138_b14 : checkBlockP rn138.node block14=true := by decide +kernel
theorem rn138_b15 : checkBlockP rn138.node block15=true := by decide +kernel
theorem rn138_b16 : checkBlockP rn138.node block16=true := by decide +kernel
theorem rn138_ok : rcheck rn138=true := by
  apply rcheck_blocks rn138 prefix135
  · exact prefix135_ok
  · simp only [prefix135,List.all_cons,List.all_nil,rn138_b0,rn138_b1,rn138_b2,rn138_b3,rn138_b4,rn138_b5,rn138_b6,rn138_b7,rn138_b8,rn138_b9,rn138_b10,rn138_b11,rn138_b12,rn138_b13,rn138_b14,rn138_b15,rn138_b16,Bool.and_self]
#print axioms rn138_ok
end Erdos539Twelve
