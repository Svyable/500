/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn38_b0 : checkBlockP rn38.node block0=true := by decide +kernel
theorem rn38_b1 : checkBlockP rn38.node block1=true := by decide +kernel
theorem rn38_b2 : checkBlockP rn38.node block2=true := by decide +kernel
theorem rn38_b3 : checkBlockP rn38.node block3=true := by decide +kernel
theorem rn38_b4 : checkBlockP rn38.node block4=true := by decide +kernel
theorem rn38_b5 : checkBlockP rn38.node block5=true := by decide +kernel
theorem rn38_b6 : checkBlockP rn38.node block6=true := by decide +kernel
theorem rn38_b7 : checkBlockP rn38.node block7=true := by decide +kernel
theorem rn38_b8 : checkBlockP rn38.node block8=true := by decide +kernel
theorem rn38_b9 : checkBlockP rn38.node block9=true := by decide +kernel
theorem rn38_b10 : checkBlockP rn38.node block10=true := by decide +kernel
theorem rn38_b11 : checkBlockP rn38.node block11=true := by decide +kernel
theorem rn38_b12 : checkBlockP rn38.node block12=true := by decide +kernel
theorem rn38_b13 : checkBlockP rn38.node (block13.take 6)=true := by decide +kernel
theorem rn38_ok : rcheck rn38=true := by
  apply rcheck_blocks rn38 prefix109
  · exact prefix109_ok
  · simp only [prefix109,List.all_cons,List.all_nil,rn38_b0,rn38_b1,rn38_b2,rn38_b3,rn38_b4,rn38_b5,rn38_b6,rn38_b7,rn38_b8,rn38_b9,rn38_b10,rn38_b11,rn38_b12,rn38_b13,Bool.and_self]
#print axioms rn38_ok
end Erdos539Twelve
