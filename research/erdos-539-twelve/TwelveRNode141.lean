/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn141_b0 : checkBlockP rn141.node block0=true := by decide +kernel
theorem rn141_b1 : checkBlockP rn141.node block1=true := by decide +kernel
theorem rn141_b2 : checkBlockP rn141.node block2=true := by decide +kernel
theorem rn141_b3 : checkBlockP rn141.node block3=true := by decide +kernel
theorem rn141_b4 : checkBlockP rn141.node block4=true := by decide +kernel
theorem rn141_b5 : checkBlockP rn141.node block5=true := by decide +kernel
theorem rn141_b6 : checkBlockP rn141.node block6=true := by decide +kernel
theorem rn141_b7 : checkBlockP rn141.node block7=true := by decide +kernel
theorem rn141_b8 : checkBlockP rn141.node block8=true := by decide +kernel
theorem rn141_b9 : checkBlockP rn141.node block9=true := by decide +kernel
theorem rn141_b10 : checkBlockP rn141.node block10=true := by decide +kernel
theorem rn141_b11 : checkBlockP rn141.node block11=true := by decide +kernel
theorem rn141_b12 : checkBlockP rn141.node block12=true := by decide +kernel
theorem rn141_b13 : checkBlockP rn141.node block13=true := by decide +kernel
theorem rn141_b14 : checkBlockP rn141.node block14=true := by decide +kernel
theorem rn141_b15 : checkBlockP rn141.node block15=true := by decide +kernel
theorem rn141_b16 : checkBlockP rn141.node (block16.take 5)=true := by decide +kernel
theorem rn141_ok : rcheck rn141=true := by
  apply rcheck_blocks rn141 prefix132
  · exact prefix132_ok
  · simp only [prefix132,List.all_cons,List.all_nil,rn141_b0,rn141_b1,rn141_b2,rn141_b3,rn141_b4,rn141_b5,rn141_b6,rn141_b7,rn141_b8,rn141_b9,rn141_b10,rn141_b11,rn141_b12,rn141_b13,rn141_b14,rn141_b15,rn141_b16,Bool.and_self]
#print axioms rn141_ok
end Erdos539Twelve
