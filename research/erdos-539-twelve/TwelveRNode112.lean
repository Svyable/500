/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn112_b0 : checkBlockP rn112.node block0=true := by decide +kernel
theorem rn112_b1 : checkBlockP rn112.node block1=true := by decide +kernel
theorem rn112_b2 : checkBlockP rn112.node block2=true := by decide +kernel
theorem rn112_b3 : checkBlockP rn112.node block3=true := by decide +kernel
theorem rn112_b4 : checkBlockP rn112.node block4=true := by decide +kernel
theorem rn112_b5 : checkBlockP rn112.node block5=true := by decide +kernel
theorem rn112_b6 : checkBlockP rn112.node block6=true := by decide +kernel
theorem rn112_b7 : checkBlockP rn112.node block7=true := by decide +kernel
theorem rn112_b8 : checkBlockP rn112.node block8=true := by decide +kernel
theorem rn112_b9 : checkBlockP rn112.node block9=true := by decide +kernel
theorem rn112_b10 : checkBlockP rn112.node block10=true := by decide +kernel
theorem rn112_b11 : checkBlockP rn112.node block11=true := by decide +kernel
theorem rn112_b12 : checkBlockP rn112.node block12=true := by decide +kernel
theorem rn112_b13 : checkBlockP rn112.node block13=true := by decide +kernel
theorem rn112_b14 : checkBlockP rn112.node block14=true := by decide +kernel
theorem rn112_b15 : checkBlockP rn112.node (block15.take 5)=true := by decide +kernel
theorem rn112_ok : rcheck rn112=true := by
  apply rcheck_blocks rn112 prefix124
  · exact prefix124_ok
  · simp only [prefix124,List.all_cons,List.all_nil,rn112_b0,rn112_b1,rn112_b2,rn112_b3,rn112_b4,rn112_b5,rn112_b6,rn112_b7,rn112_b8,rn112_b9,rn112_b10,rn112_b11,rn112_b12,rn112_b13,rn112_b14,rn112_b15,Bool.and_self]
#print axioms rn112_ok
end Erdos539Twelve
