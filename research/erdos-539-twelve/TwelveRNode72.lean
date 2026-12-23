/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn72_b0 : checkBlockP rn72.node block0=true := by decide +kernel
theorem rn72_b1 : checkBlockP rn72.node block1=true := by decide +kernel
theorem rn72_b2 : checkBlockP rn72.node block2=true := by decide +kernel
theorem rn72_b3 : checkBlockP rn72.node block3=true := by decide +kernel
theorem rn72_b4 : checkBlockP rn72.node block4=true := by decide +kernel
theorem rn72_b5 : checkBlockP rn72.node block5=true := by decide +kernel
theorem rn72_b6 : checkBlockP rn72.node block6=true := by decide +kernel
theorem rn72_b7 : checkBlockP rn72.node block7=true := by decide +kernel
theorem rn72_b8 : checkBlockP rn72.node block8=true := by decide +kernel
theorem rn72_b9 : checkBlockP rn72.node block9=true := by decide +kernel
theorem rn72_b10 : checkBlockP rn72.node block10=true := by decide +kernel
theorem rn72_b11 : checkBlockP rn72.node block11=true := by decide +kernel
theorem rn72_b12 : checkBlockP rn72.node block12=true := by decide +kernel
theorem rn72_b13 : checkBlockP rn72.node block13=true := by decide +kernel
theorem rn72_b14 : checkBlockP rn72.node block14=true := by decide +kernel
theorem rn72_b15 : checkBlockP rn72.node block15=true := by decide +kernel
theorem rn72_b16 : checkBlockP rn72.node (block16.take 3)=true := by decide +kernel
theorem rn72_ok : rcheck rn72=true := by
  apply rcheck_blocks rn72 prefix130
  · exact prefix130_ok
  · simp only [prefix130,List.all_cons,List.all_nil,rn72_b0,rn72_b1,rn72_b2,rn72_b3,rn72_b4,rn72_b5,rn72_b6,rn72_b7,rn72_b8,rn72_b9,rn72_b10,rn72_b11,rn72_b12,rn72_b13,rn72_b14,rn72_b15,rn72_b16,Bool.and_self]
#print axioms rn72_ok
end Erdos539Twelve
