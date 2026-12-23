/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn137_b0 : checkBlockP rn137.node block0=true := by decide +kernel
theorem rn137_b1 : checkBlockP rn137.node block1=true := by decide +kernel
theorem rn137_b2 : checkBlockP rn137.node block2=true := by decide +kernel
theorem rn137_b3 : checkBlockP rn137.node block3=true := by decide +kernel
theorem rn137_b4 : checkBlockP rn137.node block4=true := by decide +kernel
theorem rn137_b5 : checkBlockP rn137.node block5=true := by decide +kernel
theorem rn137_b6 : checkBlockP rn137.node block6=true := by decide +kernel
theorem rn137_b7 : checkBlockP rn137.node block7=true := by decide +kernel
theorem rn137_b8 : checkBlockP rn137.node block8=true := by decide +kernel
theorem rn137_b9 : checkBlockP rn137.node block9=true := by decide +kernel
theorem rn137_b10 : checkBlockP rn137.node block10=true := by decide +kernel
theorem rn137_b11 : checkBlockP rn137.node block11=true := by decide +kernel
theorem rn137_b12 : checkBlockP rn137.node block12=true := by decide +kernel
theorem rn137_b13 : checkBlockP rn137.node block13=true := by decide +kernel
theorem rn137_b14 : checkBlockP rn137.node (block14.take 1)=true := by decide +kernel
theorem rn137_ok : rcheck rn137=true := by
  apply rcheck_blocks rn137 prefix112
  · exact prefix112_ok
  · simp only [prefix112,List.all_cons,List.all_nil,rn137_b0,rn137_b1,rn137_b2,rn137_b3,rn137_b4,rn137_b5,rn137_b6,rn137_b7,rn137_b8,rn137_b9,rn137_b10,rn137_b11,rn137_b12,rn137_b13,rn137_b14,Bool.and_self]
#print axioms rn137_ok
end Erdos539Twelve
