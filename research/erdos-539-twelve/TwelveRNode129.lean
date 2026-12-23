/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn129_b0 : checkBlockP rn129.node block0=true := by decide +kernel
theorem rn129_b1 : checkBlockP rn129.node block1=true := by decide +kernel
theorem rn129_b2 : checkBlockP rn129.node block2=true := by decide +kernel
theorem rn129_b3 : checkBlockP rn129.node block3=true := by decide +kernel
theorem rn129_b4 : checkBlockP rn129.node block4=true := by decide +kernel
theorem rn129_b5 : checkBlockP rn129.node block5=true := by decide +kernel
theorem rn129_b6 : checkBlockP rn129.node block6=true := by decide +kernel
theorem rn129_b7 : checkBlockP rn129.node block7=true := by decide +kernel
theorem rn129_b8 : checkBlockP rn129.node block8=true := by decide +kernel
theorem rn129_b9 : checkBlockP rn129.node block9=true := by decide +kernel
theorem rn129_b10 : checkBlockP rn129.node block10=true := by decide +kernel
theorem rn129_b11 : checkBlockP rn129.node block11=true := by decide +kernel
theorem rn129_b12 : checkBlockP rn129.node block12=true := by decide +kernel
theorem rn129_b13 : checkBlockP rn129.node block13=true := by decide +kernel
theorem rn129_b14 : checkBlockP rn129.node (block14.take 5)=true := by decide +kernel
theorem rn129_ok : rcheck rn129=true := by
  apply rcheck_blocks rn129 prefix116
  · exact prefix116_ok
  · simp only [prefix116,List.all_cons,List.all_nil,rn129_b0,rn129_b1,rn129_b2,rn129_b3,rn129_b4,rn129_b5,rn129_b6,rn129_b7,rn129_b8,rn129_b9,rn129_b10,rn129_b11,rn129_b12,rn129_b13,rn129_b14,Bool.and_self]
#print axioms rn129_ok
end Erdos539Twelve
