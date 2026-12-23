/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn111_b0 : checkBlockP rn111.node block0=true := by decide +kernel
theorem rn111_b1 : checkBlockP rn111.node block1=true := by decide +kernel
theorem rn111_b2 : checkBlockP rn111.node block2=true := by decide +kernel
theorem rn111_b3 : checkBlockP rn111.node block3=true := by decide +kernel
theorem rn111_b4 : checkBlockP rn111.node block4=true := by decide +kernel
theorem rn111_b5 : checkBlockP rn111.node block5=true := by decide +kernel
theorem rn111_b6 : checkBlockP rn111.node block6=true := by decide +kernel
theorem rn111_b7 : checkBlockP rn111.node block7=true := by decide +kernel
theorem rn111_b8 : checkBlockP rn111.node block8=true := by decide +kernel
theorem rn111_b9 : checkBlockP rn111.node (block9.take 5)=true := by decide +kernel
theorem rn111_ok : rcheck rn111=true := by
  apply rcheck_blocks rn111 prefix76
  · exact prefix76_ok
  · simp only [prefix76,List.all_cons,List.all_nil,rn111_b0,rn111_b1,rn111_b2,rn111_b3,rn111_b4,rn111_b5,rn111_b6,rn111_b7,rn111_b8,rn111_b9,Bool.and_self]
#print axioms rn111_ok
end Erdos539Twelve
