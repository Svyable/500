/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn127_b0 : checkBlockP rn127.node block0=true := by decide +kernel
theorem rn127_b1 : checkBlockP rn127.node block1=true := by decide +kernel
theorem rn127_b2 : checkBlockP rn127.node block2=true := by decide +kernel
theorem rn127_b3 : checkBlockP rn127.node block3=true := by decide +kernel
theorem rn127_b4 : checkBlockP rn127.node block4=true := by decide +kernel
theorem rn127_b5 : checkBlockP rn127.node block5=true := by decide +kernel
theorem rn127_b6 : checkBlockP rn127.node block6=true := by decide +kernel
theorem rn127_b7 : checkBlockP rn127.node block7=true := by decide +kernel
theorem rn127_b8 : checkBlockP rn127.node block8=true := by decide +kernel
theorem rn127_b9 : checkBlockP rn127.node block9=true := by decide +kernel
theorem rn127_b10 : checkBlockP rn127.node block10=true := by decide +kernel
theorem rn127_b11 : checkBlockP rn127.node block11=true := by decide +kernel
theorem rn127_b12 : checkBlockP rn127.node block12=true := by decide +kernel
theorem rn127_b13 : checkBlockP rn127.node block13=true := by decide +kernel
theorem rn127_b14 : checkBlockP rn127.node (block14.take 7)=true := by decide +kernel
theorem rn127_ok : rcheck rn127=true := by
  apply rcheck_blocks rn127 prefix118
  · exact prefix118_ok
  · simp only [prefix118,List.all_cons,List.all_nil,rn127_b0,rn127_b1,rn127_b2,rn127_b3,rn127_b4,rn127_b5,rn127_b6,rn127_b7,rn127_b8,rn127_b9,rn127_b10,rn127_b11,rn127_b12,rn127_b13,rn127_b14,Bool.and_self]
#print axioms rn127_ok
end Erdos539Twelve
