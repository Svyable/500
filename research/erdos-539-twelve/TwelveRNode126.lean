/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn126_b0 : checkBlockP rn126.node block0=true := by decide +kernel
theorem rn126_b1 : checkBlockP rn126.node block1=true := by decide +kernel
theorem rn126_b2 : checkBlockP rn126.node block2=true := by decide +kernel
theorem rn126_b3 : checkBlockP rn126.node block3=true := by decide +kernel
theorem rn126_b4 : checkBlockP rn126.node block4=true := by decide +kernel
theorem rn126_b5 : checkBlockP rn126.node block5=true := by decide +kernel
theorem rn126_b6 : checkBlockP rn126.node block6=true := by decide +kernel
theorem rn126_b7 : checkBlockP rn126.node block7=true := by decide +kernel
theorem rn126_b8 : checkBlockP rn126.node block8=true := by decide +kernel
theorem rn126_b9 : checkBlockP rn126.node block9=true := by decide +kernel
theorem rn126_b10 : checkBlockP rn126.node block10=true := by decide +kernel
theorem rn126_b11 : checkBlockP rn126.node block11=true := by decide +kernel
theorem rn126_b12 : checkBlockP rn126.node block12=true := by decide +kernel
theorem rn126_b13 : checkBlockP rn126.node block13=true := by decide +kernel
theorem rn126_b14 : checkBlockP rn126.node block14=true := by decide +kernel
theorem rn126_b15 : checkBlockP rn126.node block15=true := by decide +kernel
theorem rn126_b16 : checkBlockP rn126.node block16=true := by decide +kernel
theorem rn126_b17 : checkBlockP rn126.node (block17.take 4)=true := by decide +kernel
theorem rn126_ok : rcheck rn126=true := by
  apply rcheck_blocks rn126 prefix139
  · exact prefix139_ok
  · simp only [prefix139,List.all_cons,List.all_nil,rn126_b0,rn126_b1,rn126_b2,rn126_b3,rn126_b4,rn126_b5,rn126_b6,rn126_b7,rn126_b8,rn126_b9,rn126_b10,rn126_b11,rn126_b12,rn126_b13,rn126_b14,rn126_b15,rn126_b16,rn126_b17,Bool.and_self]
#print axioms rn126_ok
end Erdos539Twelve
