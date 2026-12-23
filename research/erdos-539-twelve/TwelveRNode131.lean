/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn131_b0 : checkBlockP rn131.node block0=true := by decide +kernel
theorem rn131_b1 : checkBlockP rn131.node block1=true := by decide +kernel
theorem rn131_b2 : checkBlockP rn131.node block2=true := by decide +kernel
theorem rn131_b3 : checkBlockP rn131.node block3=true := by decide +kernel
theorem rn131_b4 : checkBlockP rn131.node block4=true := by decide +kernel
theorem rn131_b5 : checkBlockP rn131.node block5=true := by decide +kernel
theorem rn131_b6 : checkBlockP rn131.node block6=true := by decide +kernel
theorem rn131_b7 : checkBlockP rn131.node block7=true := by decide +kernel
theorem rn131_b8 : checkBlockP rn131.node block8=true := by decide +kernel
theorem rn131_b9 : checkBlockP rn131.node block9=true := by decide +kernel
theorem rn131_b10 : checkBlockP rn131.node block10=true := by decide +kernel
theorem rn131_b11 : checkBlockP rn131.node block11=true := by decide +kernel
theorem rn131_b12 : checkBlockP rn131.node block12=true := by decide +kernel
theorem rn131_b13 : checkBlockP rn131.node block13=true := by decide +kernel
theorem rn131_b14 : checkBlockP rn131.node block14=true := by decide +kernel
theorem rn131_b15 : checkBlockP rn131.node block15=true := by decide +kernel
theorem rn131_b16 : checkBlockP rn131.node block16=true := by decide +kernel
theorem rn131_b17 : checkBlockP rn131.node (block17.take 2)=true := by decide +kernel
theorem rn131_ok : rcheck rn131=true := by
  apply rcheck_blocks rn131 prefix137
  · exact prefix137_ok
  · simp only [prefix137,List.all_cons,List.all_nil,rn131_b0,rn131_b1,rn131_b2,rn131_b3,rn131_b4,rn131_b5,rn131_b6,rn131_b7,rn131_b8,rn131_b9,rn131_b10,rn131_b11,rn131_b12,rn131_b13,rn131_b14,rn131_b15,rn131_b16,rn131_b17,Bool.and_self]
#print axioms rn131_ok
end Erdos539Twelve
