/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import TwelveRData
namespace Erdos539Twelve
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem rn139_b0 : checkBlockP rn139.node block0=true := by decide +kernel
theorem rn139_b1 : checkBlockP rn139.node block1=true := by decide +kernel
theorem rn139_b2 : checkBlockP rn139.node block2=true := by decide +kernel
theorem rn139_b3 : checkBlockP rn139.node block3=true := by decide +kernel
theorem rn139_b4 : checkBlockP rn139.node block4=true := by decide +kernel
theorem rn139_b5 : checkBlockP rn139.node block5=true := by decide +kernel
theorem rn139_b6 : checkBlockP rn139.node block6=true := by decide +kernel
theorem rn139_b7 : checkBlockP rn139.node block7=true := by decide +kernel
theorem rn139_b8 : checkBlockP rn139.node block8=true := by decide +kernel
theorem rn139_b9 : checkBlockP rn139.node block9=true := by decide +kernel
theorem rn139_b10 : checkBlockP rn139.node block10=true := by decide +kernel
theorem rn139_b11 : checkBlockP rn139.node block11=true := by decide +kernel
theorem rn139_b12 : checkBlockP rn139.node block12=true := by decide +kernel
theorem rn139_b13 : checkBlockP rn139.node block13=true := by decide +kernel
theorem rn139_b14 : checkBlockP rn139.node block14=true := by decide +kernel
theorem rn139_b15 : checkBlockP rn139.node block15=true := by decide +kernel
theorem rn139_b16 : checkBlockP rn139.node (block16.take 7)=true := by decide +kernel
theorem rn139_ok : rcheck rn139=true := by
  apply rcheck_blocks rn139 prefix134
  · exact prefix134_ok
  · simp only [prefix134,List.all_cons,List.all_nil,rn139_b0,rn139_b1,rn139_b2,rn139_b3,rn139_b4,rn139_b5,rn139_b6,rn139_b7,rn139_b8,rn139_b9,rn139_b10,rn139_b11,rn139_b12,rn139_b13,rn139_b14,rn139_b15,rn139_b16,Bool.and_self]
#print axioms rn139_ok
end Erdos539Twelve
