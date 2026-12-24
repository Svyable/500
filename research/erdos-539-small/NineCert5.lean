/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import NineCertBase
namespace Erdos539Nine
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def node5 : Node := ⟨1,([0,0,0,0,1,2,2,2,2],[4]),[([0,1,1,1,6,12,12,12,12],[5,4]),([1,1,2,2,6,12,12,13,13],[4,4]),([1,1,2,2,7,12,12,12,13],[4,4]),([1,1,2,2,8,12,12,13,13],[4,4]),([1,2,2,2,7,12,12,12,13],[3,4]),([1,2,2,2,7,12,12,12,13],[5,4]),([1,2,2,2,7,12,12,13,13],[4,4]),([2,2,3,3,7,12,12,13,13],[4,4]),([2,2,3,3,8,12,12,13,13],[4,4])]⟩
theorem node5_ok : checkNode node5=true := by decide +kernel
def node29 : Node := ⟨2,([0,0,0,1,1,1,6,6,7],[5,5]),[]⟩
theorem node29_ok : checkNode node29=true := by decide +kernel
def node53 : Node := ⟨2,([0,0,1,1,1,6,6,7,7],[5,5]),[]⟩
theorem node53_ok : checkNode node53=true := by decide +kernel
def node77 : Node := ⟨2,([0,1,1,1,1,2,6,6,6],[4,5]),[]⟩
theorem node77_ok : checkNode node77=true := by decide +kernel
def node101 : Node := ⟨2,([0,1,1,6,6,7,7,7,7],[5,5]),[]⟩
theorem node101_ok : checkNode node101=true := by decide +kernel
def node125 : Node := ⟨2,([1,1,1,2,6,6,6,6,7],[4,5]),[]⟩
theorem node125_ok : checkNode node125=true := by decide +kernel
def node149 : Node := ⟨2,([1,1,2,2,7,12,12,12,13],[4,4]),[]⟩
theorem node149_ok : checkNode node149=true := by decide +kernel
def node173 : Node := ⟨2,([1,2,2,2,2,6,6,6,6],[4,5]),[]⟩
theorem node173_ok : checkNode node173=true := by decide +kernel
def node197 : Node := ⟨2,([1,2,2,6,6,7,12,13,13],[4,3]),[]⟩
theorem node197_ok : checkNode node197=true := by decide +kernel
def node221 : Node := ⟨2,([1,2,6,7,8,8,12,13,13],[4,4]),[]⟩
theorem node221_ok : checkNode node221=true := by decide +kernel
def node245 : Node := ⟨2,([2,2,3,3,6,7,7,8,12],[4,4]),[]⟩
theorem node245_ok : checkNode node245=true := by decide +kernel
def node269 : Node := ⟨2,([2,7,7,8,8,12,13,13,14],[4,4]),[]⟩
theorem node269_ok : checkNode node269=true := by decide +kernel
def node293 : Node := ⟨3,([0,1,1,6,6,7,36,36,36],[5,5,5]),[]⟩
theorem node293_ok : checkNode node293=true := by decide +kernel
def shard5 : List Node := [node5,node29,node53,node77,node101,node125,node149,node173,node197,node221,node245,node269,node293]
theorem shard5_ok : shard5.all checkNode=true := by
  simp only [shard5,List.all_cons,List.all_nil,node5_ok,node29_ok,node53_ok,node77_ok,node101_ok,node125_ok,node149_ok,node173_ok,node197_ok,node221_ok,node245_ok,node269_ok,node293_ok,Bool.and_self]
#print axioms shard5_ok
end Erdos539Nine
