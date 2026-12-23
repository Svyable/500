/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import NineCertBase
namespace Erdos539Nine
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def node14 : Node := ⟨1,([0,0,1,1,2,2,3,3,3],[4]),[]⟩
theorem node14_ok : checkNode node14=true := by decide +kernel
def node38 : Node := ⟨2,([0,0,0,1,2,2,7,7,7],[4,5]),[]⟩
theorem node38_ok : checkNode node38=true := by decide +kernel
def node62 : Node := ⟨2,([0,0,1,1,6,7,7,7,7],[5,5]),[]⟩
theorem node62_ok : checkNode node62=true := by decide +kernel
def node86 : Node := ⟨2,([0,1,1,1,6,6,6,6,12],[5,4]),[]⟩
theorem node86_ok : checkNode node86=true := by decide +kernel
def node110 : Node := ⟨2,([0,1,2,2,6,6,7,7,7],[4,5]),[]⟩
theorem node110_ok : checkNode node110=true := by decide +kernel
def node134 : Node := ⟨2,([1,1,2,2,2,6,6,7,7],[4,5]),[]⟩
theorem node134_ok : checkNode node134=true := by decide +kernel
def node158 : Node := ⟨2,([1,1,2,6,6,8,8,12,13],[3,4]),[]⟩
theorem node158_ok : checkNode node158=true := by decide +kernel
def node182 : Node := ⟨2,([1,2,2,2,6,7,7,7,12],[4,4]),[]⟩
theorem node182_ok : checkNode node182=true := by decide +kernel
def node206 : Node := ⟨2,([1,2,2,6,7,8,12,12,13],[3,3]),[]⟩
theorem node206_ok : checkNode node206=true := by decide +kernel
def node230 : Node := ⟨2,([1,6,6,7,7,12,13,13,13],[5,4]),[]⟩
theorem node230_ok : checkNode node230=true := by decide +kernel
def node254 : Node := ⟨2,([2,3,3,6,6,6,7,7,8],[4,5]),[]⟩
theorem node254_ok : checkNode node254=true := by decide +kernel
def node278 : Node := ⟨2,([3,4,4,6,7,7,8,8,9],[3,5]),[]⟩
theorem node278_ok : checkNode node278=true := by decide +kernel
def node302 : Node := ⟨3,([1,6,6,6,7,7,37,37,37],[5,5,5]),[]⟩
theorem node302_ok : checkNode node302=true := by decide +kernel
def shard14 : List Node := [node14,node38,node62,node86,node110,node134,node158,node182,node206,node230,node254,node278,node302]
theorem shard14_ok : shard14.all checkNode=true := by
  simp only [shard14,List.all_cons,List.all_nil,node14_ok,node38_ok,node62_ok,node86_ok,node110_ok,node134_ok,node158_ok,node182_ok,node206_ok,node230_ok,node254_ok,node278_ok,node302_ok,Bool.and_self]
#print axioms shard14_ok
end Erdos539Nine
