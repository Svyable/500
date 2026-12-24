/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import NineCertBase
namespace Erdos539Nine
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def node7 : Node := ⟨1,([0,0,0,1,1,1,1,2,2],[4]),[([0,0,1,6,6,7,7,12,12],[5,4]),([0,0,1,6,7,7,7,12,12],[5,4]),([0,1,1,6,6,6,7,12,12],[5,4]),([0,1,1,6,6,7,7,12,12],[5,4]),([0,1,1,6,7,7,7,12,12],[5,4]),([1,1,2,6,6,7,7,12,12],[4,4]),([1,1,2,6,6,7,8,12,13],[4,4]),([1,1,2,6,6,8,8,12,13],[3,4]),([1,1,2,6,6,8,8,13,13],[4,4]),([1,1,2,6,7,7,8,12,12],[4,4]),([1,1,2,6,7,8,8,12,12],[3,4]),([1,1,2,6,7,8,8,12,13],[4,4]),([1,1,2,7,7,8,8,12,12],[4,4]),([1,2,2,6,6,7,7,12,13],[4,4]),([1,2,2,6,6,7,8,12,13],[3,4]),([1,2,2,6,6,7,8,13,13],[4,4]),([1,2,2,6,6,8,8,12,12],[4,4]),([1,2,2,6,7,7,7,12,12],[4,4]),([1,2,2,6,7,7,8,12,12],[3,4]),([1,2,2,6,7,7,8,12,13],[4,4]),([1,2,2,6,7,8,8,13,13],[4,4]),([1,2,2,7,7,8,8,12,13],[4,4]),([2,3,3,6,7,7,8,12,12],[4,4]),([2,3,3,7,7,8,8,12,12],[4,4])]⟩
theorem node7_ok : checkNode node7=true := by decide +kernel
def node31 : Node := ⟨2,([0,0,0,1,1,1,7,7,7],[5,5]),[]⟩
theorem node31_ok : checkNode node31=true := by decide +kernel
def node55 : Node := ⟨2,([0,0,1,1,2,2,6,7,7],[4,5]),[]⟩
theorem node55_ok : checkNode node55=true := by decide +kernel
def node79 : Node := ⟨2,([0,1,1,1,1,6,6,6,7],[5,5]),[]⟩
theorem node79_ok : checkNode node79=true := by decide +kernel
def node103 : Node := ⟨2,([0,1,1,6,6,7,12,12,12],[5,3]),[]⟩
theorem node103_ok : checkNode node103=true := by decide +kernel
def node127 : Node := ⟨2,([1,1,1,2,6,6,6,7,12],[4,4]),[]⟩
theorem node127_ok : checkNode node127=true := by decide +kernel
def node151 : Node := ⟨2,([1,1,2,6,6,6,6,7,7],[4,5]),[]⟩
theorem node151_ok : checkNode node151=true := by decide +kernel
def node175 : Node := ⟨2,([1,2,2,2,3,3,6,6,7],[4,5]),[]⟩
theorem node175_ok : checkNode node175=true := by decide +kernel
def node199 : Node := ⟨2,([1,2,2,6,6,8,12,13,13],[3,3]),[]⟩
theorem node199_ok : checkNode node199=true := by decide +kernel
def node223 : Node := ⟨2,([1,2,7,7,12,12,13,18,18],[4,4]),[]⟩
theorem node223_ok : checkNode node223=true := by decide +kernel
def node247 : Node := ⟨2,([2,2,3,3,8,12,12,13,13],[4,4]),[]⟩
theorem node247_ok : checkNode node247=true := by decide +kernel
def node271 : Node := ⟨2,([3,3,4,4,6,6,7,7,8],[3,5]),[]⟩
theorem node271_ok : checkNode node271=true := by decide +kernel
def node295 : Node := ⟨3,([0,1,1,7,7,7,36,36,36],[5,5,5]),[]⟩
theorem node295_ok : checkNode node295=true := by decide +kernel
def shard7 : List Node := [node7,node31,node55,node79,node103,node127,node151,node175,node199,node223,node247,node271,node295]
theorem shard7_ok : shard7.all checkNode=true := by
  simp only [shard7,List.all_cons,List.all_nil,node7_ok,node31_ok,node55_ok,node79_ok,node103_ok,node127_ok,node151_ok,node175_ok,node199_ok,node223_ok,node247_ok,node271_ok,node295_ok,Bool.and_self]
#print axioms shard7_ok
end Erdos539Nine
