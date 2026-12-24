/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ElevenCertBase
namespace Erdos539Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def node7 : Node := ⟨1,([0,0,0,0,1,1,1,1,1,1,1],[6]),[([0,0,0,1,7,7,7,7,8,8,8],[6,6]),([0,0,0,1,7,7,7,8,8,8,8],[5,6]),([0,0,0,1,7,7,7,8,8,8,8],[6,6]),([0,0,0,1,7,7,8,8,8,8,8],[5,6]),([0,0,0,1,7,7,8,8,8,8,8],[6,6]),([0,0,0,1,7,8,8,8,8,8,8],[6,6]),([1,1,1,2,7,7,7,7,9,9,9],[4,6]),([1,1,1,2,7,7,7,8,9,9,9],[4,6]),([1,2,2,2,7,7,7,7,8,8,8],[4,6]),([1,2,2,2,7,7,7,8,8,8,8],[5,6]),([2,3,3,3,7,7,7,8,8,8,9],[5,6]),([2,3,3,3,7,7,7,8,8,9,9],[5,6])]⟩
theorem node7_ok : checkNode node7=true := by decide +kernel
def node31 : Node := ⟨2,([0,0,0,0,1,1,7,8,8,8,8],[5,5]),[([1,2,2,2,8,8,50,56,56,56,57],[5,5,5])]⟩
theorem node31_ok : checkNode node31=true := by decide +kernel
def node55 : Node := ⟨2,([0,0,0,1,1,2,7,8,9,9,9],[4,5]),[]⟩
theorem node55_ok : checkNode node55=true := by decide +kernel
def node79 : Node := ⟨2,([0,0,0,1,8,8,8,8,14,14,14],[6,4]),[]⟩
theorem node79_ok : checkNode node79=true := by decide +kernel
def node103 : Node := ⟨2,([1,1,1,2,2,2,2,7,7,7,7],[4,6]),[]⟩
theorem node103_ok : checkNode node103=true := by decide +kernel
def node127 : Node := ⟨2,([1,1,2,2,2,7,7,7,8,8,8],[5,6]),[([7,8,14,14,14,50,50,50,56,56,56],[6,5,6]),([7,8,14,14,14,50,50,50,56,56,57],[5,5,6]),([7,8,14,14,14,50,50,50,56,56,57],[6,5,6]),([7,8,14,14,14,50,50,50,56,57,57],[5,5,6]),([7,8,14,14,14,50,50,50,56,57,57],[6,5,6])]⟩
theorem node127_ok : checkNode node127=true := by decide +kernel
def node151 : Node := ⟨2,([1,1,2,7,8,9,9,9,14,14,15],[4,5]),[]⟩
theorem node151_ok : checkNode node151=true := by decide +kernel
def node175 : Node := ⟨2,([1,2,2,2,8,8,8,8,14,14,14],[5,4]),[]⟩
theorem node175_ok : checkNode node175=true := by decide +kernel
def node199 : Node := ⟨2,([2,2,3,3,3,9,14,14,14,15,15],[5,5]),[]⟩
theorem node199_ok : checkNode node199=true := by decide +kernel
def node223 : Node := ⟨3,([0,1,1,1,1,7,49,56,56,56,56],[6,6,5]),[]⟩
theorem node223_ok : checkNode node223=true := by decide +kernel
def node247 : Node := ⟨3,([0,1,7,8,8,8,8,49,49,49,49],[6,5,6]),[]⟩
theorem node247_ok : checkNode node247=true := by decide +kernel
def node271 : Node := ⟨3,([1,2,2,2,8,8,50,56,56,56,57],[5,5,6]),[]⟩
theorem node271_ok : checkNode node271=true := by decide +kernel
def node295 : Node := ⟨3,([1,7,7,8,8,8,8,49,49,49,49],[6,6,6]),[]⟩
theorem node295_ok : checkNode node295=true := by decide +kernel
def node319 : Node := ⟨3,([7,8,14,14,14,50,50,50,56,56,57],[5,5,5]),[]⟩
theorem node319_ok : checkNode node319=true := by decide +kernel
def shard7 : List Node := [node7,node31,node55,node79,node103,node127,node151,node175,node199,node223,node247,node271,node295,node319]
theorem shard7_ok : shard7.all checkNode=true := by
  simp only [shard7,List.all_cons,List.all_nil,node7_ok,node31_ok,node55_ok,node79_ok,node103_ok,node127_ok,node151_ok,node175_ok,node199_ok,node223_ok,node247_ok,node271_ok,node295_ok,node319_ok,Bool.and_self]
#print axioms shard7_ok
end Erdos539Eleven
