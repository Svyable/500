/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ElevenCertBase
namespace Erdos539Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def node2 : Node := ⟨1,([0,0,0,0,0,0,1,1,1,1,1],[5]),[([0,0,0,0,0,1,7,7,8,8,8],[6,5]),([0,0,0,0,0,1,7,8,8,8,8],[5,5]),([0,0,0,0,0,1,7,8,8,8,8],[6,5]),([0,0,0,0,1,1,7,7,8,8,8],[5,5]),([0,0,0,0,1,1,7,7,8,8,8],[6,5]),([0,0,0,0,1,1,7,8,8,8,8],[5,5]),([0,0,0,0,1,1,7,8,8,8,8],[6,5]),([0,0,0,1,1,1,7,7,8,8,8],[5,5]),([0,0,0,1,1,1,7,7,8,8,8],[6,5]),([0,0,0,1,1,1,7,8,8,8,8],[6,5]),([0,0,0,1,1,2,7,8,9,9,9],[4,5]),([0,0,0,2,2,2,7,8,8,8,8],[4,5]),([0,0,1,1,1,1,7,7,7,7,7],[6,5]),([0,1,1,1,1,1,7,7,7,7,7],[5,5]),([0,1,1,1,1,1,7,7,7,7,7],[6,5]),([1,1,1,2,2,2,7,7,7,7,8],[4,5]),([1,1,1,2,2,2,7,7,7,8,8],[5,5]),([1,1,2,2,2,2,7,7,7,7,8],[4,5]),([1,1,2,2,2,2,7,7,7,8,8],[4,5]),([1,2,2,2,2,2,7,7,7,7,7],[5,5]),([1,2,2,3,3,3,7,7,7,8,8],[5,5]),([2,2,2,3,3,3,7,7,7,8,8],[5,5])]⟩
theorem node2_ok : checkNode node2=true := by decide +kernel
def node26 : Node := ⟨2,([0,0,0,0,1,1,1,9,9,9,9],[4,6]),[([1,2,2,2,8,8,8,63,63,63,64],[5,4,6])]⟩
theorem node26_ok : checkNode node26=true := by decide +kernel
def node50 : Node := ⟨2,([0,0,0,1,1,1,7,7,8,8,8],[5,6]),[([0,0,1,8,8,8,49,49,56,56,56],[6,5,6]),([0,1,1,8,8,8,49,49,56,56,56],[5,5,6]),([0,1,1,8,8,8,49,49,56,56,56],[6,5,6])]⟩
theorem node50_ok : checkNode node50=true := by decide +kernel
def node74 : Node := ⟨2,([0,0,0,1,7,7,8,14,15,15,15],[5,4]),[]⟩
theorem node74_ok : checkNode node74=true := by decide +kernel
def node98 : Node := ⟨2,([0,1,2,2,2,2,2,7,7,7,7],[5,6]),[]⟩
theorem node98_ok : checkNode node98=true := by decide +kernel
def node122 : Node := ⟨2,([1,1,2,2,2,2,7,7,7,8,8],[4,5]),[]⟩
theorem node122_ok : checkNode node122=true := by decide +kernel
def node146 : Node := ⟨2,([1,1,2,7,7,9,9,9,14,14,15],[4,5]),[]⟩
theorem node146_ok : checkNode node146=true := by decide +kernel
def node170 : Node := ⟨2,([1,2,2,2,7,7,7,14,15,15,15],[4,4]),[]⟩
theorem node170_ok : checkNode node170=true := by decide +kernel
def node194 : Node := ⟨2,([2,2,3,3,3,7,7,7,8,8,8],[5,5]),[]⟩
theorem node194_ok : checkNode node194=true := by decide +kernel
def node218 : Node := ⟨3,([0,1,1,1,1,7,7,49,56,56,56],[6,6,6]),[]⟩
theorem node218_ok : checkNode node218=true := by decide +kernel
def node242 : Node := ⟨3,([0,1,7,7,7,7,49,50,50,50,50],[6,6,6]),[]⟩
theorem node242_ok : checkNode node242=true := by decide +kernel
def node266 : Node := ⟨3,([1,2,2,2,8,8,50,50,56,56,56],[5,5,5]),[]⟩
theorem node266_ok : checkNode node266=true := by decide +kernel
def node290 : Node := ⟨3,([1,7,7,7,8,8,8,51,51,51,51],[4,5,6]),[]⟩
theorem node290_ok : checkNode node290=true := by decide +kernel
def node314 : Node := ⟨3,([7,8,8,14,14,14,50,50,50,56,57],[5,5,6]),[]⟩
theorem node314_ok : checkNode node314=true := by decide +kernel
def shard2 : List Node := [node2,node26,node50,node74,node98,node122,node146,node170,node194,node218,node242,node266,node290,node314]
theorem shard2_ok : shard2.all checkNode=true := by
  simp only [shard2,List.all_cons,List.all_nil,node2_ok,node26_ok,node50_ok,node74_ok,node98_ok,node122_ok,node146_ok,node170_ok,node194_ok,node218_ok,node242_ok,node266_ok,node290_ok,node314_ok,Bool.and_self]
#print axioms shard2_ok
end Erdos539Eleven
