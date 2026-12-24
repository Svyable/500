/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ElevenCertBase
namespace Erdos539Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def node9 : Node := ⟨1,([0,0,0,0,1,1,1,2,2,2,2],[4]),[([0,0,0,1,7,7,8,14,15,15,15],[5,4]),([0,0,0,1,7,8,8,14,15,15,15],[5,4]),([0,0,0,1,8,8,8,14,14,14,14],[6,4]),([1,1,1,2,7,9,9,14,14,14,15],[4,4]),([1,1,1,2,7,9,9,14,14,15,15],[5,4]),([1,1,1,2,9,9,9,14,14,14,15],[4,4]),([1,1,2,2,7,7,9,14,14,15,15],[4,4]),([1,1,2,2,7,7,9,14,15,15,15],[5,4]),([1,1,2,2,7,8,9,14,14,15,15],[5,4]),([1,1,2,2,7,9,9,14,14,14,15],[4,4]),([1,1,2,2,7,9,9,14,14,15,15],[4,4]),([1,2,2,2,7,7,7,14,15,15,15],[4,4]),([1,2,2,2,7,7,9,14,14,15,15],[4,4]),([1,2,2,2,7,7,9,14,15,15,15],[4,4]),([1,2,2,2,8,8,8,14,14,14,14],[4,4]),([1,2,2,2,8,8,8,14,14,14,15],[5,4]),([2,3,3,3,8,8,9,14,14,14,15],[5,4]),([2,3,3,3,8,9,9,14,14,14,15],[5,4])]⟩
theorem node9_ok : checkNode node9=true := by decide +kernel
def node33 : Node := ⟨2,([0,0,0,0,1,1,7,8,8,8,8],[6,5]),[([1,2,2,2,8,8,50,56,56,56,57],[5,6,5])]⟩
theorem node33_ok : checkNode node33=true := by decide +kernel
def node57 : Node := ⟨2,([0,0,0,1,1,7,7,7,8,8,8],[5,6]),[]⟩
theorem node57_ok : checkNode node57=true := by decide +kernel
def node81 : Node := ⟨2,([0,0,0,2,2,2,2,7,8,8,8],[4,6]),[]⟩
theorem node81_ok : checkNode node81=true := by decide +kernel
def node105 : Node := ⟨2,([1,1,1,2,2,2,7,7,7,7,8],[4,5]),[]⟩
theorem node105_ok : checkNode node105=true := by decide +kernel
def node129 : Node := ⟨2,([1,1,2,2,2,8,14,14,14,15,15],[5,5]),[]⟩
theorem node129_ok : checkNode node129=true := by decide +kernel
def node153 : Node := ⟨2,([1,1,2,7,8,9,9,14,14,15,15],[5,4]),[]⟩
theorem node153_ok : checkNode node153=true := by decide +kernel
def node177 : Node := ⟨2,([1,2,2,2,8,8,8,14,14,14,15],[5,4]),[]⟩
theorem node177_ok : checkNode node177=true := by decide +kernel
def node201 : Node := ⟨2,([2,3,3,3,7,7,7,8,8,9,9],[5,6]),[]⟩
theorem node201_ok : checkNode node201=true := by decide +kernel
def node225 : Node := ⟨3,([0,1,1,7,7,7,7,49,50,50,50],[5,6,6]),[]⟩
theorem node225_ok : checkNode node225=true := by decide +kernel
def node249 : Node := ⟨3,([0,7,7,8,8,8,49,49,50,50,50],[5,5,5]),[]⟩
theorem node249_ok : checkNode node249=true := by decide +kernel
def node273 : Node := ⟨3,([1,2,2,2,8,8,50,56,56,56,57],[5,6,6]),[]⟩
theorem node273_ok : checkNode node273=true := by decide +kernel
def node297 : Node := ⟨3,([7,7,8,8,14,14,14,50,50,50,56],[5,5,6]),[]⟩
theorem node297_ok : checkNode node297=true := by decide +kernel
def node321 : Node := ⟨3,([7,8,14,14,14,50,50,50,56,56,57],[6,5,5]),[]⟩
theorem node321_ok : checkNode node321=true := by decide +kernel
def shard9 : List Node := [node9,node33,node57,node81,node105,node129,node153,node177,node201,node225,node249,node273,node297,node321]
theorem shard9_ok : shard9.all checkNode=true := by
  simp only [shard9,List.all_cons,List.all_nil,node9_ok,node33_ok,node57_ok,node81_ok,node105_ok,node129_ok,node153_ok,node177_ok,node201_ok,node225_ok,node249_ok,node273_ok,node297_ok,node321_ok,Bool.and_self]
#print axioms shard9_ok
end Erdos539Eleven
