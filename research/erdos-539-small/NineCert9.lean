/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import NineCertBase
namespace Erdos539Nine
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def node9 : Node := ⟨1,([0,0,0,1,1,1,2,2,2],[5]),[([1,1,2,6,7,7,12,12,12],[4,5]),([1,2,2,7,7,7,12,12,12],[4,5]),([2,3,3,7,7,8,12,12,13],[4,5]),([2,3,3,7,8,8,12,12,13],[4,5])]⟩
theorem node9_ok : checkNode node9=true := by decide +kernel
def node33 : Node := ⟨2,([0,0,0,1,1,2,6,7,7],[4,5]),[]⟩
theorem node33_ok : checkNode node33=true := by decide +kernel
def node57 : Node := ⟨2,([0,0,1,1,6,6,6,6,7],[5,5]),[]⟩
theorem node57_ok : checkNode node57=true := by decide +kernel
def node81 : Node := ⟨2,([0,1,1,1,1,8,8,8,8],[4,5]),[([2,7,7,8,8,48,48,49,49],[4,4,5])]⟩
theorem node81_ok : checkNode node81=true := by decide +kernel
def node105 : Node := ⟨2,([0,1,1,6,7,7,12,12,12],[5,3]),[]⟩
theorem node105_ok : checkNode node105=true := by decide +kernel
def node129 : Node := ⟨2,([1,1,1,2,6,6,7,8,8],[4,5]),[]⟩
theorem node129_ok : checkNode node129=true := by decide +kernel
def node153 : Node := ⟨2,([1,1,2,6,6,6,7,8,8],[3,5]),[]⟩
theorem node153_ok : checkNode node153=true := by decide +kernel
def node177 : Node := ⟨2,([1,2,2,2,6,6,6,7,7],[5,5]),[]⟩
theorem node177_ok : checkNode node177=true := by decide +kernel
def node201 : Node := ⟨2,([1,2,2,6,7,7,7,12,12],[4,4]),[]⟩
theorem node201_ok : checkNode node201=true := by decide +kernel
def node225 : Node := ⟨2,([1,6,6,6,7,12,12,13,13],[5,4]),[]⟩
theorem node225_ok : checkNode node225=true := by decide +kernel
def node249 : Node := ⟨2,([2,3,3,3,6,6,7,7,8],[4,5]),[]⟩
theorem node249_ok : checkNode node249=true := by decide +kernel
def node273 : Node := ⟨2,([3,3,4,4,6,7,7,8,8],[3,5]),[]⟩
theorem node273_ok : checkNode node273=true := by decide +kernel
def node297 : Node := ⟨3,([0,1,6,6,6,36,37,37,37],[5,5,5]),[]⟩
theorem node297_ok : checkNode node297=true := by decide +kernel
def shard9 : List Node := [node9,node33,node57,node81,node105,node129,node153,node177,node201,node225,node249,node273,node297]
theorem shard9_ok : shard9.all checkNode=true := by
  simp only [shard9,List.all_cons,List.all_nil,node9_ok,node33_ok,node57_ok,node81_ok,node105_ok,node129_ok,node153_ok,node177_ok,node201_ok,node225_ok,node249_ok,node273_ok,node297_ok,Bool.and_self]
#print axioms shard9_ok
end Erdos539Nine
