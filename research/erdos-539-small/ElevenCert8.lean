/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ElevenCertBase
namespace Erdos539Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def node8 : Node := ⟨1,([0,0,0,0,1,1,1,1,2,2,2],[4]),[([0,0,0,1,7,8,8,8,14,14,14],[6,4]),([0,0,0,1,8,8,8,8,14,14,14],[5,4]),([0,0,0,1,8,8,8,8,14,14,14],[6,4]),([1,1,1,2,7,7,9,9,14,14,15],[4,4]),([1,1,1,2,7,7,9,9,14,15,15],[5,4]),([1,1,1,2,7,8,9,9,14,14,15],[5,4]),([1,1,1,2,7,9,9,9,14,14,14],[4,4]),([1,1,1,2,7,9,9,9,14,14,15],[4,4]),([1,1,1,2,8,9,9,9,14,14,14],[4,4]),([1,1,2,2,7,7,7,9,14,15,15],[4,4]),([1,1,2,2,7,7,7,9,15,15,15],[5,4]),([1,1,2,2,7,7,8,9,14,15,15],[5,4]),([1,1,2,2,7,7,9,9,14,14,15],[4,4]),([1,1,2,2,7,7,9,9,14,15,15],[4,4]),([1,1,2,2,7,8,9,9,14,14,15],[4,4]),([1,2,2,2,7,7,7,8,15,15,15],[5,4]),([1,2,2,2,7,7,7,9,14,15,15],[4,4]),([1,2,2,2,7,7,7,9,15,15,15],[4,4]),([1,2,2,2,7,7,8,9,14,15,15],[4,4]),([1,2,2,2,7,8,8,8,14,14,14],[4,4]),([1,2,2,2,8,8,8,8,14,14,14],[5,4]),([2,3,3,3,8,8,8,9,14,14,14],[5,4]),([2,3,3,3,8,8,9,9,14,14,14],[5,4])]⟩
theorem node8_ok : checkNode node8=true := by decide +kernel
def node32 : Node := ⟨2,([0,0,0,0,1,1,7,8,8,8,8],[5,6]),[([1,2,2,2,8,8,50,56,56,56,57],[5,5,6])]⟩
theorem node32_ok : checkNode node32=true := by decide +kernel
def node56 : Node := ⟨2,([0,0,0,1,1,7,7,7,8,8,8],[5,5]),[([0,0,1,7,7,50,50,50,56,56,56],[6,5,5]),([0,1,1,7,7,50,50,50,56,56,56],[5,5,5]),([0,1,1,7,7,50,50,50,56,56,56],[6,5,5])]⟩
theorem node56_ok : checkNode node56=true := by decide +kernel
def node80 : Node := ⟨2,([0,0,0,1,8,8,8,14,14,14,14],[6,4]),[]⟩
theorem node80_ok : checkNode node80=true := by decide +kernel
def node104 : Node := ⟨2,([1,1,1,2,2,2,2,7,7,7,8],[4,6]),[]⟩
theorem node104_ok : checkNode node104=true := by decide +kernel
def node128 : Node := ⟨2,([1,1,2,2,2,8,14,14,14,14,15],[4,5]),[]⟩
theorem node128_ok : checkNode node128=true := by decide +kernel
def node152 : Node := ⟨2,([1,1,2,7,8,9,9,14,14,14,15],[4,4]),[]⟩
theorem node152_ok : checkNode node152=true := by decide +kernel
def node176 : Node := ⟨2,([1,2,2,2,8,8,8,14,14,14,14],[4,4]),[]⟩
theorem node176_ok : checkNode node176=true := by decide +kernel
def node200 : Node := ⟨2,([2,3,3,3,7,7,7,8,8,8,9],[5,6]),[]⟩
theorem node200_ok : checkNode node200=true := by decide +kernel
def node224 : Node := ⟨3,([0,1,1,1,1,7,49,56,56,56,56],[6,6,6]),[]⟩
theorem node224_ok : checkNode node224=true := by decide +kernel
def node248 : Node := ⟨3,([0,1,7,8,8,8,8,49,49,49,49],[6,6,6]),[]⟩
theorem node248_ok : checkNode node248=true := by decide +kernel
def node272 : Node := ⟨3,([1,2,2,2,8,8,50,56,56,56,57],[5,6,5]),[]⟩
theorem node272_ok : checkNode node272=true := by decide +kernel
def node296 : Node := ⟨3,([7,7,7,8,14,14,14,50,50,50,56],[6,5,6]),[]⟩
theorem node296_ok : checkNode node296=true := by decide +kernel
def node320 : Node := ⟨3,([7,8,14,14,14,50,50,50,56,56,57],[5,5,6]),[]⟩
theorem node320_ok : checkNode node320=true := by decide +kernel
def shard8 : List Node := [node8,node32,node56,node80,node104,node128,node152,node176,node200,node224,node248,node272,node296,node320]
theorem shard8_ok : shard8.all checkNode=true := by
  simp only [shard8,List.all_cons,List.all_nil,node8_ok,node32_ok,node56_ok,node80_ok,node104_ok,node128_ok,node152_ok,node176_ok,node200_ok,node224_ok,node248_ok,node272_ok,node296_ok,node320_ok,Bool.and_self]
#print axioms shard8_ok
end Erdos539Eleven
