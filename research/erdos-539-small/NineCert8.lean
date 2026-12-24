/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import NineCertBase
namespace Erdos539Nine
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def node8 : Node := ⟨1,([0,0,0,1,1,1,2,2,2],[3]),[([0,0,1,6,7,7,12,12,12],[5,3]),([0,0,1,7,7,7,12,12,12],[5,3]),([0,1,1,6,6,7,12,12,12],[5,3]),([0,1,1,6,7,7,12,12,12],[5,3]),([0,1,1,7,7,7,12,12,12],[5,3]),([1,1,2,6,6,7,12,12,13],[4,3]),([1,1,2,6,6,8,12,13,13],[4,3]),([1,1,2,6,7,7,12,12,12],[4,3]),([1,1,2,6,7,8,12,12,13],[4,3]),([1,1,2,6,8,8,12,12,13],[3,3]),([1,1,2,6,8,8,12,13,13],[4,3]),([1,1,2,7,8,8,12,12,13],[4,3]),([1,2,2,6,6,7,12,13,13],[4,3]),([1,2,2,6,6,8,12,13,13],[3,3]),([1,2,2,6,7,7,12,12,13],[4,3]),([1,2,2,6,7,8,12,12,13],[3,3]),([1,2,2,6,7,8,12,13,13],[4,3]),([1,2,2,7,7,7,12,12,12],[4,3]),([1,2,2,7,7,8,12,12,13],[4,3]),([1,2,2,7,8,8,12,13,13],[4,3])]⟩
theorem node8_ok : checkNode node8=true := by decide +kernel
def node32 : Node := ⟨2,([0,0,0,1,1,1,8,8,8],[3,5]),[]⟩
theorem node32_ok : checkNode node32=true := by decide +kernel
def node56 : Node := ⟨2,([0,0,1,1,2,6,6,7,7],[4,5]),[]⟩
theorem node56_ok : checkNode node56=true := by decide +kernel
def node80 : Node := ⟨2,([0,1,1,1,1,6,6,7,7],[5,5]),[]⟩
theorem node80_ok : checkNode node80=true := by decide +kernel
def node104 : Node := ⟨2,([0,1,1,6,7,7,7,12,12],[5,4]),[]⟩
theorem node104_ok : checkNode node104=true := by decide +kernel
def node128 : Node := ⟨2,([1,1,1,2,6,6,6,8,8],[3,5]),[]⟩
theorem node128_ok : checkNode node128=true := by decide +kernel
def node152 : Node := ⟨2,([1,1,2,6,6,6,7,7,8],[4,5]),[]⟩
theorem node152_ok : checkNode node152=true := by decide +kernel
def node176 : Node := ⟨2,([1,2,2,2,6,6,6,7,7],[3,5]),[]⟩
theorem node176_ok : checkNode node176=true := by decide +kernel
def node200 : Node := ⟨2,([1,2,2,6,7,7,7,8,8],[4,5]),[]⟩
theorem node200_ok : checkNode node200=true := by decide +kernel
def node224 : Node := ⟨2,([1,6,6,6,7,12,12,12,13],[5,4]),[]⟩
theorem node224_ok : checkNode node224=true := by decide +kernel
def node248 : Node := ⟨2,([2,2,3,4,4,6,6,7,7],[3,5]),[]⟩
theorem node248_ok : checkNode node248=true := by decide +kernel
def node272 : Node := ⟨2,([3,3,4,4,6,6,7,8,8],[3,5]),[]⟩
theorem node272_ok : checkNode node272=true := by decide +kernel
def node296 : Node := ⟨3,([0,1,6,6,6,36,36,37,37],[5,5,5]),[]⟩
theorem node296_ok : checkNode node296=true := by decide +kernel
def shard8 : List Node := [node8,node32,node56,node80,node104,node128,node152,node176,node200,node224,node248,node272,node296]
theorem shard8_ok : shard8.all checkNode=true := by
  simp only [shard8,List.all_cons,List.all_nil,node8_ok,node32_ok,node56_ok,node80_ok,node104_ok,node128_ok,node152_ok,node176_ok,node200_ok,node224_ok,node248_ok,node272_ok,node296_ok,Bool.and_self]
#print axioms shard8_ok
end Erdos539Nine
