/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import NineCertBase
namespace Erdos539Nine
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def node6 : Node := ⟨1,([0,0,0,1,1,1,1,1,1],[5]),[([0,0,1,6,6,6,6,7,7],[5,5]),([0,0,1,6,6,6,7,7,7],[5,5]),([0,0,1,6,6,7,7,7,7],[5,5]),([0,1,1,6,6,6,6,7,7],[5,5]),([0,1,1,6,6,6,7,7,7],[5,5]),([0,1,1,6,6,7,7,7,7],[5,5]),([0,1,2,6,6,6,7,7,7],[4,5]),([1,1,2,6,6,6,6,7,7],[4,5]),([1,1,2,6,6,6,7,7,8],[4,5]),([1,1,2,6,6,6,7,8,8],[3,5]),([1,1,2,6,6,7,7,8,8],[4,5]),([1,1,2,6,7,7,8,8,8],[4,5]),([1,2,2,6,6,6,7,7,7],[4,5]),([1,2,2,6,6,6,7,7,8],[3,5]),([1,2,2,6,6,7,7,7,8],[4,5]),([1,2,2,6,7,7,7,8,8],[4,5]),([2,3,3,6,6,6,7,7,8],[4,5]),([2,3,3,6,6,7,7,7,8],[4,5]),([2,3,3,6,6,7,7,8,8],[4,5]),([3,3,4,6,6,7,7,8,8],[3,5]),([3,4,4,6,6,7,7,8,8],[3,5]),([3,4,4,6,6,7,7,8,9],[3,5]),([3,4,4,6,6,7,8,8,9],[3,5]),([3,4,4,6,7,7,8,8,9],[3,5])]⟩
theorem node6_ok : checkNode node6=true := by decide +kernel
def node30 : Node := ⟨2,([0,0,0,1,1,1,6,7,7],[5,5]),[]⟩
theorem node30_ok : checkNode node30=true := by decide +kernel
def node54 : Node := ⟨2,([0,0,1,1,1,6,7,7,7],[5,5]),[]⟩
theorem node54_ok : checkNode node54=true := by decide +kernel
def node78 : Node := ⟨2,([0,1,1,1,1,6,6,6,6],[5,5]),[]⟩
theorem node78_ok : checkNode node78=true := by decide +kernel
def node102 : Node := ⟨2,([0,1,1,6,6,7,7,12,12],[5,4]),[]⟩
theorem node102_ok : checkNode node102=true := by decide +kernel
def node126 : Node := ⟨2,([1,1,1,2,6,6,6,7,8],[4,5]),[]⟩
theorem node126_ok : checkNode node126=true := by decide +kernel
def node150 : Node := ⟨2,([1,1,2,2,8,12,12,13,13],[4,4]),[]⟩
theorem node150_ok : checkNode node150=true := by decide +kernel
def node174 : Node := ⟨2,([1,2,2,2,2,6,7,7,7],[4,5]),[]⟩
theorem node174_ok : checkNode node174=true := by decide +kernel
def node198 : Node := ⟨2,([1,2,2,6,6,8,8,12,12],[4,4]),[]⟩
theorem node198_ok : checkNode node198=true := by decide +kernel
def node222 : Node := ⟨2,([1,2,7,7,8,8,12,12,13],[4,4]),[]⟩
theorem node222_ok : checkNode node222=true := by decide +kernel
def node246 : Node := ⟨2,([2,2,3,3,7,12,12,13,13],[4,4]),[]⟩
theorem node246_ok : checkNode node246=true := by decide +kernel
def node270 : Node := ⟨2,([2,7,8,8,8,12,13,13,13],[4,4]),[]⟩
theorem node270_ok : checkNode node270=true := by decide +kernel
def node294 : Node := ⟨3,([0,1,1,6,7,7,36,36,36],[5,5,5]),[]⟩
theorem node294_ok : checkNode node294=true := by decide +kernel
def shard6 : List Node := [node6,node30,node54,node78,node102,node126,node150,node174,node198,node222,node246,node270,node294]
theorem shard6_ok : shard6.all checkNode=true := by
  simp only [shard6,List.all_cons,List.all_nil,node6_ok,node30_ok,node54_ok,node78_ok,node102_ok,node126_ok,node150_ok,node174_ok,node198_ok,node222_ok,node246_ok,node270_ok,node294_ok,Bool.and_self]
#print axioms shard6_ok
end Erdos539Nine
