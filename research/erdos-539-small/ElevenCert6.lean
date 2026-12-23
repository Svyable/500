/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ElevenCertBase
namespace Erdos539Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def node6 : Node := ⟨1,([0,0,0,0,0,1,2,2,2,2,2],[5]),[([0,1,1,1,1,7,14,14,14,14,14],[6,5]),([1,1,2,2,2,8,14,14,14,14,15],[4,5]),([1,1,2,2,2,8,14,14,14,15,15],[5,5]),([1,2,2,2,2,8,14,14,14,14,15],[4,5]),([1,2,2,2,2,8,14,14,14,15,15],[4,5]),([2,2,3,3,3,8,14,14,14,15,15],[5,5]),([2,2,3,3,3,9,14,14,14,15,15],[5,5])]⟩
theorem node6_ok : checkNode node6=true := by decide +kernel
def node30 : Node := ⟨2,([0,0,0,0,1,1,7,7,8,8,8],[6,6]),[([1,2,2,2,8,8,50,50,56,56,56],[5,6,6])]⟩
theorem node30_ok : checkNode node30=true := by decide +kernel
def node54 : Node := ⟨2,([0,0,0,1,1,1,7,8,8,8,8],[6,6]),[]⟩
theorem node54_ok : checkNode node54=true := by decide +kernel
def node78 : Node := ⟨2,([0,0,0,1,8,8,8,8,14,14,14],[5,4]),[]⟩
theorem node78_ok : checkNode node78=true := by decide +kernel
def node102 : Node := ⟨2,([1,1,1,1,2,7,7,7,9,9,9],[4,6]),[]⟩
theorem node102_ok : checkNode node102=true := by decide +kernel
def node126 : Node := ⟨2,([1,1,2,2,2,7,7,7,8,8,8],[5,5]),[([7,8,14,14,14,50,50,50,56,56,56],[6,5,5]),([7,8,14,14,14,50,50,50,56,56,57],[5,5,5]),([7,8,14,14,14,50,50,50,56,56,57],[6,5,5]),([7,8,14,14,14,50,50,50,56,57,57],[5,5,5]),([7,8,14,14,14,50,50,50,56,57,57],[6,5,5])]⟩
theorem node126_ok : checkNode node126=true := by decide +kernel
def node150 : Node := ⟨2,([1,1,2,7,8,8,9,9,14,14,15],[5,5]),[]⟩
theorem node150_ok : checkNode node150=true := by decide +kernel
def node174 : Node := ⟨2,([1,2,2,2,7,8,8,8,14,14,14],[4,4]),[]⟩
theorem node174_ok : checkNode node174=true := by decide +kernel
def node198 : Node := ⟨2,([2,2,3,3,3,8,14,14,14,15,15],[5,5]),[]⟩
theorem node198_ok : checkNode node198=true := by decide +kernel
def node222 : Node := ⟨3,([0,1,1,1,1,7,49,56,56,56,56],[6,5,6]),[]⟩
theorem node222_ok : checkNode node222=true := by decide +kernel
def node246 : Node := ⟨3,([0,1,7,8,8,8,8,49,49,49,49],[5,6,6]),[]⟩
theorem node246_ok : checkNode node246=true := by decide +kernel
def node270 : Node := ⟨3,([1,2,2,2,8,8,50,56,56,56,57],[5,5,5]),[]⟩
theorem node270_ok : checkNode node270=true := by decide +kernel
def node294 : Node := ⟨3,([1,7,7,8,8,8,8,49,49,49,49],[6,5,6]),[]⟩
theorem node294_ok : checkNode node294=true := by decide +kernel
def node318 : Node := ⟨3,([7,8,14,14,14,50,50,50,56,56,56],[6,5,6]),[]⟩
theorem node318_ok : checkNode node318=true := by decide +kernel
def shard6 : List Node := [node6,node30,node54,node78,node102,node126,node150,node174,node198,node222,node246,node270,node294,node318]
theorem shard6_ok : shard6.all checkNode=true := by
  simp only [shard6,List.all_cons,List.all_nil,node6_ok,node30_ok,node54_ok,node78_ok,node102_ok,node126_ok,node150_ok,node174_ok,node198_ok,node222_ok,node246_ok,node270_ok,node294_ok,node318_ok,Bool.and_self]
#print axioms shard6_ok
end Erdos539Eleven
