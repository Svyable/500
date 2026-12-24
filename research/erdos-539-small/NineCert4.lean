/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import NineCertBase
namespace Erdos539Nine
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def node4 : Node := ⟨1,([0,0,0,0,1,1,1,1,2],[4]),[([0,0,0,1,6,6,7,7,12],[5,4]),([0,0,0,1,6,7,7,7,12],[5,4]),([0,0,1,1,6,6,6,7,12],[5,4]),([0,0,1,1,6,6,7,7,12],[5,4]),([0,0,1,1,6,7,7,7,12],[5,4]),([0,1,1,1,6,6,6,6,12],[5,4]),([0,1,1,1,6,6,6,7,12],[5,4]),([0,1,1,1,6,6,7,7,12],[5,4]),([0,1,1,1,6,7,7,7,12],[5,4]),([0,1,1,2,6,6,7,7,12],[4,4]),([1,1,1,2,6,6,6,7,12],[4,4]),([1,1,2,2,6,6,7,7,12],[4,4]),([1,1,2,2,6,6,7,8,12],[3,4]),([1,1,2,2,6,6,7,8,13],[4,4]),([1,1,2,2,6,7,7,8,12],[4,4]),([1,1,2,2,6,7,8,8,13],[4,4]),([1,1,2,2,7,7,8,8,12],[4,4]),([1,2,2,2,6,6,7,7,12],[3,4]),([1,2,2,2,6,6,7,7,12],[5,4]),([1,2,2,2,6,7,7,7,12],[4,4]),([2,2,3,3,6,6,7,7,12],[4,4]),([2,2,3,3,6,7,7,8,12],[4,4])]⟩
theorem node4_ok : checkNode node4=true := by decide +kernel
def node28 : Node := ⟨2,([0,0,0,1,1,1,6,6,6],[5,5]),[([0,0,1,6,6,6,36,37,37],[5,5,5]),([0,0,1,6,6,6,37,37,37],[5,5,5]),([0,0,1,6,7,7,36,36,36],[5,5,5]),([0,0,1,7,7,7,36,36,36],[5,5,5]),([0,1,1,6,6,6,36,36,37],[5,5,5]),([0,1,1,6,6,6,36,37,37],[5,5,5]),([0,1,1,6,6,6,37,37,37],[5,5,5]),([0,1,1,6,6,7,36,36,36],[5,5,5]),([0,1,1,6,7,7,36,36,36],[5,5,5]),([0,1,1,7,7,7,36,36,36],[5,5,5])]⟩
theorem node28_ok : checkNode node28=true := by decide +kernel
def node52 : Node := ⟨2,([0,0,1,1,1,6,6,6,7],[5,5]),[]⟩
theorem node52_ok : checkNode node52=true := by decide +kernel
def node76 : Node := ⟨2,([0,1,1,1,1,1,6,6,6],[5,5]),[([0,6,6,7,7,7,36,36,36],[5,5,5]),([1,6,6,6,7,7,36,36,36],[5,5,5]),([1,6,6,6,7,7,37,37,37],[5,5,5]),([1,6,6,6,7,7,38,38,38],[3,5,5]),([1,6,6,7,7,7,36,36,36],[5,5,5]),([1,6,6,7,7,7,38,38,38],[4,5,5])]⟩
theorem node76_ok : checkNode node76=true := by decide +kernel
def node100 : Node := ⟨2,([0,1,1,6,6,6,7,12,12],[5,4]),[]⟩
theorem node100_ok : checkNode node100=true := by decide +kernel
def node124 : Node := ⟨2,([1,1,1,2,2,6,7,8,8],[4,5]),[]⟩
theorem node124_ok : checkNode node124=true := by decide +kernel
def node148 : Node := ⟨2,([1,1,2,2,7,7,8,8,12],[4,4]),[]⟩
theorem node148_ok : checkNode node148=true := by decide +kernel
def node172 : Node := ⟨2,([1,1,2,7,8,8,12,12,13],[4,3]),[]⟩
theorem node172_ok : checkNode node172=true := by decide +kernel
def node196 : Node := ⟨2,([1,2,2,6,6,7,8,13,13],[4,4]),[]⟩
theorem node196_ok : checkNode node196=true := by decide +kernel
def node220 : Node := ⟨2,([1,2,6,7,8,8,12,12,13],[3,4]),[]⟩
theorem node220_ok : checkNode node220=true := by decide +kernel
def node244 : Node := ⟨2,([2,2,3,3,6,6,7,7,12],[4,4]),[]⟩
theorem node244_ok : checkNode node244=true := by decide +kernel
def node268 : Node := ⟨2,([2,7,7,8,8,12,12,13,13],[4,4]),[]⟩
theorem node268_ok : checkNode node268=true := by decide +kernel
def node292 : Node := ⟨3,([0,1,1,6,6,6,37,37,37],[5,5,5]),[]⟩
theorem node292_ok : checkNode node292=true := by decide +kernel
def shard4 : List Node := [node4,node28,node52,node76,node100,node124,node148,node172,node196,node220,node244,node268,node292]
theorem shard4_ok : shard4.all checkNode=true := by
  simp only [shard4,List.all_cons,List.all_nil,node4_ok,node28_ok,node52_ok,node76_ok,node100_ok,node124_ok,node148_ok,node172_ok,node196_ok,node220_ok,node244_ok,node268_ok,node292_ok,Bool.and_self]
#print axioms shard4_ok
end Erdos539Nine
