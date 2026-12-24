/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import ElevenCertBase
namespace Erdos539Eleven
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def node17 : Node := ⟨2,([0,0,0,0,0,1,7,7,8,8,8],[6,5]),[([0,1,1,1,1,7,49,49,56,56,56],[6,6,5]),([1,1,2,2,2,8,50,50,56,56,56],[5,6,5])]⟩
theorem node17_ok : checkNode node17=true := by decide +kernel
def node41 : Node := ⟨2,([0,0,0,0,1,7,8,8,8,8,8],[5,5]),[([1,2,2,2,8,50,56,56,56,57,57],[5,5,5])]⟩
theorem node41_ok : checkNode node41=true := by decide +kernel
def node65 : Node := ⟨2,([0,0,0,1,1,7,8,8,8,8,8],[6,6]),[]⟩
theorem node65_ok : checkNode node65=true := by decide +kernel
def node89 : Node := ⟨2,([0,1,1,1,1,1,1,7,7,7,7],[5,6]),[([1,7,7,7,7,8,8,50,50,50,50],[6,5,6]),([1,7,7,7,7,8,8,51,51,51,51],[4,5,6]),([1,7,7,7,8,8,8,49,49,49,49],[6,5,6]),([1,7,7,7,8,8,8,51,51,51,51],[4,5,6]),([1,7,7,8,8,8,8,49,49,49,49],[5,5,6]),([1,7,7,8,8,8,8,49,49,49,49],[6,5,6])]⟩
theorem node89_ok : checkNode node89=true := by decide +kernel
def node113 : Node := ⟨2,([1,1,1,2,7,8,9,9,14,14,15],[5,4]),[]⟩
theorem node113_ok : checkNode node113=true := by decide +kernel
def node137 : Node := ⟨2,([1,1,2,2,7,7,9,14,15,15,15],[5,4]),[]⟩
theorem node137_ok : checkNode node137=true := by decide +kernel
def node161 : Node := ⟨2,([1,2,2,2,2,7,7,7,8,8,8],[4,6]),[]⟩
theorem node161_ok : checkNode node161=true := by decide +kernel
def node185 : Node := ⟨2,([1,2,2,7,7,8,8,9,14,15,15],[5,5]),[]⟩
theorem node185_ok : checkNode node185=true := by decide +kernel
def node209 : Node := ⟨3,([0,0,1,1,8,8,8,49,56,56,56],[5,5,6]),[]⟩
theorem node209_ok : checkNode node209=true := by decide +kernel
def node233 : Node := ⟨3,([0,1,1,8,8,8,49,49,56,56,56],[5,5,5]),[]⟩
theorem node233_ok : checkNode node233=true := by decide +kernel
def node257 : Node := ⟨3,([1,1,2,2,2,8,50,50,56,56,56],[5,6,6]),[]⟩
theorem node257_ok : checkNode node257=true := by decide +kernel
def node281 : Node := ⟨3,([1,2,2,2,8,50,56,56,56,57,57],[5,5,6]),[]⟩
theorem node281_ok : checkNode node281=true := by decide +kernel
def node305 : Node := ⟨3,([7,8,8,8,14,14,14,50,50,50,56],[5,5,6]),[]⟩
theorem node305_ok : checkNode node305=true := by decide +kernel
def shard17 : List Node := [node17,node41,node65,node89,node113,node137,node161,node185,node209,node233,node257,node281,node305]
theorem shard17_ok : shard17.all checkNode=true := by
  simp only [shard17,List.all_cons,List.all_nil,node17_ok,node41_ok,node65_ok,node89_ok,node113_ok,node137_ok,node161_ok,node185_ok,node209_ok,node233_ok,node257_ok,node281_ok,node305_ok,Bool.and_self]
#print axioms shard17_ok
end Erdos539Eleven
