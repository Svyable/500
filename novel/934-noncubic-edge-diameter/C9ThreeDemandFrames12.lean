/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Generated witnessed t3 rejection trees; untrusted until kernel checked. -/
module
public import C9ThreeRejectTree
public import C9NineThreeFrames
@[expose] public section
namespace C9Collision
open C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def reqs3_166 : List ThreeReq := [((6,15),(9,12))]
def tree3_166 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.fork (.fork (.fork (.fork (.leaf (.localFail 3)) (.collision (6,7))) (.fork (.leaf (.arcFail (6,8))) (.collision (2,3)))) (.fork (.skip (.leaf (.arcFail (6,7)))) (.collision (2,3)))) (.collision (2,3)))) (.fork (.demand ((6,15),(9,12))) (.collision (2,3)))) (.collision (1,2))) (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (1,2))) (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2)))) (.fork
  (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.fork (.fork (.fork (.fork (.leaf (.arcFail (4,6))) (.collision (2,3))) (.collision (1,2))) (.collision (2,3))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.skip (.fork (.fork (.fork (.leaf (.arcFail (3,8))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))))) (.collision (2,3))) (.collision (0,1))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1)))) (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.leaf (.localFail 3)) (.collision (6,7))) (.fork (.leaf (.arcFail (6,8))) (.collision
  (5,6)))) (.fork (.skip (.leaf (.arcFail (6,7)))) (.collision (5,6)))) (.fork (.fork (.fork (.leaf (.localFail 3)) (.collision (2,3))) (.collision (2,3))) (.fork (.skip (.leaf (.arcFail (6,7)))) (.collision (2,3)))))) (.skip (.fork (.fork (.fork (.fork (.leaf (.arcFail (5,6))) (.collision (6,7))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))))) (.collision (1,2))) (.collision (0,1))) (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.leaf (.arcFail (4,6))) (.collision (6,7))) (.collision (1,2))) (.collision (4,5))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1))) (.collision (6,7)))) (.fork (.fork (.fork (.fork (.fork (.fork
  (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,6))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))))) (.collision (1,2))) (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2)))) (.collision (0,1))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (2,3)))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.leaf (.localFail 5)) (.collision (6,7))) (.skip (.leaf (.localFail 4))))) (.collision (2,3))))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1)))
  (.collision (0,1))))))) (.collision (0,1))) (.collision (6,7))) (.collision (5,6)))) (.collision (0,1)))) (.collision (0,1))) (.collision (7,8))) (.skip (.fork (.skip (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (5,6))) (.skip (.demand ((6,15),(9,12))))) (.collision (1,2))) (.collision (5,6))) (.collision (5,6))) (.collision (0,1))) (.collision (6,7))) (.collision (6,7))) (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (2,3)))) (.collision (1,2))) (.collision (4,5))) (.collision (0,1))) (.collision (0,1))) (.collision (6,7)))))) (.collision (0,1))) (.collision (5,6))))) (.collision (0,1)))) (.collision
  (0,1)))))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1)))))) (.collision (2,11))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2)))
theorem reqs3_ok_166 : reqs3_166.all (threeReqValid C9NineThree.f166)=true := by decide +kernel
theorem tree3_ok_166 : checkThreeTree C9NineThree.f166 (C9NineThree.data C9NineThree.f166)
    reqs3_166 tree3_166 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f166)))
    (start (C9NineThree.data C9NineThree.f166))=true := by decide +kernel
#print axioms reqs3_ok_166
#print axioms tree3_ok_166
def reqs3_167 : List ThreeReq := [((6,15),(9,12))]
def tree3_167 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.localFail 3)) (.collision (6,7))) (.collision (6,7))) (.fork (.fork (.leaf (.arcFail (6,7))) (.collision (5,6))) (.collision (5,6)))) (.collision (2,3))) (.collision (5,6))) (.collision (2,3))) (.collision (6,7)))) (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.leaf (.arcFail (4,6))) (.collision (5,6))) (.collision (2,3)))) (.collision (2,3))) (.collision
  (2,3))) (.collision (2,3))) (.collision (1,2))))) (.collision (0,1))) (.collision (6,7))) (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.leaf (.localFail 4)) (.collision (0,1))) (.collision (6,7))) (.collision (0,1))) (.collision (2,3)))) (.collision (2,3))) (.collision (0,1)))) (.skip (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.leaf (.arcFail (4,6))) (.collision (0,1))) (.collision (1,2)))) (.collision (1,2)))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1)))) (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,6))) (.collision (6,7))) (.collision (2,3))) (.collision
  (3,4))) (.collision (2,3))) (.collision (2,3)))) (.collision (2,3)))) (.collision (0,1))) (.collision (0,1))) (.collision (2,3))) (.collision (3,4))))) (.collision (0,1))))))) (.collision (6,7))) (.collision (6,7))) (.collision (6,7))) (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (5,6))) (.collision (0,1))) (.collision (0,1)))))) (.collision (2,3))) (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (0,1)))))))) (.collision (8,0))))) (.collision (5,6))) (.collision (6,7))) (.collision (2,3))) (.collision (1,2))) (.collision (6,7)))))
theorem reqs3_ok_167 : reqs3_167.all (threeReqValid C9NineThree.f167)=true := by decide +kernel
theorem tree3_ok_167 : checkThreeTree C9NineThree.f167 (C9NineThree.data C9NineThree.f167)
    reqs3_167 tree3_167 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f167)))
    (start (C9NineThree.data C9NineThree.f167))=true := by decide +kernel
#print axioms reqs3_ok_167
#print axioms tree3_ok_167
def reqs3_168 : List ThreeReq := [((1,10),(13,16)),((2,11),(7,16)),((6,15),(9,12))]
def tree3_168 : ThreeRejectTree :=
  (.skip (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((2,11),(7,16))) (.collision (2,3)))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))) (.collision (2,3)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))
theorem reqs3_ok_168 : reqs3_168.all (threeReqValid C9NineThree.f168)=true := by decide +kernel
theorem tree3_ok_168 : checkThreeTree C9NineThree.f168 (C9NineThree.data C9NineThree.f168)
    reqs3_168 tree3_168 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f168)))
    (start (C9NineThree.data C9NineThree.f168))=true := by decide +kernel
#print axioms reqs3_ok_168
#print axioms tree3_ok_168
def reqs3_169 : List ThreeReq := [((1,10),(13,16)),((2,11),(7,16))]
def tree3_169 : ThreeRejectTree :=
  (.collision (2,3))
theorem reqs3_ok_169 : reqs3_169.all (threeReqValid C9NineThree.f169)=true := by decide +kernel
theorem tree3_ok_169 : checkThreeTree C9NineThree.f169 (C9NineThree.data C9NineThree.f169)
    reqs3_169 tree3_169 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f169)))
    (start (C9NineThree.data C9NineThree.f169))=true := by decide +kernel
#print axioms reqs3_ok_169
#print axioms tree3_ok_169
def reqs3_170 : List ThreeReq := [((1,10),(13,16)),((2,11),(7,16)),((6,15),(9,12))]
def tree3_170 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_170 : reqs3_170.all (threeReqValid C9NineThree.f170)=true := by decide +kernel
theorem tree3_ok_170 : checkThreeTree C9NineThree.f170 (C9NineThree.data C9NineThree.f170)
    reqs3_170 tree3_170 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f170)))
    (start (C9NineThree.data C9NineThree.f170))=true := by decide +kernel
#print axioms reqs3_ok_170
#print axioms tree3_ok_170
def reqs3_171 : List ThreeReq := [((1,10),(13,16)),((2,11),(7,16)),((6,15),(9,12))]
def tree3_171 : ThreeRejectTree :=
  (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.demand ((1,10),(13,16))) (.collision (4,5))) (.collision (4,5))) (.collision (4,5))) (.collision (1,10))))) (.collision (4,5))) (.collision (3,4))) (.collision (3,4))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.demand ((1,10),(13,16))) (.collision (4,5))) (.collision (4,5))) (.collision (0,1))) (.collision (0,1))))) (.collision (4,5))) (.collision (3,4))) (.collision (3,4))) (.collision (0,1)))) (.collision (4,5)))) (.collision (2,3)))) (.collision (0,1))) (.collision (3,4))) (.collision
  (0,1))) (.collision (3,4))) (.collision (4,5)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_171 : reqs3_171.all (threeReqValid C9NineThree.f171)=true := by decide +kernel
theorem tree3_ok_171 : checkThreeTree C9NineThree.f171 (C9NineThree.data C9NineThree.f171)
    reqs3_171 tree3_171 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f171)))
    (start (C9NineThree.data C9NineThree.f171))=true := by decide +kernel
#print axioms reqs3_ok_171
#print axioms tree3_ok_171
def reqs3_172 : List ThreeReq := [((1,10),(13,16)),((2,11),(7,16))]
def tree3_172 : ThreeRejectTree :=
  (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((1,10),(13,16))) (.fork (.fork (.fork (.fork (.demand ((2,11),(7,16))) (.fork (.fork (.skip (.fork (.skip (.fork (.skip (.leaf (.localFail 5))) (.collision (0,1)))) (.skip (.fork (.skip (.leaf (.arcFail (5,8)))) (.collision (0,1)))))) (.collision (3,4))) (.collision (0,1)))) (.fork (.demand ((2,11),(7,16))) (.collision (0,1)))) (.fork (.skip (.demand ((2,11),(7,16)))) (.collision (2,3)))) (.collision (0,1))))) (.skip (.skip (.fork (.fork (.fork (.fork (.demand ((2,11),(7,16))) (.fork (.skip
  (.skip (.fork (.fork (.fork (.fork (.leaf (.localFail 6)) (.collision (8,0))) (.fork (.leaf (.arcFail (6,8))) (.collision (6,7)))) (.collision (3,4))) (.collision (3,4))))) (.collision (2,3)))) (.fork (.demand ((2,11),(7,16))) (.collision (2,3)))) (.collision (1,2))) (.collision (8,0)))))) (.fork (.skip (.fork (.demand ((1,10),(13,16))) (.collision (0,1)))) (.collision (1,2))))) (.collision (8,0))) (.collision (0,9))) (.collision (3,4))) (.collision (2,3))) (.collision (0,1))) (.collision (0,9))) (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((1,10),(13,16))) (.collision (5,6)))) (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.skip (.fork (.fork (.fork (.fork
  (.leaf (.localFail 4)) (.collision (5,6))) (.collision (5,6))) (.collision (3,4))) (.collision (3,4))))) (.collision (2,3)))) (.collision (2,3))) (.collision (1,2))) (.collision (4,5)))))) (.collision (2,3)))) (.collision (2,3))) (.collision (3,4))) (.collision (2,3))) (.collision (2,3))) (.collision (0,1))))) (.collision (5,6))) (.collision (3,4)))) (.collision (0,1))) (.collision (2,3))) (.collision (8,0))) (.collision (0,9))) (.collision (5,6))) (.collision (3,4)))) (.collision (0,1)))))
theorem reqs3_ok_172 : reqs3_172.all (threeReqValid C9NineThree.f172)=true := by decide +kernel
theorem tree3_ok_172 : checkThreeTree C9NineThree.f172 (C9NineThree.data C9NineThree.f172)
    reqs3_172 tree3_172 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f172)))
    (start (C9NineThree.data C9NineThree.f172))=true := by decide +kernel
#print axioms reqs3_ok_172
#print axioms tree3_ok_172
def reqs3_173 : List ThreeReq := [((1,10),(13,16)),((2,11),(7,16))]
def tree3_173 : ThreeRejectTree :=
  (.skip (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.demand ((1,10),(13,16))) (.fork (.fork (.fork (.fork (.demand ((2,11),(7,16))) (.fork (.fork (.skip (.fork (.skip (.fork (.skip (.leaf (.localFail 5))) (.collision (6,7)))) (.skip (.fork (.skip (.leaf (.arcFail (5,8)))) (.collision (3,4)))))) (.collision (3,4))) (.collision (6,7)))) (.fork (.demand ((2,11),(7,16))) (.collision (1,2)))) (.fork (.fork (.demand ((2,11),(7,16))) (.collision (1,2))) (.collision (2,3)))) (.collision (7,8))))) (.skip (.fork (.demand ((1,10),(13,16))) (.skip (.fork (.fork (.fork
  (.demand ((2,11),(7,16))) (.collision (1,2))) (.collision (2,3))) (.collision (0,1))))))) (.fork (.skip (.fork (.demand ((1,10),(13,16))) (.skip (.fork (.skip (.skip (.demand ((2,11),(7,16))))) (.collision (0,1)))))) (.collision (1,2)))))) (.collision (4,5))) (.collision (3,4))) (.skip (.skip (.skip (.skip (.fork (.fork (.skip (.fork (.demand ((1,10),(13,16))) (.fork (.fork (.fork (.skip (.demand ((2,11),(7,16)))) (.collision (2,3))) (.collision (2,3))) (.collision (6,7))))) (.collision (2,3))) (.collision (1,2)))))))) (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.skip (.skip (.skip (.fork (.fork (.fork (.demand ((2,11),(7,16))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.localFail 1)) (.collision (6,7)))
  (.collision (4,5))) (.collision (3,4))) (.collision (3,4))) (.collision (2,3))) (.collision (3,4))) (.collision (6,7)))) (.collision (4,5))) (.collision (2,3)))))) (.collision (0,1))) (.collision (0,1))))))))) (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.demand ((1,10),(13,16))) (.collision (6,7)))) (.skip (.fork (.demand ((1,10),(13,16))) (.collision (6,7))))) (.fork (.skip (.fork (.demand ((1,10),(13,16))) (.collision (1,2)))) (.collision (0,1)))))) (.collision (4,5))) (.collision (3,4))) (.collision (6,7))) (.collision (6,7)))) (.collision (6,7))) (.collision (4,5))) (.collision (2,3)))) (.collision (1,10))) (.collision (3,4))) (.collision (7,8))) (.collision (6,7))) (.collision (4,5))))) (.collision (1,10))) (.collision (3,4))))
theorem reqs3_ok_173 : reqs3_173.all (threeReqValid C9NineThree.f173)=true := by decide +kernel
theorem tree3_ok_173 : checkThreeTree C9NineThree.f173 (C9NineThree.data C9NineThree.f173)
    reqs3_173 tree3_173 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f173)))
    (start (C9NineThree.data C9NineThree.f173))=true := by decide +kernel
#print axioms reqs3_ok_173
#print axioms tree3_ok_173
def reqs3_174 : List ThreeReq := [((1,10),(13,16)),((2,11),(7,16)),((6,15),(9,12))]
def tree3_174 : ThreeRejectTree :=
  (.collision (7,16))
theorem reqs3_ok_174 : reqs3_174.all (threeReqValid C9NineThree.f174)=true := by decide +kernel
theorem tree3_ok_174 : checkThreeTree C9NineThree.f174 (C9NineThree.data C9NineThree.f174)
    reqs3_174 tree3_174 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f174)))
    (start (C9NineThree.data C9NineThree.f174))=true := by decide +kernel
#print axioms reqs3_ok_174
#print axioms tree3_ok_174
def reqs3_175 : List ThreeReq := [((1,10),(13,16)),((2,11),(7,16)),((6,15),(9,12))]
def tree3_175 : ThreeRejectTree :=
  (.collision (1,10))
theorem reqs3_ok_175 : reqs3_175.all (threeReqValid C9NineThree.f175)=true := by decide +kernel
theorem tree3_ok_175 : checkThreeTree C9NineThree.f175 (C9NineThree.data C9NineThree.f175)
    reqs3_175 tree3_175 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f175)))
    (start (C9NineThree.data C9NineThree.f175))=true := by decide +kernel
#print axioms reqs3_ok_175
#print axioms tree3_ok_175
def reqs3_176 : List ThreeReq := [((2,11),(7,16)),((6,15),(9,12))]
def tree3_176 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.fork (.fork (.fork (.skip (.fork (.demand ((2,11),(7,16))) (.collision (3,4)))) (.collision (1,2))) (.collision (8,0))) (.collision (3,4)))) (.collision (3,4))) (.collision (1,2)))) (.collision (3,4))) (.collision (3,4))) (.collision (3,4))) (.collision (1,2)))) (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.fork (.skip (.fork (.skip (.fork (.demand ((2,11),(7,16))) (.collision (2,3)))) (.collision (1,2)))) (.collision (3,4)))) (.collision (0,1))) (.collision
  (0,1)))) (.collision (2,3))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1))))) (.collision (3,4)))) (.collision (1,2)))) (.collision (0,1))) (.collision (1,2))) (.collision (3,4)))) (.collision (3,4)))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_176 : reqs3_176.all (threeReqValid C9NineThree.f176)=true := by decide +kernel
theorem tree3_ok_176 : checkThreeTree C9NineThree.f176 (C9NineThree.data C9NineThree.f176)
    reqs3_176 tree3_176 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f176)))
    (start (C9NineThree.data C9NineThree.f176))=true := by decide +kernel
#print axioms reqs3_ok_176
#print axioms tree3_ok_176
def reqs3_177 : List ThreeReq := [((1,10),(13,16)),((2,11),(7,16)),((6,15),(9,12))]
def tree3_177 : ThreeRejectTree :=
  (.collision (1,2))
theorem reqs3_ok_177 : reqs3_177.all (threeReqValid C9NineThree.f177)=true := by decide +kernel
theorem tree3_ok_177 : checkThreeTree C9NineThree.f177 (C9NineThree.data C9NineThree.f177)
    reqs3_177 tree3_177 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f177)))
    (start (C9NineThree.data C9NineThree.f177))=true := by decide +kernel
#print axioms reqs3_ok_177
#print axioms tree3_ok_177
def reqs3_178 : List ThreeReq := [((1,10),(13,16)),((2,11),(7,16)),((6,15),(9,12))]
def tree3_178 : ThreeRejectTree :=
  (.skip (.fork (.fork (.skip (.fork (.skip (.fork (.demand ((1,10),(13,16))) (.collision (5,6)))) (.collision (4,5)))) (.collision (0,1))) (.collision (0,1))))
theorem reqs3_ok_178 : reqs3_178.all (threeReqValid C9NineThree.f178)=true := by decide +kernel
theorem tree3_ok_178 : checkThreeTree C9NineThree.f178 (C9NineThree.data C9NineThree.f178)
    reqs3_178 tree3_178 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f178)))
    (start (C9NineThree.data C9NineThree.f178))=true := by decide +kernel
#print axioms reqs3_ok_178
#print axioms tree3_ok_178
def reqs3_179 : List ThreeReq := [((1,10),(13,16)),((2,11),(7,16)),((6,15),(9,12))]
def tree3_179 : ThreeRejectTree :=
  (.skip (.fork (.fork (.skip (.fork (.skip (.fork (.demand ((1,10),(13,16))) (.collision (4,5)))) (.collision (4,5)))) (.collision (5,6))) (.collision (4,5))))
theorem reqs3_ok_179 : reqs3_179.all (threeReqValid C9NineThree.f179)=true := by decide +kernel
theorem tree3_ok_179 : checkThreeTree C9NineThree.f179 (C9NineThree.data C9NineThree.f179)
    reqs3_179 tree3_179 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f179)))
    (start (C9NineThree.data C9NineThree.f179))=true := by decide +kernel
#print axioms reqs3_ok_179
#print axioms tree3_ok_179
def reqs3_180 : List ThreeReq := [((1,10),(13,16)),((2,11),(6,15)),((6,15),(9,12))]
def tree3_180 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.fork (.demand ((1,10),(13,16))) (.collision (4,5))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_180 : reqs3_180.all (threeReqValid C9NineThree.f180)=true := by decide +kernel
theorem tree3_ok_180 : checkThreeTree C9NineThree.f180 (C9NineThree.data C9NineThree.f180)
    reqs3_180 tree3_180 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f180)))
    (start (C9NineThree.data C9NineThree.f180))=true := by decide +kernel
#print axioms reqs3_ok_180
#print axioms tree3_ok_180
def reqs3_181 : List ThreeReq := [((1,10),(13,16)),((2,11),(6,15)),((6,15),(9,12))]
def tree3_181 : ThreeRejectTree :=
  (.fork (.fork (.demand ((1,10),(13,16))) (.collision (4,5))) (.collision (1,2)))
theorem reqs3_ok_181 : reqs3_181.all (threeReqValid C9NineThree.f181)=true := by decide +kernel
theorem tree3_ok_181 : checkThreeTree C9NineThree.f181 (C9NineThree.data C9NineThree.f181)
    reqs3_181 tree3_181 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f181)))
    (start (C9NineThree.data C9NineThree.f181))=true := by decide +kernel
#print axioms reqs3_ok_181
#print axioms tree3_ok_181
def reqs3_182 : List ThreeReq := [((2,11),(7,16)),((6,15),(9,12))]
def tree3_182 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.demand ((2,11),(7,16))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_182 : reqs3_182.all (threeReqValid C9NineThree.f182)=true := by decide +kernel
theorem tree3_ok_182 : checkThreeTree C9NineThree.f182 (C9NineThree.data C9NineThree.f182)
    reqs3_182 tree3_182 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f182)))
    (start (C9NineThree.data C9NineThree.f182))=true := by decide +kernel
#print axioms reqs3_ok_182
#print axioms tree3_ok_182
def reqs3_183 : List ThreeReq := [((2,11),(7,16)),((6,15),(9,12))]
def tree3_183 : ThreeRejectTree :=
  (.collision (7,16))
theorem reqs3_ok_183 : reqs3_183.all (threeReqValid C9NineThree.f183)=true := by decide +kernel
theorem tree3_ok_183 : checkThreeTree C9NineThree.f183 (C9NineThree.data C9NineThree.f183)
    reqs3_183 tree3_183 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f183)))
    (start (C9NineThree.data C9NineThree.f183))=true := by decide +kernel
#print axioms reqs3_ok_183
#print axioms tree3_ok_183
def reqs3_184 : List ThreeReq := [((1,10),(13,16)),((2,11),(7,16)),((6,15),(9,12))]
def tree3_184 : ThreeRejectTree :=
  (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((1,10),(13,16))) (.collision (7,8))) (.collision (1,10)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))
theorem reqs3_ok_184 : reqs3_184.all (threeReqValid C9NineThree.f184)=true := by decide +kernel
theorem tree3_ok_184 : checkThreeTree C9NineThree.f184 (C9NineThree.data C9NineThree.f184)
    reqs3_184 tree3_184 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f184)))
    (start (C9NineThree.data C9NineThree.f184))=true := by decide +kernel
#print axioms reqs3_ok_184
#print axioms tree3_ok_184
def reqs3_185 : List ThreeReq := [((1,10),(13,16)),((2,11),(7,16)),((6,15),(9,12))]
def tree3_185 : ThreeRejectTree :=
  (.skip (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((2,11),(7,16))) (.collision (2,3)))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2)))) (.collision (0,1))) (.collision (0,1))))
theorem reqs3_ok_185 : reqs3_185.all (threeReqValid C9NineThree.f185)=true := by decide +kernel
theorem tree3_ok_185 : checkThreeTree C9NineThree.f185 (C9NineThree.data C9NineThree.f185)
    reqs3_185 tree3_185 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f185)))
    (start (C9NineThree.data C9NineThree.f185))=true := by decide +kernel
#print axioms reqs3_ok_185
#print axioms tree3_ok_185
def reqs3_186 : List ThreeReq := [((1,10),(13,16)),((2,11),(7,16)),((6,15),(9,12))]
def tree3_186 : ThreeRejectTree :=
  (.collision (5,6))
theorem reqs3_ok_186 : reqs3_186.all (threeReqValid C9NineThree.f186)=true := by decide +kernel
theorem tree3_ok_186 : checkThreeTree C9NineThree.f186 (C9NineThree.data C9NineThree.f186)
    reqs3_186 tree3_186 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f186)))
    (start (C9NineThree.data C9NineThree.f186))=true := by decide +kernel
#print axioms reqs3_ok_186
#print axioms tree3_ok_186
def reqs3_187 : List ThreeReq := [((1,10),(13,16)),((2,11),(7,16)),((6,15),(9,12))]
def tree3_187 : ThreeRejectTree :=
  (.skip (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((2,11),(7,16))) (.collision (4,5)))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (3,4)))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2))))
theorem reqs3_ok_187 : reqs3_187.all (threeReqValid C9NineThree.f187)=true := by decide +kernel
theorem tree3_ok_187 : checkThreeTree C9NineThree.f187 (C9NineThree.data C9NineThree.f187)
    reqs3_187 tree3_187 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f187)))
    (start (C9NineThree.data C9NineThree.f187))=true := by decide +kernel
#print axioms reqs3_ok_187
#print axioms tree3_ok_187
def threeShard12 : List C9NineThree.Frame := [C9NineThree.f166,C9NineThree.f167,C9NineThree.f168,C9NineThree.f169,C9NineThree.f170,C9NineThree.f171,C9NineThree.f172,C9NineThree.f173,C9NineThree.f174,C9NineThree.f175,C9NineThree.f176,C9NineThree.f177,C9NineThree.f178,C9NineThree.f179,C9NineThree.f180,C9NineThree.f181,C9NineThree.f182,C9NineThree.f183,C9NineThree.f184,C9NineThree.f185,C9NineThree.f186,C9NineThree.f187]
theorem certThreeShard12 (f : C9NineThree.Frame) (h : f∈threeShard12) :
    ∃ reqs c,reqs.all (threeReqValid f)=true ∧
      checkThreeTree f (C9NineThree.data f) reqs c
        (unorderedPairs (List.range (C9NineThree.P f))) (start (C9NineThree.data f))=true := by
  simp only [threeShard12,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst f; exact ⟨reqs3_166,tree3_166,reqs3_ok_166,tree3_ok_166⟩
  · subst f; exact ⟨reqs3_167,tree3_167,reqs3_ok_167,tree3_ok_167⟩
  · subst f; exact ⟨reqs3_168,tree3_168,reqs3_ok_168,tree3_ok_168⟩
  · subst f; exact ⟨reqs3_169,tree3_169,reqs3_ok_169,tree3_ok_169⟩
  · subst f; exact ⟨reqs3_170,tree3_170,reqs3_ok_170,tree3_ok_170⟩
  · subst f; exact ⟨reqs3_171,tree3_171,reqs3_ok_171,tree3_ok_171⟩
  · subst f; exact ⟨reqs3_172,tree3_172,reqs3_ok_172,tree3_ok_172⟩
  · subst f; exact ⟨reqs3_173,tree3_173,reqs3_ok_173,tree3_ok_173⟩
  · subst f; exact ⟨reqs3_174,tree3_174,reqs3_ok_174,tree3_ok_174⟩
  · subst f; exact ⟨reqs3_175,tree3_175,reqs3_ok_175,tree3_ok_175⟩
  · subst f; exact ⟨reqs3_176,tree3_176,reqs3_ok_176,tree3_ok_176⟩
  · subst f; exact ⟨reqs3_177,tree3_177,reqs3_ok_177,tree3_ok_177⟩
  · subst f; exact ⟨reqs3_178,tree3_178,reqs3_ok_178,tree3_ok_178⟩
  · subst f; exact ⟨reqs3_179,tree3_179,reqs3_ok_179,tree3_ok_179⟩
  · subst f; exact ⟨reqs3_180,tree3_180,reqs3_ok_180,tree3_ok_180⟩
  · subst f; exact ⟨reqs3_181,tree3_181,reqs3_ok_181,tree3_ok_181⟩
  · subst f; exact ⟨reqs3_182,tree3_182,reqs3_ok_182,tree3_ok_182⟩
  · subst f; exact ⟨reqs3_183,tree3_183,reqs3_ok_183,tree3_ok_183⟩
  · subst f; exact ⟨reqs3_184,tree3_184,reqs3_ok_184,tree3_ok_184⟩
  · subst f; exact ⟨reqs3_185,tree3_185,reqs3_ok_185,tree3_ok_185⟩
  · subst f; exact ⟨reqs3_186,tree3_186,reqs3_ok_186,tree3_ok_186⟩
  · subst f; exact ⟨reqs3_187,tree3_187,reqs3_ok_187,tree3_ok_187⟩
#print axioms certThreeShard12
end C9Collision
