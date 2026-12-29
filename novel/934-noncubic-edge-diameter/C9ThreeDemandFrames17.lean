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
def reqs3_252 : List ThreeReq := [((0,9),(5,14)),((2,11),(7,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_252 : ThreeRejectTree :=
  (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((2,11),(7,16))) (.collision (1,2)))) (.collision (2,3))) (.collision (0,1)))) (.collision (1,2))) (.collision (7,16))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))
theorem reqs3_ok_252 : reqs3_252.all (threeReqValid C9NineThree.f252)=true := by decide +kernel
theorem tree3_ok_252 : checkThreeTree C9NineThree.f252 (C9NineThree.data C9NineThree.f252)
    reqs3_252 tree3_252 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f252)))
    (start (C9NineThree.data C9NineThree.f252))=true := by decide +kernel
#print axioms reqs3_ok_252
#print axioms tree3_ok_252
def reqs3_253 : List ThreeReq := [((0,9),(5,14)),((2,11),(7,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_253 : ThreeRejectTree :=
  (.fork (.skip (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((8,17),(11,14))) (.skip (.skip (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.collision (0,1))) (.collision (3,4))) (.collision (0,1))))))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (1,2))) (.collision (3,4))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))
theorem reqs3_ok_253 : reqs3_253.all (threeReqValid C9NineThree.f253)=true := by decide +kernel
theorem tree3_ok_253 : checkThreeTree C9NineThree.f253 (C9NineThree.data C9NineThree.f253)
    reqs3_253 tree3_253 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f253)))
    (start (C9NineThree.data C9NineThree.f253))=true := by decide +kernel
#print axioms reqs3_ok_253
#print axioms tree3_ok_253
def reqs3_254 : List ThreeReq := [((0,9),(5,14)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_254 : ThreeRejectTree :=
  (.collision (2,3))
theorem reqs3_ok_254 : reqs3_254.all (threeReqValid C9NineThree.f254)=true := by decide +kernel
theorem tree3_ok_254 : checkThreeTree C9NineThree.f254 (C9NineThree.data C9NineThree.f254)
    reqs3_254 tree3_254 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f254)))
    (start (C9NineThree.data C9NineThree.f254))=true := by decide +kernel
#print axioms reqs3_ok_254
#print axioms tree3_ok_254
def reqs3_255 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_255 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3)))) (.collision (0,1)))))) (.collision (1,2)))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2))) (.collision (1,2)))
theorem reqs3_ok_255 : reqs3_255.all (threeReqValid C9NineThree.f255)=true := by decide +kernel
theorem tree3_ok_255 : checkThreeTree C9NineThree.f255 (C9NineThree.data C9NineThree.f255)
    reqs3_255 tree3_255 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f255)))
    (start (C9NineThree.data C9NineThree.f255))=true := by decide +kernel
#print axioms reqs3_ok_255
#print axioms tree3_ok_255
def reqs3_256 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_256 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (2,3)))) (.collision (3,4)))) (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2))))))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))
theorem reqs3_ok_256 : reqs3_256.all (threeReqValid C9NineThree.f256)=true := by decide +kernel
theorem tree3_ok_256 : checkThreeTree C9NineThree.f256 (C9NineThree.data C9NineThree.f256)
    reqs3_256 tree3_256 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f256)))
    (start (C9NineThree.data C9NineThree.f256))=true := by decide +kernel
#print axioms reqs3_ok_256
#print axioms tree3_ok_256
def reqs3_257 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_257 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.skip (.demand ((3,12),(7,16))))) (.skip (.skip (.demand ((3,12),(7,16))))))) (.collision (7,16))) (.collision (5,6)))) (.collision (2,3))) (.collision (1,2))) (.collision (2,3)))))
theorem reqs3_ok_257 : reqs3_257.all (threeReqValid C9NineThree.f257)=true := by decide +kernel
theorem tree3_ok_257 : checkThreeTree C9NineThree.f257 (C9NineThree.data C9NineThree.f257)
    reqs3_257 tree3_257 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f257)))
    (start (C9NineThree.data C9NineThree.f257))=true := by decide +kernel
#print axioms reqs3_ok_257
#print axioms tree3_ok_257
def reqs3_258 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_258 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.collision (2,3))))) (.collision (2,3))) (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (2,3)))) (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (2,3))) (.collision (1,2))))) (.collision (1,2))) (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2)))
  (.collision (1,2))) (.collision (1,2)))) (.collision (1,2)))) (.collision (1,2))) (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.collision (2,3))))) (.collision (2,3))) (.collision (0,1))) (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (2,3))) (.collision (0,1))))) (.collision (0,1))) (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2)))) (.collision (0,1)))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.skip (.demand ((3,12),(7,16)))))) (.collision (2,3)))
  (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (2,3)))) (.collision (0,1)))) (.collision (0,1))) (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1)))) (.collision (1,2))))) (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.demand ((8,17),(11,14))) (.collision (5,14))) (.collision (2,3))))) (.collision (2,3))) (.collision (5,14))) (.collision (2,3))) (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.demand ((8,17),(11,14))) (.collision (0,1))) (.collision
  (2,3))))) (.collision (2,3))) (.collision (0,1))) (.collision (2,3))))))) (.collision (2,3))) (.collision (0,1))) (.collision (1,2)))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))))))) (.fork (.demand ((0,9),(5,14))) (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (2,3))))) (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))))) (.fork (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2))))) (.collision (1,2))))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))))))))) (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.collision (0,1))) (.collision (1,2)))))) (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.fork (.fork
  (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.collision (2,3))))) (.collision (2,3))) (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (2,3)))) (.collision (7,16)))) (.collision (1,2))) (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2))))) (.collision (1,2)))) (.collision (1,2))) (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.collision (2,3))))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.fork (.skip (.skip (.fork (.fork (.skip
  (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2))) (.collision (0,1))))) (.collision (0,1)))) (.collision (0,1)))) (.collision (7,8))) (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((3,12),(7,16))) (.collision (2,3))))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))))))) (.fork (.demand ((0,9),(5,14))) (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (2,3))))) (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))))) (.collision (7,16)))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))))))))) (.skip (.fork (.fork
  (.demand ((0,9),(5,14))) (.collision (0,1))) (.collision (1,2))))))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (2,3)))) (.collision (2,3))) (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (2,3)))) (.collision (6,15)))) (.collision (0,1))) (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))) (.collision (0,1)))) (.collision (1,2))) (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision
  (2,3))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (2,3)))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))))) (.collision (0,1)))) (.fork (.demand ((0,9),(5,14))) (.collision (3,4))))) (.skip (.fork
  (.fork (.demand ((0,9),(5,14))) (.collision (0,1))) (.collision (0,1)))))))) (.collision (5,14)))) (.collision (2,3))) (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.collision (1,2))) (.fork (.demand ((0,9),(5,14))) (.collision (1,2))))) (.collision (0,1)))))))))) (.skip (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.skip (.skip (.fork (.demand ((0,9),(5,14))) (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (2,3))) (.collision (0,1))))))))) (.collision (0,1))))))))))) (.fork (.fork (.fork (.skip (.fork
  (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (2,3))) (.collision (0,1))) (.collision (1,2)))) (.collision (0,1))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1))) (.collision (2,11))) (.collision (1,2)))) (.fork (.demand ((0,9),(5,14))) (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2))))) (.collision (0,1))) (.collision (1,2)))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2))))))))) (.collision (1,2)))) (.collision (7,8))) (.skip (.skip (.fork (.skip
  (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (2,3))) (.collision (0,1))) (.collision (1,2)))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (6,7))) (.collision (0,1)))) (.fork (.demand ((0,9),(5,14))) (.collision (3,4))))) (.collision (0,1)))))) (.collision (2,11)))) (.collision (2,3))) (.collision (1,2))) (.collision (8,0))))) (.collision (2,11)))) (.collision (2,11))) (.collision (2,3))) (.collision (1,2))) (.collision (2,11))) (.collision (2,3)))
theorem reqs3_ok_258 : reqs3_258.all (threeReqValid C9NineThree.f258)=true := by decide +kernel
theorem tree3_ok_258 : checkThreeTree C9NineThree.f258 (C9NineThree.data C9NineThree.f258)
    reqs3_258 tree3_258 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f258)))
    (start (C9NineThree.data C9NineThree.f258))=true := by decide +kernel
#print axioms reqs3_ok_258
#print axioms tree3_ok_258
def reqs3_259 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((6,15),(9,12))]
def tree3_259 : ThreeRejectTree :=
  (.collision (5,14))
theorem reqs3_ok_259 : reqs3_259.all (threeReqValid C9NineThree.f259)=true := by decide +kernel
theorem tree3_ok_259 : checkThreeTree C9NineThree.f259 (C9NineThree.data C9NineThree.f259)
    reqs3_259 tree3_259 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f259)))
    (start (C9NineThree.data C9NineThree.f259))=true := by decide +kernel
#print axioms reqs3_ok_259
#print axioms tree3_ok_259
def reqs3_260 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_260 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.skip (.skip (.demand ((8,17),(11,14))))))) (.collision (0,1))) (.collision (6,7))) (.collision (5,6)))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1)))))) (.collision (2,11))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2))) (.collision (1,2)))
theorem reqs3_ok_260 : reqs3_260.all (threeReqValid C9NineThree.f260)=true := by decide +kernel
theorem tree3_ok_260 : checkThreeTree C9NineThree.f260 (C9NineThree.data C9NineThree.f260)
    reqs3_260 tree3_260 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f260)))
    (start (C9NineThree.data C9NineThree.f260))=true := by decide +kernel
#print axioms reqs3_ok_260
#print axioms tree3_ok_260
def reqs3_261 : List ThreeReq := [((0,9),(5,14)),((2,11),(7,16)),((6,15),(9,12))]
def tree3_261 : ThreeRejectTree :=
  (.fork (.skip (.fork (.fork (.skip (.skip (.fork (.fork (.demand ((2,11),(7,16))) (.collision (2,3))) (.collision (1,2))))) (.collision (0,1))) (.collision (0,1)))) (.collision (1,2)))
theorem reqs3_ok_261 : reqs3_261.all (threeReqValid C9NineThree.f261)=true := by decide +kernel
theorem tree3_ok_261 : checkThreeTree C9NineThree.f261 (C9NineThree.data C9NineThree.f261)
    reqs3_261 tree3_261 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f261)))
    (start (C9NineThree.data C9NineThree.f261))=true := by decide +kernel
#print axioms reqs3_ok_261
#print axioms tree3_ok_261
def reqs3_262 : List ThreeReq := [((0,9),(5,14)),((2,11),(7,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_262 : ThreeRejectTree :=
  (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (3,4)))) (.collision (3,4)))) (.collision (2,3))) (.collision (1,2))) (.collision (1,2)))) (.collision (2,3))) (.collision (2,3)))
theorem reqs3_ok_262 : reqs3_262.all (threeReqValid C9NineThree.f262)=true := by decide +kernel
theorem tree3_ok_262 : checkThreeTree C9NineThree.f262 (C9NineThree.data C9NineThree.f262)
    reqs3_262 tree3_262 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f262)))
    (start (C9NineThree.data C9NineThree.f262))=true := by decide +kernel
#print axioms reqs3_ok_262
#print axioms tree3_ok_262
def reqs3_263 : List ThreeReq := [((0,9),(5,14)),((2,11),(7,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_263 : ThreeRejectTree :=
  (.collision (5,6))
theorem reqs3_ok_263 : reqs3_263.all (threeReqValid C9NineThree.f263)=true := by decide +kernel
theorem tree3_ok_263 : checkThreeTree C9NineThree.f263 (C9NineThree.data C9NineThree.f263)
    reqs3_263 tree3_263 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f263)))
    (start (C9NineThree.data C9NineThree.f263))=true := by decide +kernel
#print axioms reqs3_ok_263
#print axioms tree3_ok_263
def reqs3_264 : List ThreeReq := [((0,9),(5,14)),((2,11),(7,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_264 : ThreeRejectTree :=
  (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((2,11),(7,16))) (.collision (2,3))) (.collision (3,4))) (.collision (3,4)))) (.collision (3,4))) (.collision (3,4))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))))))
theorem reqs3_ok_264 : reqs3_264.all (threeReqValid C9NineThree.f264)=true := by decide +kernel
theorem tree3_ok_264 : checkThreeTree C9NineThree.f264 (C9NineThree.data C9NineThree.f264)
    reqs3_264 tree3_264 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f264)))
    (start (C9NineThree.data C9NineThree.f264))=true := by decide +kernel
#print axioms reqs3_ok_264
#print axioms tree3_ok_264
def reqs3_265 : List ThreeReq := [((0,9),(5,14)),((2,11),(7,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_265 : ThreeRejectTree :=
  (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.demand ((6,15),(9,12))) (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(7,16))) (.fork (.fork (.fork (.fork (.skip (.skip (.skip (.fork (.demand ((8,17),(11,14))) (.collision (0,9)))))) (.collision (2,3))) (.fork (.skip (.skip (.skip (.fork (.demand ((8,17),(11,14))) (.collision (0,1)))))) (.collision (2,3)))) (.collision (2,3))) (.fork (.fork (.fork (.skip (.skip (.skip (.skip (.fork (.fork (.skip (.leaf (.localFail 5)))
  (.collision (0,1))) (.collision (0,1))))))) (.collision (2,3))) (.collision (0,1))) (.collision (2,3))))) (.collision (0,1)))) (.collision (2,3))) (.collision (0,1))) (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(7,16))) (.collision (0,1))) (.collision (0,1)))) (.collision (2,3))) (.collision (0,1))))) (.collision (0,1))) (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(7,16))) (.collision (2,3))) (.collision (0,1)))) (.collision (1,2))) (.collision (0,1))) (.skip (.fork (.skip (.fork (.fork (.demand ((2,11),(7,16))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))))) (.collision (0,1)))) (.collision (0,1))))))) (.fork (.demand ((0,9),(5,14))) (.collision (3,4)))) (.fork (.skip (.demand ((0,9),(5,14)))) (.collision (2,3)))) (.fork
  (.fork (.fork (.demand ((0,9),(5,14))) (.collision (0,1))) (.collision (0,9))) (.collision (0,1))))) (.skip (.fork (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.demand ((6,15),(9,12))) (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(7,16))) (.collision (2,3))) (.collision (0,1)))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(7,16))) (.collision (2,3))) (.collision (0,1)))) (.collision (1,2))) (.collision (0,1))))) (.collision (0,1)))) (.collision (0,1))))))) (.fork (.demand ((0,9),(5,14))) (.collision (3,4)))) (.fork (.skip (.demand ((0,9),(5,14)))) (.collision (2,3)))) (.fork
  (.fork (.fork (.demand ((0,9),(5,14))) (.collision (0,1))) (.collision (3,4))) (.collision (0,1)))))) (.skip (.skip (.fork (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.fork (.demand ((0,9),(5,14))) (.collision (3,4)))) (.fork (.skip (.demand ((0,9),(5,14)))) (.collision (2,3)))) (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))))) (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.collision (3,4))) (.collision (3,4))) (.collision (2,3))) (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.collision (0,1))) (.collision (2,3))) (.collision (0,1))))))))) (.collision (2,3))) (.skip (.skip (.skip (.skip (.skip (.skip (.fork
  (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.fork (.demand ((0,9),(5,14))) (.collision (2,3)))) (.collision (0,1))) (.collision (0,1)))))))))) (.collision (0,9))) (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.demand ((6,15),(9,12))) (.collision (0,9)))) (.collision (3,12))) (.collision (0,9))) (.collision (8,0)))) (.collision (7,8))) (.skip (.skip (.fork (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (3,4))) (.collision (8,0))) (.collision (0,1)))))) (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.collision (3,4))) (.collision (3,4)))
  (.collision (2,3))) (.collision (8,0)))))))) (.collision (2,3))) (.collision (8,0))) (.collision (8,0))))) (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(7,16))) (.collision (2,3))) (.collision (1,2)))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.demand ((2,11),(7,16))) (.collision (2,3))) (.collision (0,1)))) (.collision (1,2)))) (.fork (.fork (.skip (.fork (.fork (.demand ((2,11),(7,16))) (.collision (1,2))) (.collision (1,2)))) (.collision (2,3))) (.collision (0,1))))) (.collision (0,1))) (.collision (2,3))) (.collision (1,2)))
  (.collision (0,9))) (.collision (0,9))))) (.collision (3,12))) (.collision (2,3))) (.collision (0,9)))) (.collision (7,16))) (.collision (3,4))) (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3)))))))) (.collision (2,3))) (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.collision (0,1))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1)))))))))) (.collision (0,9)))))) (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.demand ((0,9),(5,14)))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3)))) (.collision (3,12)))
  (.skip (.skip (.fork (.fork (.fork (.skip (.demand ((0,9),(5,14)))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3)))))) (.collision (2,3)))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))))))) (.collision (3,4))) (.collision (2,3))) (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.collision (1,2))) (.collision (2,3))) (.collision (0,1))))) (.collision (3,12))) (.collision (6,15))) (.collision (2,3)))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))))))))))) (.collision (2,3)))
theorem reqs3_ok_265 : reqs3_265.all (threeReqValid C9NineThree.f265)=true := by decide +kernel
theorem tree3_ok_265 : checkThreeTree C9NineThree.f265 (C9NineThree.data C9NineThree.f265)
    reqs3_265 tree3_265 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f265)))
    (start (C9NineThree.data C9NineThree.f265))=true := by decide +kernel
#print axioms reqs3_ok_265
#print axioms tree3_ok_265
def reqs3_266 : List ThreeReq := [((0,9),(5,14)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_266 : ThreeRejectTree :=
  (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.demand ((0,9),(5,14))) (.collision (3,12)))) (.collision (5,6)))) (.collision (2,3))) (.skip (.skip (.skip (.skip (.fork (.demand ((0,9),(5,14))) (.collision (0,1)))))))) (.collision (0,9))) (.collision (3,4))) (.collision (7,8))) (.collision (5,6))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))))) (.collision (2,3)))
theorem reqs3_ok_266 : reqs3_266.all (threeReqValid C9NineThree.f266)=true := by decide +kernel
theorem tree3_ok_266 : checkThreeTree C9NineThree.f266 (C9NineThree.data C9NineThree.f266)
    reqs3_266 tree3_266 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f266)))
    (start (C9NineThree.data C9NineThree.f266))=true := by decide +kernel
#print axioms reqs3_ok_266
#print axioms tree3_ok_266
def reqs3_267 : List ThreeReq := [((0,9),(5,14)),((2,11),(7,16)),((6,15),(9,12))]
def tree3_267 : ThreeRejectTree :=
  (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.collision (8,0))) (.collision (7,8))) (.skip (.fork (.demand ((0,9),(5,14))) (.collision (0,1)))))) (.collision (2,3))) (.skip (.skip (.skip (.skip (.fork (.demand ((0,9),(5,14))) (.collision (0,1)))))))) (.collision (8,0))))) (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.collision (0,1))) (.collision (5,6))) (.collision (3,4)))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1)))))) (.collision (3,4))) (.collision (1,2))) (.collision (1,2)))) (.collision (2,3))) (.collision (2,3)))
theorem reqs3_ok_267 : reqs3_267.all (threeReqValid C9NineThree.f267)=true := by decide +kernel
theorem tree3_ok_267 : checkThreeTree C9NineThree.f267 (C9NineThree.data C9NineThree.f267)
    reqs3_267 tree3_267 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f267)))
    (start (C9NineThree.data C9NineThree.f267))=true := by decide +kernel
#print axioms reqs3_ok_267
#print axioms tree3_ok_267
def reqs3_268 : List ThreeReq := [((0,9),(5,14)),((2,11),(7,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_268 : ThreeRejectTree :=
  (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (0,1))) (.collision (7,8))) (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1))))) (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (0,1))) (.collision (5,6))) (.collision (2,3)))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1)))))) (.collision (3,4))) (.collision (1,2))) (.collision (0,1)))) (.collision (6,7))) (.collision (2,3)))
theorem reqs3_ok_268 : reqs3_268.all (threeReqValid C9NineThree.f268)=true := by decide +kernel
theorem tree3_ok_268 : checkThreeTree C9NineThree.f268 (C9NineThree.data C9NineThree.f268)
    reqs3_268 tree3_268 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f268)))
    (start (C9NineThree.data C9NineThree.f268))=true := by decide +kernel
#print axioms reqs3_ok_268
#print axioms tree3_ok_268
def reqs3_269 : List ThreeReq := [((1,10),(13,16)),((2,11),(7,16)),((6,15),(9,12))]
def tree3_269 : ThreeRejectTree :=
  (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (0,1))) (.collision (0,1))) (.collision (0,9)))) (.collision (3,4))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))
theorem reqs3_ok_269 : reqs3_269.all (threeReqValid C9NineThree.f269)=true := by decide +kernel
theorem tree3_ok_269 : checkThreeTree C9NineThree.f269 (C9NineThree.data C9NineThree.f269)
    reqs3_269 tree3_269 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f269)))
    (start (C9NineThree.data C9NineThree.f269))=true := by decide +kernel
#print axioms reqs3_ok_269
#print axioms tree3_ok_269
def reqs3_270 : List ThreeReq := [((1,10),(13,16)),((2,11),(7,16)),((6,15),(9,12))]
def tree3_270 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2))))) (.collision (1,2))) (.collision (7,8))) (.collision (6,7))))) (.collision (1,2))) (.collision (0,1))) (.collision (3,4))) (.collision (0,1)))
theorem reqs3_ok_270 : reqs3_270.all (threeReqValid C9NineThree.f270)=true := by decide +kernel
theorem tree3_ok_270 : checkThreeTree C9NineThree.f270 (C9NineThree.data C9NineThree.f270)
    reqs3_270 tree3_270 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f270)))
    (start (C9NineThree.data C9NineThree.f270))=true := by decide +kernel
#print axioms reqs3_ok_270
#print axioms tree3_ok_270
def reqs3_271 : List ThreeReq := [((1,10),(13,16)),((6,15),(9,12))]
def tree3_271 : ThreeRejectTree :=
  (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (8,0))) (.collision (8,0))) (.collision (3,4))) (.collision (2,3))) (.collision (0,1))) (.collision (7,8))) (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (0,1))) (.collision (3,4))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1))))) (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (3,4))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (0,1)))))))) (.collision (0,1))) (.collision (2,3))) (.collision (7,8))) (.collision (0,9)))) (.collision
  (3,4))) (.collision (2,3))) (.collision (0,1)))) (.collision (0,1)))
theorem reqs3_ok_271 : reqs3_271.all (threeReqValid C9NineThree.f271)=true := by decide +kernel
theorem tree3_ok_271 : checkThreeTree C9NineThree.f271 (C9NineThree.data C9NineThree.f271)
    reqs3_271 tree3_271 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f271)))
    (start (C9NineThree.data C9NineThree.f271))=true := by decide +kernel
#print axioms reqs3_ok_271
#print axioms tree3_ok_271
def reqs3_272 : List ThreeReq := [((1,10),(13,16)),((6,15),(9,12))]
def tree3_272 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((1,10),(13,16))) (.collision (7,8))) (.collision (7,8))) (.collision (6,7))) (.collision (4,5))) (.collision (2,3)))) (.collision (7,16)))) (.collision (7,8))) (.collision (5,6))))) (.skip (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((1,10),(13,16))) (.collision (0,1))) (.collision (3,4))) (.collision (1,2))) (.collision (2,3))) (.collision (1,2)))) (.collision (0,1))))))))) (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((1,10),(13,16))) (.collision (0,1))) (.collision (0,1))) (.collision
  (0,1))) (.collision (3,4))) (.collision (0,1)))) (.collision (0,1)))))))))) (.collision (3,4))) (.collision (3,4)))
theorem reqs3_ok_272 : reqs3_272.all (threeReqValid C9NineThree.f272)=true := by decide +kernel
theorem tree3_ok_272 : checkThreeTree C9NineThree.f272 (C9NineThree.data C9NineThree.f272)
    reqs3_272 tree3_272 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f272)))
    (start (C9NineThree.data C9NineThree.f272))=true := by decide +kernel
#print axioms reqs3_ok_272
#print axioms tree3_ok_272
def reqs3_273 : List ThreeReq := [((0,9),(5,14)),((1,10),(13,16)),((2,11),(7,16)),((6,15),(9,12))]
def tree3_273 : ThreeRejectTree :=
  (.collision (1,10))
theorem reqs3_ok_273 : reqs3_273.all (threeReqValid C9NineThree.f273)=true := by decide +kernel
theorem tree3_ok_273 : checkThreeTree C9NineThree.f273 (C9NineThree.data C9NineThree.f273)
    reqs3_273 tree3_273 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f273)))
    (start (C9NineThree.data C9NineThree.f273))=true := by decide +kernel
#print axioms reqs3_ok_273
#print axioms tree3_ok_273
def threeShard17 : List C9NineThree.Frame := [C9NineThree.f252,C9NineThree.f253,C9NineThree.f254,C9NineThree.f255,C9NineThree.f256,C9NineThree.f257,C9NineThree.f258,C9NineThree.f259,C9NineThree.f260,C9NineThree.f261,C9NineThree.f262,C9NineThree.f263,C9NineThree.f264,C9NineThree.f265,C9NineThree.f266,C9NineThree.f267,C9NineThree.f268,C9NineThree.f269,C9NineThree.f270,C9NineThree.f271,C9NineThree.f272,C9NineThree.f273]
theorem certThreeShard17 (f : C9NineThree.Frame) (h : f∈threeShard17) :
    ∃ reqs c,reqs.all (threeReqValid f)=true ∧
      checkThreeTree f (C9NineThree.data f) reqs c
        (unorderedPairs (List.range (C9NineThree.P f))) (start (C9NineThree.data f))=true := by
  simp only [threeShard17,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst f; exact ⟨reqs3_252,tree3_252,reqs3_ok_252,tree3_ok_252⟩
  · subst f; exact ⟨reqs3_253,tree3_253,reqs3_ok_253,tree3_ok_253⟩
  · subst f; exact ⟨reqs3_254,tree3_254,reqs3_ok_254,tree3_ok_254⟩
  · subst f; exact ⟨reqs3_255,tree3_255,reqs3_ok_255,tree3_ok_255⟩
  · subst f; exact ⟨reqs3_256,tree3_256,reqs3_ok_256,tree3_ok_256⟩
  · subst f; exact ⟨reqs3_257,tree3_257,reqs3_ok_257,tree3_ok_257⟩
  · subst f; exact ⟨reqs3_258,tree3_258,reqs3_ok_258,tree3_ok_258⟩
  · subst f; exact ⟨reqs3_259,tree3_259,reqs3_ok_259,tree3_ok_259⟩
  · subst f; exact ⟨reqs3_260,tree3_260,reqs3_ok_260,tree3_ok_260⟩
  · subst f; exact ⟨reqs3_261,tree3_261,reqs3_ok_261,tree3_ok_261⟩
  · subst f; exact ⟨reqs3_262,tree3_262,reqs3_ok_262,tree3_ok_262⟩
  · subst f; exact ⟨reqs3_263,tree3_263,reqs3_ok_263,tree3_ok_263⟩
  · subst f; exact ⟨reqs3_264,tree3_264,reqs3_ok_264,tree3_ok_264⟩
  · subst f; exact ⟨reqs3_265,tree3_265,reqs3_ok_265,tree3_ok_265⟩
  · subst f; exact ⟨reqs3_266,tree3_266,reqs3_ok_266,tree3_ok_266⟩
  · subst f; exact ⟨reqs3_267,tree3_267,reqs3_ok_267,tree3_ok_267⟩
  · subst f; exact ⟨reqs3_268,tree3_268,reqs3_ok_268,tree3_ok_268⟩
  · subst f; exact ⟨reqs3_269,tree3_269,reqs3_ok_269,tree3_ok_269⟩
  · subst f; exact ⟨reqs3_270,tree3_270,reqs3_ok_270,tree3_ok_270⟩
  · subst f; exact ⟨reqs3_271,tree3_271,reqs3_ok_271,tree3_ok_271⟩
  · subst f; exact ⟨reqs3_272,tree3_272,reqs3_ok_272,tree3_ok_272⟩
  · subst f; exact ⟨reqs3_273,tree3_273,reqs3_ok_273,tree3_ok_273⟩
#print axioms certThreeShard17
end C9Collision
