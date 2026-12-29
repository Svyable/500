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
def reqs3_318 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((4,13),(10,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_318 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))))))) (.collision (0,1))) (.skip (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))))))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_318 : reqs3_318.all (threeReqValid C9NineThree.f318)=true := by decide +kernel
theorem tree3_ok_318 : checkThreeTree C9NineThree.f318 (C9NineThree.data C9NineThree.f318)
    reqs3_318 tree3_318 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f318)))
    (start (C9NineThree.data C9NineThree.f318))=true := by decide +kernel
#print axioms reqs3_ok_318
#print axioms tree3_ok_318
def reqs3_319 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((4,13),(10,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_319 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (3,4))) (.collision (5,6))) (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.demand ((4,13),(10,16))) (.collision (6,7))) (.collision (3,4))) (.collision (2,3))) (.collision (2,3))))))))))) (.collision (6,7)))) (.collision (5,6))) (.collision (1,10))) (.collision (1,2))) (.collision (0,1)))))
theorem reqs3_ok_319 : reqs3_319.all (threeReqValid C9NineThree.f319)=true := by decide +kernel
theorem tree3_ok_319 : checkThreeTree C9NineThree.f319 (C9NineThree.data C9NineThree.f319)
    reqs3_319 tree3_319 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f319)))
    (start (C9NineThree.data C9NineThree.f319))=true := by decide +kernel
#print axioms reqs3_ok_319
#print axioms tree3_ok_319
def reqs3_320 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_320 : ThreeRejectTree :=
  (.collision (7,16))
theorem reqs3_ok_320 : reqs3_320.all (threeReqValid C9NineThree.f320)=true := by decide +kernel
theorem tree3_ok_320 : checkThreeTree C9NineThree.f320 (C9NineThree.data C9NineThree.f320)
    reqs3_320 tree3_320 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f320)))
    (start (C9NineThree.data C9NineThree.f320))=true := by decide +kernel
#print axioms reqs3_ok_320
#print axioms tree3_ok_320
def reqs3_321 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((4,13),(10,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_321 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.collision (10,16))))) (.skip (.fork (.demand ((6,15),(9,12))) (.collision (3,4))))) (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.collision (0,1))))) (.skip (.fork (.demand ((6,15),(9,12))) (.collision (3,4)))))) (.collision (1,2))) (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.skip (.fork (.demand ((6,15),(9,12))) (.collision
  (1,2))))) (.collision (1,2))) (.collision (1,2))))) (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.collision (1,2))))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((3,12),(7,16))) (.collision (0,1))))) (.skip (.skip (.fork (.demand ((3,12),(7,16))) (.collision (0,1)))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((3,12),(7,16))) (.collision (0,1))))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1)))
  (.collision (0,1))))) (.collision (0,1))))))) (.fork (.demand ((0,9),(5,14))) (.skip (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.collision (10,16)))))) (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.collision (0,1))))))) (.collision (1,2))) (.fork (.fork (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2))))) (.collision (1,2))) (.collision (1,2))))) (.collision (1,2))) (.collision (1,2))))))))) (.skip (.fork (.skip (.demand ((0,9),(5,14)))) (.collision (1,2)))))) (.collision (7,16))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork
  (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.collision (6,7))))) (.skip (.skip (.demand ((6,15),(9,12)))))) (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.collision (0,1))))) (.skip (.skip (.demand ((6,15),(9,12))))))) (.collision (1,2))) (.collision (6,15)))) (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (2,3)))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.fork (.demand ((0,9),(5,14))) (.skip (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (3,4))))) (.skip (.skip (.fork
  (.demand ((6,15),(9,12))) (.collision (3,4)))))) (.collision (1,2))) (.collision (3,4)))) (.collision (1,2))) (.collision (1,2))))))))) (.skip (.fork (.skip (.demand ((0,9),(5,14)))) (.collision (1,2)))))))) (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.collision (0,1))))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1))) (.collision (5,14)))) (.collision (2,3))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.skip (.demand ((0,9),(5,14)))))) (.skip (.fork (.skip (.demand ((0,9),(5,14)))) (.collision (1,2)))))))))) (.collision (3,12))) (.skip (.skip (.skip (.skip (.skip
  (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.collision (1,2))) (.collision (2,3)))) (.collision (0,1)))))))))) (.collision (0,1))) (.collision (1,10))))) (.collision (1,10))) (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.collision (1,2))))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork
  (.fork (.skip (.skip (.fork (.demand ((3,12),(7,16))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))))) (.collision (0,1)))) (.collision (1,2)))) (.collision (1,10))) (.collision (6,15))) (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.collision (3,4))) (.collision (0,1)))) (.collision (1,2)))))))) (.collision (2,3))) (.collision (1,2))) (.collision (0,1)))))))) (.collision (1,10))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_321 : reqs3_321.all (threeReqValid C9NineThree.f321)=true := by decide +kernel
theorem tree3_ok_321 : checkThreeTree C9NineThree.f321 (C9NineThree.data C9NineThree.f321)
    reqs3_321 tree3_321 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f321)))
    (start (C9NineThree.data C9NineThree.f321))=true := by decide +kernel
#print axioms reqs3_ok_321
#print axioms tree3_ok_321
def reqs3_322 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((4,13),(10,16)),((6,15),(9,12))]
def tree3_322 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.collision (0,1))) (.collision (7,8))) (.skip (.fork (.demand ((0,9),(5,14))) (.collision (0,1)))))) (.collision (3,12))) (.collision (1,2))) (.collision (0,1)))))) (.skip (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((0,9),(5,14))) (.collision (0,1))) (.collision (6,7))) (.collision (4,5)))) (.collision (2,3))) (.collision (1,2))) (.collision (0,1))))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_322 : reqs3_322.all (threeReqValid C9NineThree.f322)=true := by decide +kernel
theorem tree3_ok_322 : checkThreeTree C9NineThree.f322 (C9NineThree.data C9NineThree.f322)
    reqs3_322 tree3_322 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f322)))
    (start (C9NineThree.data C9NineThree.f322))=true := by decide +kernel
#print axioms reqs3_ok_322
#print axioms tree3_ok_322
def reqs3_323 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((4,13),(10,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_323 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (7,8))) (.collision (6,7))) (.collision (0,1))) (.collision (6,7))) (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (5,6))) (.collision (5,6))) (.collision (0,1)))))) (.collision (8,0))) (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (0,1)))))))) (.collision (0,1))))) (.collision (5,6))) (.collision (6,7))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))))
theorem reqs3_ok_323 : reqs3_323.all (threeReqValid C9NineThree.f323)=true := by decide +kernel
theorem tree3_ok_323 : checkThreeTree C9NineThree.f323 (C9NineThree.data C9NineThree.f323)
    reqs3_323 tree3_323 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f323)))
    (start (C9NineThree.data C9NineThree.f323))=true := by decide +kernel
#print axioms reqs3_ok_323
#print axioms tree3_ok_323
def reqs3_324 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((4,13),(10,16)),((8,17),(11,14))]
def tree3_324 : ThreeRejectTree :=
  (.collision (2,3))
theorem reqs3_ok_324 : reqs3_324.all (threeReqValid C9NineThree.f324)=true := by decide +kernel
theorem tree3_ok_324 : checkThreeTree C9NineThree.f324 (C9NineThree.data C9NineThree.f324)
    reqs3_324 tree3_324 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f324)))
    (start (C9NineThree.data C9NineThree.f324))=true := by decide +kernel
#print axioms reqs3_ok_324
#print axioms tree3_ok_324
def reqs3_325 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((4,13),(10,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_325 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.collision (0,1))) (.collision (2,3))) (.collision (2,3)))) (.collision (0,1))))) (.collision (1,2))))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1)))
theorem reqs3_ok_325 : reqs3_325.all (threeReqValid C9NineThree.f325)=true := by decide +kernel
theorem tree3_ok_325 : checkThreeTree C9NineThree.f325 (C9NineThree.data C9NineThree.f325)
    reqs3_325 tree3_325 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f325)))
    (start (C9NineThree.data C9NineThree.f325))=true := by decide +kernel
#print axioms reqs3_ok_325
#print axioms tree3_ok_325
def reqs3_326 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((4,13),(10,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_326 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.collision (2,3))) (.collision (5,6))) (.collision (3,4)))) (.collision (5,6))) (.collision (5,6)))) (.collision (2,3))) (.collision (1,2))) (.collision (2,3)))))
theorem reqs3_ok_326 : reqs3_326.all (threeReqValid C9NineThree.f326)=true := by decide +kernel
theorem tree3_ok_326 : checkThreeTree C9NineThree.f326 (C9NineThree.data C9NineThree.f326)
    reqs3_326 tree3_326 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f326)))
    (start (C9NineThree.data C9NineThree.f326))=true := by decide +kernel
#print axioms reqs3_ok_326
#print axioms tree3_ok_326
def reqs3_327 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_327 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (2,3)))) (.collision (19,16)))) (.skip (.fork (.skip (.fork (.demand ((3,12),(7,16))) (.collision (1,2)))) (.collision (0,1))))))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))
theorem reqs3_ok_327 : reqs3_327.all (threeReqValid C9NineThree.f327)=true := by decide +kernel
theorem tree3_ok_327 : checkThreeTree C9NineThree.f327 (C9NineThree.data C9NineThree.f327)
    reqs3_327 tree3_327 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f327)))
    (start (C9NineThree.data C9NineThree.f327))=true := by decide +kernel
#print axioms reqs3_ok_327
#print axioms tree3_ok_327
def reqs3_328 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((4,13),(10,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_328 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.collision (2,3))))) (.collision (2,3))) (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.collision (0,1))))) (.collision (2,3))))) (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (2,3))) (.collision (1,2))))) (.collision (0,1))) (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12)))
  (.collision (2,3)))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2))) (.collision (0,1)))) (.collision (1,2))) (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.collision (0,1))))) (.collision (2,3))) (.collision (0,1)))) (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (2,3))) (.collision (0,1))))) (.collision (0,1))) (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (2,3)))) (.collision (0,1))) (.collision (0,1)))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12)))
  (.skip (.demand ((3,12),(7,16)))))) (.collision (2,3))) (.collision (0,1)))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))))) (.collision (11,14)))) (.fork (.demand ((0,9),(5,14))) (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (2,3))))) (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (2,3))))))) (.skip (.fork (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2))))) (.collision (1,2))))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2))))))))) (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.collision (0,1))) (.collision (0,1)))))) (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.fork (.fork (.fork
  (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.fork (.demand ((3,12),(7,16))) (.collision (2,3))))) (.collision (2,3))) (.collision (0,1)))) (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2)))) (.collision (2,3))) (.collision (0,1))))) (.collision (0,1))) (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (2,3)))) (.collision (1,2))) (.collision (0,1)))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (11,14)))) (.fork (.demand ((0,9),(5,14))) (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (2,3)))))
  (.collision (0,1)))) (.skip (.fork (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (1,2))))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))))))) (.collision (0,1))))) (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (2,3)))) (.collision (2,3))) (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (2,3)))) (.collision (2,3))))) (.collision (6,15))) (.collision (0,1))) (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (2,3)))) (.collision (1,2))) (.collision (1,2))))) (.collision (0,1)))) (.collision (1,2))) (.fork
  (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (2,3)))) (.collision (2,3))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (2,3)))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1)))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (2,3)))) (.collision (2,3))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))))) (.collision (5,6)))) (.fork (.demand ((0,9),(5,14))) (.collision (3,4))))) (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.collision (0,1))) (.collision
  (0,1)))))))) (.collision (5,14)))) (.collision (2,3))) (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.collision (0,1))) (.fork (.demand ((0,9),(5,14))) (.collision (0,1))))) (.collision (0,1)))))))))) (.collision (0,9))) (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (2,11)))) (.collision (2,3))) (.collision (0,1)))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (2,11)))) (.fork (.demand ((0,9),(5,14))) (.skip
  (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.skip (.fork (.demand ((6,15),(9,12))) (.collision (2,3))))) (.collision (0,1)))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))))))) (.collision (0,1)))) (.skip (.fork (.skip (.fork (.fork (.demand ((0,9),(5,14))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (2,11)))) (.collision (2,3))) (.collision (0,1)))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (5,6)))) (.fork (.demand ((0,9),(5,14))) (.collision (4,5))))) (.collision (0,1))))) (.collision (6,15))) (.collision (2,11)))) (.collision
  (2,3))) (.collision (0,1))) (.collision (0,1)))) (.collision (2,11))))) (.collision (2,11))) (.collision (2,3))) (.collision (1,2))) (.collision (2,11))) (.collision (2,3)))
theorem reqs3_ok_328 : reqs3_328.all (threeReqValid C9NineThree.f328)=true := by decide +kernel
theorem tree3_ok_328 : checkThreeTree C9NineThree.f328 (C9NineThree.data C9NineThree.f328)
    reqs3_328 tree3_328 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f328)))
    (start (C9NineThree.data C9NineThree.f328))=true := by decide +kernel
#print axioms reqs3_ok_328
#print axioms tree3_ok_328
def reqs3_329 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((4,13),(10,16)),((6,15),(9,12))]
def tree3_329 : ThreeRejectTree :=
  (.collision (5,14))
theorem reqs3_ok_329 : reqs3_329.all (threeReqValid C9NineThree.f329)=true := by decide +kernel
theorem tree3_ok_329 : checkThreeTree C9NineThree.f329 (C9NineThree.data C9NineThree.f329)
    reqs3_329 tree3_329 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f329)))
    (start (C9NineThree.data C9NineThree.f329))=true := by decide +kernel
#print axioms reqs3_ok_329
#print axioms tree3_ok_329
def reqs3_330 : List ThreeReq := [((0,9),(5,14)),((3,12),(7,16)),((4,13),(10,16)),((6,15),(9,12)),((8,17),(11,14))]
def tree3_330 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((6,15),(9,12))) (.skip (.skip (.demand ((8,17),(11,14)))))) (.collision (6,7))) (.collision (8,0))) (.collision (6,7))) (.collision (5,6)))) (.collision (2,3))) (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.demand ((6,15),(9,12))) (.collision (0,1)))) (.collision (0,1)))))))) (.collision (8,0)))) (.collision (5,6)))) (.collision (5,6))) (.collision (2,3))) (.collision (1,2))) (.collision (2,11)))))
theorem reqs3_ok_330 : reqs3_330.all (threeReqValid C9NineThree.f330)=true := by decide +kernel
theorem tree3_ok_330 : checkThreeTree C9NineThree.f330 (C9NineThree.data C9NineThree.f330)
    reqs3_330 tree3_330 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f330)))
    (start (C9NineThree.data C9NineThree.f330))=true := by decide +kernel
#print axioms reqs3_ok_330
#print axioms tree3_ok_330
def reqs3_331 : List ThreeReq := []
def tree3_331 : ThreeRejectTree :=
  (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.localFail 4)) (.leaf (.arcFail (7,8)))) (.fork (.leaf (.arcFail (6,8))) (.leaf (.arcFail (6,8))))) (.fork (.fork (.leaf (.arcFail (6,7))) (.leaf (.arcFail (6,7)))) (.collision (6,15)))) (.fork (.fork (.fork (.leaf (.arcFail (5,8))) (.leaf (.arcFail (5,8)))) (.skip (.leaf (.arcFail (5,8))))) (.fork (.fork (.leaf (.arcFail (5,8))) (.collision (6,7))) (.collision
  (5,6))))) (.fork (.fork (.fork (.fork (.leaf (.arcFail (5,7))) (.leaf (.arcFail (5,7)))) (.fork (.leaf (.arcFail (5,7))) (.collision (6,7)))) (.collision (5,6))) (.fork (.fork (.skip (.leaf (.arcFail (5,7)))) (.collision (5,6))) (.collision (5,6))))) (.collision (1,2))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (4,8))) (.collision (0,9))) (.collision (0,9))) (.fork (.fork (.leaf (.arcFail (4,8))) (.collision (6,7))) (.collision (6,7)))) (.collision (3,4))) (.fork (.fork (.fork (.fork (.leaf (.arcFail (4,8))) (.collision (7,8))) (.collision (0,9))) (.collision (5,6))) (.collision (3,4)))) (.collision (1,2)))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf
  (.arcFail (4,7))) (.leaf (.arcFail (4,7)))) (.fork (.leaf (.arcFail (4,7))) (.collision (6,7)))) (.fork (.skip (.leaf (.arcFail (4,7)))) (.collision (6,7)))) (.fork (.fork (.fork (.leaf (.arcFail (4,7))) (.collision (7,8))) (.skip (.leaf (.arcFail (4,7))))) (.fork (.skip (.leaf (.arcFail (4,7)))) (.collision (5,6))))) (.collision (3,4))) (.collision (1,2))) (.collision (3,4)))) (.collision (2,3))) (.collision (3,4))) (.collision (1,2))) (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,7))) (.leaf (.arcFail (3,7)))) (.fork (.leaf (.arcFail (3,7))) (.collision (6,7)))) (.collision (1,2))) (.fork (.fork (.fork (.leaf (.arcFail (3,7)))
  (.collision (0,1))) (.skip (.leaf (.arcFail (3,7))))) (.collision (1,2))))) (.collision (1,2))) (.fork (.skip (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,7))) (.collision (0,1))) (.collision (0,9))) (.collision (1,2))) (.collision (0,1)))) (.collision (1,2)))) (.fork (.fork (.skip (.fork (.skip (.fork (.skip (.leaf (.localFail 4))) (.skip (.leaf (.arcFail (6,8)))))) (.collision (0,1)))) (.collision (1,2))) (.collision (0,1)))) (.collision (2,3))) (.collision (3,4))) (.collision (0,1)))) (.collision (1,2)))) (.collision (1,2))))) (.collision (1,2))) (.collision (1,2))) (.collision (2,3))) (.collision (0,1))))) (.collision (1,2))) (.collision (1,2))) (.collision (2,3))) (.collision (1,2)))) (.collision (0,1))) (.collision (1,2)))) (.collision
  (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_331 : reqs3_331.all (threeReqValid C9NineThree.f331)=true := by decide +kernel
theorem tree3_ok_331 : checkThreeTree C9NineThree.f331 (C9NineThree.data C9NineThree.f331)
    reqs3_331 tree3_331 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f331)))
    (start (C9NineThree.data C9NineThree.f331))=true := by decide +kernel
#print axioms reqs3_ok_331
#print axioms tree3_ok_331
def reqs3_332 : List ThreeReq := [((3,12),(7,16)),((9,13),(11,15))]
def tree3_332 : ThreeRejectTree :=
  (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (0,1))) (.collision (2,3))))) (.collision (1,2))) (.collision (2,3))) (.collision (0,1))) (.collision (1,2)))) (.collision (2,3))) (.collision (1,2))) (.collision (1,2)))) (.collision (0,1)))) (.collision (0,1)))
theorem reqs3_ok_332 : reqs3_332.all (threeReqValid C9NineThree.f332)=true := by decide +kernel
theorem tree3_ok_332 : checkThreeTree C9NineThree.f332 (C9NineThree.data C9NineThree.f332)
    reqs3_332 tree3_332 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f332)))
    (start (C9NineThree.data C9NineThree.f332))=true := by decide +kernel
#print axioms reqs3_ok_332
#print axioms tree3_ok_332
def reqs3_333 : List ThreeReq := [((3,12),(7,16)),((9,13),(11,15))]
def tree3_333 : ThreeRejectTree :=
  (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.skip (.fork (.demand ((9,13),(11,15))) (.collision (4,5))))) (.fork (.demand ((3,12),(7,16))) (.collision (11,15)))) (.collision (3,4))) (.collision (0,1))) (.collision (5,14))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2)))) (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.demand ((9,13),(11,15))) (.collision (4,5))))) (.skip (.skip (.fork (.demand ((9,13),(11,15))) (.collision (2,3)))))) (.collision (3,4))) (.collision (0,1)))
  (.collision (0,1))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2))))) (.collision (11,15))) (.collision (3,4)))) (.collision (0,1))) (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.skip (.fork (.demand ((9,13),(11,15))) (.collision (4,5))))) (.collision (1,2))) (.collision (3,4))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (6,7))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1)))))) (.collision (3,4))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_333 : reqs3_333.all (threeReqValid C9NineThree.f333)=true := by decide +kernel
theorem tree3_ok_333 : checkThreeTree C9NineThree.f333 (C9NineThree.data C9NineThree.f333)
    reqs3_333 tree3_333 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f333)))
    (start (C9NineThree.data C9NineThree.f333))=true := by decide +kernel
#print axioms reqs3_ok_333
#print axioms tree3_ok_333
def reqs3_334 : List ThreeReq := [((9,13),(11,15))]
def tree3_334 : ThreeRejectTree :=
  (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (4,5))) (.fork (.demand ((9,13),(11,15))) (.collision (4,5)))) (.fork (.fork (.demand ((9,13),(11,15))) (.collision (4,5))) (.fork (.demand ((9,13),(11,15))) (.collision (4,5)))))) (.collision (3,4))) (.collision (10,14))) (.collision (5,14))) (.collision (4,5))) (.collision (4,5))) (.collision (1,2))))) (.collision (4,5))) (.collision (3,4))) (.collision (1,2))) (.collision (0,1))))) (.collision (4,5))) (.collision (3,4))) (.collision (1,2))) (.collision (1,2)))) (.collision
  (0,1))) (.collision (4,5))) (.collision (4,5)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_334 : reqs3_334.all (threeReqValid C9NineThree.f334)=true := by decide +kernel
theorem tree3_ok_334 : checkThreeTree C9NineThree.f334 (C9NineThree.data C9NineThree.f334)
    reqs3_334 tree3_334 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f334)))
    (start (C9NineThree.data C9NineThree.f334))=true := by decide +kernel
#print axioms reqs3_ok_334
#print axioms tree3_ok_334
def reqs3_335 : List ThreeReq := [((3,12),(7,16))]
def tree3_335 : ThreeRejectTree :=
  (.collision (6,15))
theorem reqs3_ok_335 : reqs3_335.all (threeReqValid C9NineThree.f335)=true := by decide +kernel
theorem tree3_ok_335 : checkThreeTree C9NineThree.f335 (C9NineThree.data C9NineThree.f335)
    reqs3_335 tree3_335 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f335)))
    (start (C9NineThree.data C9NineThree.f335))=true := by decide +kernel
#print axioms reqs3_ok_335
#print axioms tree3_ok_335
def reqs3_336 : List ThreeReq := []
def tree3_336 : ThreeRejectTree :=
  (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.localFail 4)) (.leaf (.arcFail (7,8)))) (.fork (.leaf (.arcFail (6,8))) (.leaf (.arcFail (6,8))))) (.fork (.fork (.leaf (.arcFail (6,7))) (.leaf (.arcFail (6,7)))) (.skip (.leaf (.arcFail (6,7)))))) (.fork (.fork (.fork (.leaf (.arcFail (5,8))) (.collision (0,9))) (.collision (4,5))) (.fork (.fork (.leaf (.arcFail (5,8))) (.collision (6,7))) (.collision (4,5)))))
  (.fork (.fork (.fork (.fork (.leaf (.arcFail (5,7))) (.leaf (.arcFail (5,7)))) (.fork (.leaf (.arcFail (5,7))) (.collision (6,7)))) (.collision (4,5))) (.collision (0,9)))) (.collision (4,5))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (4,8))) (.leaf (.arcFail (4,8)))) (.skip (.leaf (.localFail 4)))) (.fork (.fork (.leaf (.arcFail (4,8))) (.collision (6,7))) (.collision (5,6)))) (.collision (0,9))) (.fork (.fork (.fork (.fork (.leaf (.arcFail (4,8))) (.collision (6,7))) (.skip (.leaf (.arcFail (5,7))))) (.collision (4,5))) (.collision (3,4)))) (.collision (4,5)))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (4,7))) (.collision (6,15)))
  (.fork (.leaf (.arcFail (4,7))) (.collision (6,7)))) (.collision (5,6))) (.fork (.fork (.fork (.leaf (.arcFail (4,7))) (.collision (6,7))) (.collision (4,5))) (.collision (5,6)))) (.collision (6,15))) (.collision (4,5))) (.collision (6,15)))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (4,6))) (.leaf (.arcFail (4,6)))) (.collision (1,2))) (.collision (1,2))) (.fork (.fork (.fork (.leaf (.arcFail (4,6))) (.collision (0,9))) (.collision (1,2))) (.collision (1,2)))) (.fork (.fork (.fork (.fork (.leaf (.arcFail (4,6))) (.leaf (.arcFail (4,6)))) (.collision (1,2))) (.collision (1,2))) (.collision (3,4)))) (.collision (1,2))) (.collision (1,2))) (.collision (5,6)))) (.fork (.fork
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (4,5))) (.leaf (.arcFail (4,5)))) (.fork (.leaf (.arcFail (4,5))) (.leaf (.arcFail (4,5))))) (.fork (.fork (.leaf (.arcFail (4,5))) (.collision (5,6))) (.collision (5,6)))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (1,2)))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.leaf (.arcFail (3,8))) (.leaf (.arcFail (3,8))))) (.skip (.fork (.leaf (.arcFail (3,8))) (.collision (6,7))))) (.collision (0,1))) (.fork (.fork (.skip (.fork (.leaf (.arcFail (3,8))) (.collision (7,8)))) (.collision (4,5))) (.collision (0,1)))) (.collision
  (4,5))) (.collision (0,1))) (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.leaf (.arcFail (3,8))) (.collision (6,7)))) (.collision (5,6))) (.collision (0,1))) (.collision (6,15))) (.collision (4,5))) (.collision (0,1)))) (.collision (1,2))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.leaf (.arcFail (3,8))) (.collision (0,1)))) (.skip (.fork (.leaf (.arcFail (3,8))) (.collision (0,1))))) (.collision (0,1))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1))) (.collision (2,3))) (.collision (0,1))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.leaf (.arcFail (3,7))) (.leaf (.arcFail (3,7)))) (.fork (.leaf (.arcFail
  (3,7))) (.collision (6,7))))) (.skip (.fork (.fork (.leaf (.arcFail (3,7))) (.collision (7,8))) (.collision (4,5))))) (.fork (.skip (.fork (.skip (.leaf (.localFail 4))) (.skip (.leaf (.arcFail (6,8)))))) (.collision (8,0)))) (.collision (4,5))) (.fork (.fork (.fork (.skip (.fork (.fork (.leaf (.arcFail (3,7))) (.collision (6,7))) (.skip (.leaf (.arcFail (3,7)))))) (.collision (0,9))) (.fork (.skip (.fork (.skip (.leaf (.arcFail (4,8)))) (.collision (0,1)))) (.collision (0,1)))) (.collision (4,5)))) (.collision (1,2))) (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.leaf (.arcFail (3,7))) (.leaf (.arcFail (3,7)))) (.collision (1,2)))) (.skip (.fork (.fork (.leaf
  (.arcFail (3,7))) (.collision (0,1))) (.collision (0,1))))) (.collision (4,5))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))) (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.leaf (.arcFail (3,7))) (.leaf (.arcFail (3,7)))) (.fork (.leaf (.arcFail (3,7))) (.collision (0,1))))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (1,2))) (.collision (1,2)))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.skip (.leaf (.arcFail (3,7)))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))))) (.skip (.fork (.fork (.fork (.fork (.fork
  (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,5))) (.leaf (.arcFail (3,5)))) (.fork (.leaf (.arcFail (3,5))) (.leaf (.arcFail (3,5))))) (.collision (4,5))) (.collision (0,1))) (.collision (4,5)))) (.skip (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,5))) (.leaf (.arcFail (3,5)))) (.collision (0,1))) (.collision (4,5))) (.collision (0,1))) (.collision (0,1))))) (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,5))) (.collision (6,15))) (.fork (.leaf (.arcFail (3,5))) (.collision (5,6)))) (.collision (4,5))) (.collision (0,1))) (.collision (2,3)))) (.collision (2,3)))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (4,5)))))
  (.collision (1,2))))) (.collision (4,5))) (.collision (3,4))) (.collision (1,2))) (.collision (1,2))))) (.collision (4,5))) (.collision (3,4))) (.collision (1,2))) (.collision (1,2)))) (.collision (0,9))) (.collision (0,9))) (.collision (4,5))))) (.collision (0,1))) (.collision (2,3))) (.collision (2,3)))
theorem reqs3_ok_336 : reqs3_336.all (threeReqValid C9NineThree.f336)=true := by decide +kernel
theorem tree3_ok_336 : checkThreeTree C9NineThree.f336 (C9NineThree.data C9NineThree.f336)
    reqs3_336 tree3_336 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f336)))
    (start (C9NineThree.data C9NineThree.f336))=true := by decide +kernel
#print axioms reqs3_ok_336
#print axioms tree3_ok_336
def reqs3_337 : List ThreeReq := [((3,12),(8,17))]
def tree3_337 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_337 : reqs3_337.all (threeReqValid C9NineThree.f337)=true := by decide +kernel
theorem tree3_ok_337 : checkThreeTree C9NineThree.f337 (C9NineThree.data C9NineThree.f337)
    reqs3_337 tree3_337 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f337)))
    (start (C9NineThree.data C9NineThree.f337))=true := by decide +kernel
#print axioms reqs3_ok_337
#print axioms tree3_ok_337
def reqs3_338 : List ThreeReq := [((3,12),(7,16)),((9,13),(11,15))]
def tree3_338 : ThreeRejectTree :=
  (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (0,1))) (.collision (1,2))) (.collision (7,8))) (.collision (6,7))) (.collision (0,9)))) (.skip (.skip (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.demand ((9,13),(11,15))) (.fork (.fork (.fork (.fork (.leaf (.localFail 4)) (.collision (6,7))) (.fork (.leaf (.arcFail (6,8))) (.collision (4,5)))) (.collision (3,4))) (.collision (3,4)))) (.collision (3,4)))) (.collision (2,3))) (.collision (3,4))))
  (.collision (0,1))) (.collision (1,2)))) (.collision (0,1))) (.collision (0,1)))) (.collision (2,3))) (.collision (3,4))) (.collision (2,3)))) (.collision (0,1))) (.collision (6,7)))) (.collision (1,2))) (.collision (2,3)))) (.collision (0,1))) (.collision (1,2)))))))) (.collision (0,1))) (.collision (0,1))))
theorem reqs3_ok_338 : reqs3_338.all (threeReqValid C9NineThree.f338)=true := by decide +kernel
theorem tree3_ok_338 : checkThreeTree C9NineThree.f338 (C9NineThree.data C9NineThree.f338)
    reqs3_338 tree3_338 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f338)))
    (start (C9NineThree.data C9NineThree.f338))=true := by decide +kernel
#print axioms reqs3_ok_338
#print axioms tree3_ok_338
def reqs3_339 : List ThreeReq := [((9,13),(11,15))]
def tree3_339 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.fork (.fork (.fork (.fork (.leaf (.localFail 4)) (.leaf (.localFail 3))) (.fork (.leaf (.arcFail (6,8))) (.collision (4,5)))) (.collision (4,5))) (.fork (.fork (.skip (.leaf (.arcFail (5,8)))) (.collision (3,4))) (.collision (3,4))))) (.fork (.demand ((9,13),(11,15))) (.collision (3,4)))) (.fork (.fork (.demand ((9,13),(11,15))) (.fork (.fork (.fork (.skip (.leaf (.arcFail (4,8)))) (.skip (.leaf
  (.localFail 4)))) (.collision (4,5))) (.collision (3,4)))) (.fork (.demand ((9,13),(11,15))) (.collision (3,4)))))) (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.fork (.skip (.fork (.fork (.leaf (.arcFail (4,6))) (.collision (4,5))) (.fork (.leaf .capacityFail) (.collision (4,5))))) (.collision (3,4)))) (.collision (3,4))) (.fork (.fork (.demand ((9,13),(11,15))) (.fork (.skip (.skip (.skip (.leaf (.localFail 8))))) (.collision (2,3)))) (.collision (3,4)))))) (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.leaf (.arcFail (4,5))) (.leaf (.arcFail (4,5)))) (.fork (.leaf (.arcFail (4,5))) (.leaf (.arcFail (4,5))))) (.fork (.fork (.leaf (.arcFail (4,5))) (.collision (4,5))) (.collision
  (5,6)))) (.collision (3,4)))) (.collision (3,4))) (.collision (3,4)))) (.collision (3,4)))) (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.fork (.fork (.skip (.fork (.leaf (.arcFail (3,8))) (.collision (7,8)))) (.collision (4,5))) (.collision (0,1)))) (.fork (.demand ((9,13),(11,15))) (.collision (3,4)))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.fork (.skip (.skip (.fork (.leaf (.arcFail (3,8))) (.collision (0,1))))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))) (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.leaf (.arcFail (3,8))) (.collision (0,1)))) (.skip (.fork (.leaf (.arcFail (3,8))) (.collision (0,1))))) (.collision
  (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))))) (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (4,5))) (.collision (4,5))) (.fork (.fork (.demand ((9,13),(11,15))) (.collision (4,5))) (.collision (4,5))))) (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))))) (.fork (.skip (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.leaf (.arcFail (3,7))) (.leaf (.arcFail (3,7)))) (.fork (.leaf (.arcFail (3,7))) (.collision (0,1))))) (.collision (2,3)))) (.collision (2,3))) (.collision (2,3)))) (.collision (1,2)))) (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (0,1))) (.collision
  (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))))) (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.demand ((9,13),(11,15))) (.collision (4,5)))) (.skip (.fork (.demand ((9,13),(11,15))) (.collision (0,1)))))) (.skip (.fork (.skip (.fork (.demand ((9,13),(11,15))) (.collision (0,1)))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision (4,5))))) (.fork (.skip (.skip (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,4))) (.leaf (.arcFail (3,4)))) (.fork (.leaf (.arcFail (3,4))) (.collision (4,5)))) (.collision (4,5))) (.fork (.fork (.skip (.leaf (.arcFail (3,4)))) (.collision (0,1)))
  (.collision (3,4))))) (.fork (.demand ((9,13),(11,15))) (.collision (3,4)))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))))) (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.collision (3,4))) (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.collision (3,4))))) (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))))) (.collision (2,3))) (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.collision (3,4))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.collision (0,1))) (.collision
  (0,1))))) (.collision (2,3)))) (.collision (2,3)))) (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.demand ((9,13),(11,15))) (.collision (2,3)))) (.collision (2,3)))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))) (.collision (2,3))))) (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (3,4))) (.collision (3,4))) (.fork (.fork (.demand ((9,13),(11,15))) (.collision (3,4))) (.collision (3,4))))) (.collision (2,3))) (.collision (3,4))) (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (3,4))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision
  (4,5)))) (.collision (3,4))) (.fork (.skip (.skip (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))))))) (.collision (3,4))) (.collision (2,3))) (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.fork (.fork (.fork (.fork (.leaf (.localFail 1)) (.collision (4,5))) (.collision (0,1))) (.collision (3,4))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))))))))) (.collision (19,16)))
  (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (3,4))) (.collision (3,4))) (.fork (.fork (.demand ((9,13),(11,15))) (.collision (3,4))) (.collision (3,4))))) (.collision (2,3))) (.collision (3,4))) (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (3,4))) (.collision (3,4))) (.collision (0,1)))) (.collision (1,2))) (.collision (3,4)))) (.collision (4,5)))) (.collision (3,4))) (.fork (.skip (.skip (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.collision (2,3))) (.collision (0,1))))) (.collision (0,1))) (.collision
  (0,1))))) (.collision (0,1))))) (.collision (3,4)))) (.collision (3,4))) (.collision (2,3))) (.collision (3,4)))))) (.collision (3,4))) (.collision (2,3))) (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.fork (.fork (.fork (.fork (.leaf (.localFail 4)) (.collision (4,5))) (.fork (.leaf (.arcFail (6,8))) (.collision (4,5)))) (.collision (3,4))) (.collision (3,4)))) (.collision (3,4))) (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.collision (0,1))))) (.collision (1,2))) (.collision (2,3))) (.collision (0,1))) (.collision (1,2)))) (.collision (0,1))) (.collision (0,1))))
  (.collision (2,3))) (.collision (3,4))) (.collision (2,3))) (.collision (1,2))))))))))) (.collision (7,8))) (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.leaf (.localFail 4)) (.collision (6,7))) (.collision (6,7))) (.collision (4,5))) (.collision (7,8)))) (.collision (4,5))) (.collision (6,7)))) (.collision (6,7))) (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.leaf (.arcFail (4,5))) (.collision (6,7))) (.collision (6,7))) (.collision (4,5))) (.collision (3,4)))) (.collision (3,4))) (.collision (3,4))))
  (.collision (3,4)))) (.collision (7,8))) (.collision (0,1)))) (.collision (0,9))) (.fork (.skip (.skip (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,4))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))))) (.collision (6,7))) (.collision (4,5))) (.collision (3,4))) (.collision (2,3))) (.collision (0,1))))) (.collision (4,5))) (.collision (3,4))) (.collision (2,3))) (.collision (6,7)))))) (.collision (18,9)))) (.skip (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip
  (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.localFail 5)) (.collision (7,8))) (.fork (.leaf (.arcFail (6,8))) (.collision (6,7)))) (.fork (.fork (.leaf (.arcFail (6,7))) (.collision (5,6))) (.collision (5,6)))) (.collision (8,0))) (.fork (.fork (.fork (.fork (.leaf (.localFail 6)) (.collision (6,7))) (.fork (.leaf (.arcFail (6,8))) (.collision (4,5)))) (.collision (3,4))) (.collision (3,4)))) (.collision (3,4))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))) (.collision (1,2)))) (.collision (0,1))) (.collision (0,1)))) (.collision (2,3))) (.collision (3,4))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1))))
  (.collision (2,3))) (.collision (3,4))) (.collision (2,3)))) (.collision (0,1))))))))) (.collision (0,1)))))
theorem reqs3_ok_339 : reqs3_339.all (threeReqValid C9NineThree.f339)=true := by decide +kernel
theorem tree3_ok_339 : checkThreeTree C9NineThree.f339 (C9NineThree.data C9NineThree.f339)
    reqs3_339 tree3_339 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f339)))
    (start (C9NineThree.data C9NineThree.f339))=true := by decide +kernel
#print axioms reqs3_ok_339
#print axioms tree3_ok_339
def threeShard20 : List C9NineThree.Frame := [C9NineThree.f318,C9NineThree.f319,C9NineThree.f320,C9NineThree.f321,C9NineThree.f322,C9NineThree.f323,C9NineThree.f324,C9NineThree.f325,C9NineThree.f326,C9NineThree.f327,C9NineThree.f328,C9NineThree.f329,C9NineThree.f330,C9NineThree.f331,C9NineThree.f332,C9NineThree.f333,C9NineThree.f334,C9NineThree.f335,C9NineThree.f336,C9NineThree.f337,C9NineThree.f338,C9NineThree.f339]
theorem certThreeShard20 (f : C9NineThree.Frame) (h : f∈threeShard20) :
    ∃ reqs c,reqs.all (threeReqValid f)=true ∧
      checkThreeTree f (C9NineThree.data f) reqs c
        (unorderedPairs (List.range (C9NineThree.P f))) (start (C9NineThree.data f))=true := by
  simp only [threeShard20,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst f; exact ⟨reqs3_318,tree3_318,reqs3_ok_318,tree3_ok_318⟩
  · subst f; exact ⟨reqs3_319,tree3_319,reqs3_ok_319,tree3_ok_319⟩
  · subst f; exact ⟨reqs3_320,tree3_320,reqs3_ok_320,tree3_ok_320⟩
  · subst f; exact ⟨reqs3_321,tree3_321,reqs3_ok_321,tree3_ok_321⟩
  · subst f; exact ⟨reqs3_322,tree3_322,reqs3_ok_322,tree3_ok_322⟩
  · subst f; exact ⟨reqs3_323,tree3_323,reqs3_ok_323,tree3_ok_323⟩
  · subst f; exact ⟨reqs3_324,tree3_324,reqs3_ok_324,tree3_ok_324⟩
  · subst f; exact ⟨reqs3_325,tree3_325,reqs3_ok_325,tree3_ok_325⟩
  · subst f; exact ⟨reqs3_326,tree3_326,reqs3_ok_326,tree3_ok_326⟩
  · subst f; exact ⟨reqs3_327,tree3_327,reqs3_ok_327,tree3_ok_327⟩
  · subst f; exact ⟨reqs3_328,tree3_328,reqs3_ok_328,tree3_ok_328⟩
  · subst f; exact ⟨reqs3_329,tree3_329,reqs3_ok_329,tree3_ok_329⟩
  · subst f; exact ⟨reqs3_330,tree3_330,reqs3_ok_330,tree3_ok_330⟩
  · subst f; exact ⟨reqs3_331,tree3_331,reqs3_ok_331,tree3_ok_331⟩
  · subst f; exact ⟨reqs3_332,tree3_332,reqs3_ok_332,tree3_ok_332⟩
  · subst f; exact ⟨reqs3_333,tree3_333,reqs3_ok_333,tree3_ok_333⟩
  · subst f; exact ⟨reqs3_334,tree3_334,reqs3_ok_334,tree3_ok_334⟩
  · subst f; exact ⟨reqs3_335,tree3_335,reqs3_ok_335,tree3_ok_335⟩
  · subst f; exact ⟨reqs3_336,tree3_336,reqs3_ok_336,tree3_ok_336⟩
  · subst f; exact ⟨reqs3_337,tree3_337,reqs3_ok_337,tree3_ok_337⟩
  · subst f; exact ⟨reqs3_338,tree3_338,reqs3_ok_338,tree3_ok_338⟩
  · subst f; exact ⟨reqs3_339,tree3_339,reqs3_ok_339,tree3_ok_339⟩
#print axioms certThreeShard20
end C9Collision
