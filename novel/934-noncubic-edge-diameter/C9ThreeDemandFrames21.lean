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
def reqs3_340 : List ThreeReq := [((3,12),(8,17)),((9,13),(11,15))]
def tree3_340 : ThreeRejectTree :=
  (.collision (0,9))
theorem reqs3_ok_340 : reqs3_340.all (threeReqValid C9NineThree.f340)=true := by decide +kernel
theorem tree3_ok_340 : checkThreeTree C9NineThree.f340 (C9NineThree.data C9NineThree.f340)
    reqs3_340 tree3_340 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f340)))
    (start (C9NineThree.data C9NineThree.f340))=true := by decide +kernel
#print axioms reqs3_ok_340
#print axioms tree3_ok_340
def reqs3_341 : List ThreeReq := [((3,12),(8,17)),((9,13),(11,15))]
def tree3_341 : ThreeRejectTree :=
  (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((3,12),(8,17))) (.collision (3,4)))) (.collision (2,3))) (.collision (2,3))) (.collision (1,2))) (.collision (2,3))) (.collision (2,3))) (.collision (1,2)))) (.collision (1,2)))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))))
theorem reqs3_ok_341 : reqs3_341.all (threeReqValid C9NineThree.f341)=true := by decide +kernel
theorem tree3_ok_341 : checkThreeTree C9NineThree.f341 (C9NineThree.data C9NineThree.f341)
    reqs3_341 tree3_341 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f341)))
    (start (C9NineThree.data C9NineThree.f341))=true := by decide +kernel
#print axioms reqs3_ok_341
#print axioms tree3_ok_341
def reqs3_342 : List ThreeReq := [((3,12),(7,16)),((9,13),(11,15))]
def tree3_342 : ThreeRejectTree :=
  (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2)))) (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2))))) (.collision (1,2))) (.collision (1,2)))) (.collision (0,1))) (.collision (1,2))))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_342 : reqs3_342.all (threeReqValid C9NineThree.f342)=true := by decide +kernel
theorem tree3_ok_342 : checkThreeTree C9NineThree.f342 (C9NineThree.data C9NineThree.f342)
    reqs3_342 tree3_342 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f342)))
    (start (C9NineThree.data C9NineThree.f342))=true := by decide +kernel
#print axioms reqs3_ok_342
#print axioms tree3_ok_342
def reqs3_343 : List ThreeReq := [((9,13),(11,15))]
def tree3_343 : ThreeRejectTree :=
  (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (4,5))) (.collision (3,4))) (.collision (1,2))))) (.collision (2,3))) (.collision (3,4))) (.collision (1,2))) (.collision (0,1))))) (.collision (2,3))) (.collision (3,4))) (.collision (1,2))) (.collision (3,4)))) (.collision (0,1))) (.collision (3,4))) (.collision (1,2)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))
theorem reqs3_ok_343 : reqs3_343.all (threeReqValid C9NineThree.f343)=true := by decide +kernel
theorem tree3_ok_343 : checkThreeTree C9NineThree.f343 (C9NineThree.data C9NineThree.f343)
    reqs3_343 tree3_343 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f343)))
    (start (C9NineThree.data C9NineThree.f343))=true := by decide +kernel
#print axioms reqs3_ok_343
#print axioms tree3_ok_343
def reqs3_344 : List ThreeReq := [((9,13),(11,15))]
def tree3_344 : ThreeRejectTree :=
  (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (1,2))) (.fork (.demand ((9,13),(11,15))) (.collision (1,2)))) (.fork (.fork (.demand ((9,13),(11,15))) (.collision (1,2))) (.fork (.demand ((9,13),(11,15))) (.collision (0,1))))) (.collision (1,2)))) (.collision (1,2))))) (.collision (1,2))) (.collision (2,3))) (.collision (1,2))) (.collision (1,2))))) (.collision (1,2))) (.collision (2,3))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2)))) (.collision (0,1))) (.collision (1,2))) (.collision (1,2)))
theorem reqs3_ok_344 : reqs3_344.all (threeReqValid C9NineThree.f344)=true := by decide +kernel
theorem tree3_ok_344 : checkThreeTree C9NineThree.f344 (C9NineThree.data C9NineThree.f344)
    reqs3_344 tree3_344 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f344)))
    (start (C9NineThree.data C9NineThree.f344))=true := by decide +kernel
#print axioms reqs3_ok_344
#print axioms tree3_ok_344
def reqs3_345 : List ThreeReq := [((3,12),(8,17)),((9,13),(11,15))]
def tree3_345 : ThreeRejectTree :=
  (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((9,13),(11,15))) (.collision (1,2)))) (.skip (.fork (.demand ((9,13),(11,15))) (.collision (0,1))))) (.collision (4,5))) (.collision (2,3))) (.collision (1,2)))) (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.demand ((9,13),(11,15))) (.collision (1,2)))) (.collision (6,7))) (.collision (4,5))) (.collision (2,3))) (.collision (1,2)))))) (.collision (4,5)))) (.collision (1,2))) (.collision (9,13))) (.collision (2,3))) (.collision (1,2))) (.collision (5,6)))) (.collision (1,2)))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2)))
theorem reqs3_ok_345 : reqs3_345.all (threeReqValid C9NineThree.f345)=true := by decide +kernel
theorem tree3_ok_345 : checkThreeTree C9NineThree.f345 (C9NineThree.data C9NineThree.f345)
    reqs3_345 tree3_345 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f345)))
    (start (C9NineThree.data C9NineThree.f345))=true := by decide +kernel
#print axioms reqs3_ok_345
#print axioms tree3_ok_345
def reqs3_346 : List ThreeReq := [((3,12),(7,16)),((9,13),(11,15))]
def tree3_346 : ThreeRejectTree :=
  (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))))
theorem reqs3_ok_346 : reqs3_346.all (threeReqValid C9NineThree.f346)=true := by decide +kernel
theorem tree3_ok_346 : checkThreeTree C9NineThree.f346 (C9NineThree.data C9NineThree.f346)
    reqs3_346 tree3_346 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f346)))
    (start (C9NineThree.data C9NineThree.f346))=true := by decide +kernel
#print axioms reqs3_ok_346
#print axioms tree3_ok_346
def reqs3_347 : List ThreeReq := [((9,13),(11,15))]
def tree3_347 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.fork (.fork (.fork (.fork (.leaf (.localFail 4)) (.leaf (.localFail 3))) (.fork (.leaf (.arcFail (6,8))) (.collision (4,5)))) (.collision (4,5))) (.fork (.fork (.skip (.leaf (.arcFail (5,8)))) (.collision (4,5))) (.collision (4,5))))) (.fork (.demand ((9,13),(11,15))) (.collision (4,5)))) (.fork (.fork (.demand ((9,13),(11,15))) (.fork (.fork (.fork (.skip (.leaf (.arcFail (4,8)))) (.skip (.leaf
  .capacityFail))) (.collision (4,5))) (.collision (2,3)))) (.fork (.demand ((9,13),(11,15))) (.collision (4,5)))))) (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.fork (.skip (.fork (.fork (.leaf (.arcFail (4,6))) (.collision (4,5))) (.collision (1,2)))) (.collision (5,6)))) (.collision (1,2))) (.collision (1,2))))) (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.leaf (.arcFail (4,5))) (.leaf (.arcFail (4,5)))) (.fork (.leaf (.arcFail (4,5))) (.collision (5,6)))) (.fork (.fork (.leaf (.arcFail (4,5))) (.collision (4,5))) (.collision (5,6)))) (.collision (2,3)))) (.collision (2,3))) (.collision (2,3)))) (.collision (1,2)))) (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.skip
  (.fork (.fork (.fork (.leaf (.arcFail (3,8))) (.collision (7,8))) (.collision (0,1))) (.collision (4,5))))) (.fork (.demand ((9,13),(11,15))) (.collision (4,5)))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.skip (.skip (.fork (.fork (.leaf (.arcFail (3,8))) (.collision (0,1))) (.collision (0,1)))))) (.collision (0,1))) (.collision (0,1))))) (.fork (.skip (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.leaf (.arcFail (3,8))) (.collision (0,1))) (.collision (0,1))) (.fork (.fork (.leaf (.arcFail (3,8))) (.collision (0,1))) (.collision (0,1)))))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))))) (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork
  (.fork (.fork (.leaf (.localFail 4)) (.leaf (.arcFail (7,8)))) (.fork (.leaf (.arcFail (6,8))) (.collision (5,6)))) (.collision (4,5))) (.fork (.fork (.fork (.leaf (.arcFail (5,8))) (.collision (7,8))) (.collision (4,5))) (.collision (4,5))))) (.collision (4,5))) (.fork (.skip (.fork (.fork (.fork (.skip (.leaf (.arcFail (4,8)))) (.collision (1,2))) (.collision (1,2))) (.fork (.skip (.skip (.leaf (.localFail 4)))) (.collision (0,1))))) (.collision (4,5))))) (.collision (1,2))) (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.leaf (.arcFail (4,5))) (.leaf (.arcFail (4,5)))) (.fork (.leaf (.arcFail (4,5))) (.collision (0,1)))) (.collision (1,2))) (.collision (2,3))))
  (.collision (1,2))) (.collision (1,2)))) (.collision (1,2)))) (.fork (.fork (.skip (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.leaf (.arcFail (3,8)))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))) (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.demand ((9,13),(11,15))) (.collision (4,5)))) (.skip (.fork (.demand ((9,13),(11,15))) (.collision (4,5)))))) (.collision (0,1))) (.fork (.skip (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.leaf (.arcFail (3,6))) (.leaf (.arcFail (3,6)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1))) (.collision (4,5)))))
  (.skip (.fork (.skip (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf (.localFail 5)) (.leaf (.arcFail (7,8)))) (.fork (.leaf (.arcFail (6,8))) (.leaf (.arcFail (6,8))))) (.collision (1,2))) (.fork (.fork (.fork (.leaf (.arcFail (5,8))) (.leaf (.arcFail (5,8)))) (.collision (0,1))) (.collision (1,2)))) (.fork (.fork (.fork (.fork (.leaf (.localFail 8)) (.leaf (.localFail 8))) (.fork (.leaf (.arcFail (6,8))) (.collision (4,5)))) (.collision (1,2))) (.fork (.fork (.skip (.leaf (.arcFail (5,8)))) (.collision (0,1))) (.collision (1,2))))) (.fork (.fork (.fork (.fork (.fork (.leaf (.arcFail (5,6))) (.leaf (.arcFail
  (5,6)))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))) (.collision (3,4)))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1)))))) (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.collision (4,5))) (.collision (2,3)))) (.collision (1,2))) (.collision (2,3))) (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.collision (4,5))) (.collision (0,1)))) (.collision (1,2))) (.collision (2,3)))) (.collision (2,3))) (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.demand ((9,13),(11,15))) (.collision (2,3)))) (.collision (1,2)))) (.collision (0,1))) (.collision (1,2))) (.collision
  (0,1))) (.collision (0,1))))) (.collision (1,2))))) (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (4,5))) (.collision (3,4))) (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.collision (2,3))))) (.collision (1,2))) (.collision (2,3))) (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (4,5))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (4,5))) (.collision (0,1)))) (.collision (1,2)))))) (.collision (3,4))) (.collision (1,2))) (.skip (.skip (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork
  (.demand ((9,13),(11,15))) (.fork (.fork (.fork (.fork (.leaf (.arcFail (2,3))) (.collision (4,5))) (.collision (0,1))) (.collision (3,4))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))))))))) (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.collision (4,5))) (.collision (2,3)))) (.collision (1,2))) (.collision (2,3))) (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.collision (4,5))) (.collision (0,1)))) (.collision (1,2))) (.collision (2,3)))) (.collision
  (2,3))) (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.demand ((9,13),(11,15))) (.collision (2,3)))) (.collision (1,2)))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2))))) (.collision (1,2))))) (.collision (2,3))) (.collision (2,3))) (.collision (1,2))) (.collision (2,3))))) (.collision (5,14))) (.collision (3,4))) (.collision (1,2))) (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.fork (.fork (.fork (.fork (.leaf (.localFail 4)) (.collision (4,5))) (.fork (.leaf (.arcFail (6,8))) (.collision (4,5)))) (.collision (3,4)))
  (.collision (3,4)))) (.collision (3,4))) (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.collision (0,1))))) (.collision (1,2))) (.collision (2,3))) (.collision (0,1))) (.collision (7,16))) (.collision (0,1)))) (.collision (0,1)))) (.collision (2,3))) (.collision (3,4))) (.collision (2,3))) (.collision (1,2))))))))))) (.collision (18,16))) (.collision (18,10)))) (.collision (18,10))) (.collision (1,2))) (.collision (0,1)))))
theorem reqs3_ok_347 : reqs3_347.all (threeReqValid C9NineThree.f347)=true := by decide +kernel
theorem tree3_ok_347 : checkThreeTree C9NineThree.f347 (C9NineThree.data C9NineThree.f347)
    reqs3_347 tree3_347 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f347)))
    (start (C9NineThree.data C9NineThree.f347))=true := by decide +kernel
#print axioms reqs3_ok_347
#print axioms tree3_ok_347
def reqs3_348 : List ThreeReq := [((9,13),(11,15))]
def tree3_348 : ThreeRejectTree :=
  (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((9,13),(11,15))) (.collision (4,5)))) (.skip (.skip (.leaf (.arcFail (5,6)))))) (.fork (.skip (.skip (.leaf (.localFail 5)))) (.collision (0,1))))) (.collision (0,1))) (.collision (4,5))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (5,6))) (.collision (3,4))) (.collision (1,2))) (.collision (0,1)))) (.collision (5,6))) (.collision (3,4))) (.collision (1,2))) (.collision (0,1))))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))))
theorem reqs3_ok_348 : reqs3_348.all (threeReqValid C9NineThree.f348)=true := by decide +kernel
theorem tree3_ok_348 : checkThreeTree C9NineThree.f348 (C9NineThree.data C9NineThree.f348)
    reqs3_348 tree3_348 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f348)))
    (start (C9NineThree.data C9NineThree.f348))=true := by decide +kernel
#print axioms reqs3_ok_348
#print axioms tree3_ok_348
def reqs3_349 : List ThreeReq := [((3,12),(8,17)),((9,13),(11,15))]
def tree3_349 : ThreeRejectTree :=
  (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((3,12),(8,17))) (.fork (.fork (.fork (.leaf (.arcFail (5,8))) (.collision (7,8))) (.collision (4,5))) (.collision (4,5)))) (.fork (.demand ((3,12),(8,17))) (.skip (.fork (.skip (.leaf .capacityFail)) (.collision (3,4)))))) (.collision (4,5))) (.fork (.fork (.fork (.demand ((3,12),(8,17))) (.fork (.skip (.skip (.leaf (.arcFail (4,8))))) (.collision (0,1)))) (.fork (.demand ((3,12),(8,17))) (.collision (1,2)))) (.collision
  (4,5))))) (.skip (.fork (.fork (.fork (.fork (.demand ((3,12),(8,17))) (.skip (.fork (.fork (.leaf (.arcFail (4,6))) (.collision (0,1))) (.collision (0,1))))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1))))) (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((3,12),(8,17))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2)))) (.collision (0,1)))) (.fork (.demand ((9,13),(11,15))) (.collision (0,1)))) (.fork (.fork (.demand ((9,13),(11,15))) (.collision (9,13))) (.collision (0,1)))) (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((3,12),(8,17))) (.fork (.fork (.fork (.leaf (.arcFail (5,8))) (.leaf (.localFail 5))) (.collision (0,1))) (.fork
  (.fork (.leaf (.arcFail (5,8))) (.collision (4,5))) (.collision (0,1))))) (.fork (.demand ((3,12),(8,17))) (.fork (.fork (.skip (.leaf (.arcFail (5,7)))) (.collision (0,1))) (.collision (1,2))))) (.fork (.fork (.demand ((3,12),(8,17))) (.collision (3,4))) (.collision (1,2)))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))) (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((3,12),(8,17))) (.fork (.fork (.skip (.leaf (.arcFail (5,8)))) (.collision (4,5))) (.collision (4,5)))) (.collision (2,3))) (.collision (4,5))) (.fork (.fork (.fork (.demand ((3,12),(8,17))) (.collision (2,3))) (.collision (2,3))) (.collision
  (4,5))))) (.collision (4,5))) (.collision (2,3))) (.collision (0,1)))) (.collision (0,1))) (.collision (4,5))) (.collision (0,1))))) (.collision (4,5))) (.collision (3,4))) (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.demand ((3,12),(8,17))) (.fork (.fork (.fork (.leaf (.arcFail (5,8))) (.collision (2,3))) (.collision (0,1))) (.collision (4,5)))) (.collision (2,3))) (.collision (2,3))))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))))))))) (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (7,8))) (.collision (8,0))) (.fork
  (.fork (.demand ((9,13),(11,15))) (.collision (3,4))) (.collision (0,1)))) (.collision (8,0)))) (.collision (6,7))) (.collision (4,5))) (.collision (3,4))) (.collision (7,8))))) (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (5,6))) (.collision (4,5))) (.fork (.skip (.demand ((9,13),(11,15)))) (.collision (0,1)))) (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((3,12),(8,17))) (.fork (.fork (.skip (.leaf (.arcFail (1,7)))) (.collision (0,1))) (.collision (1,2))))) (.collision (1,2))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))) (.collision (2,3))) (.collision
  (4,5))) (.collision (2,3))) (.collision (2,3)))))) (.collision (4,5)))) (.collision (2,3))) (.collision (0,9))) (.collision (3,4))) (.collision (8,0))) (.collision (5,6))))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))))
theorem reqs3_ok_349 : reqs3_349.all (threeReqValid C9NineThree.f349)=true := by decide +kernel
theorem tree3_ok_349 : checkThreeTree C9NineThree.f349 (C9NineThree.data C9NineThree.f349)
    reqs3_349 tree3_349 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f349)))
    (start (C9NineThree.data C9NineThree.f349))=true := by decide +kernel
#print axioms reqs3_ok_349
#print axioms tree3_ok_349
def reqs3_350 : List ThreeReq := [((3,12),(7,16)),((9,13),(11,15))]
def tree3_350 : ThreeRejectTree :=
  (.fork (.skip (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.demand ((9,13),(11,15))) (.fork (.fork (.fork (.fork (.leaf (.arcFail (4,8))) (.collision (2,3))) (.collision (5,6))) (.collision (1,2))) (.collision (2,3)))) (.fork (.demand ((9,13),(11,15))) (.collision (4,5))))) (.collision (1,2))) (.collision (1,2))) (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (1,2))) (.collision (1,2)))) (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.fork (.fork (.demand
  ((9,13),(11,15))) (.skip (.fork (.skip (.skip (.leaf (.localFail 6)))) (.collision (1,2))))) (.collision (0,1)))) (.collision (1,2))) (.collision (1,2))) (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (1,2))) (.collision (1,2))))) (.collision (1,2))) (.collision (0,1)))) (.collision (1,2))) (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.demand ((9,13),(11,15))) (.fork (.fork (.fork (.fork (.leaf (.localFail 3)) (.collision (2,3))) (.collision (5,6))) (.collision (1,2))) (.collision (2,3)))) (.fork (.demand ((9,13),(11,15))) (.collision (4,5))))) (.collision (1,2))) (.collision (1,2))) (.collision (2,3))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1)))) (.collision (1,2))))
  (.collision (1,2))) (.collision (1,2))) (.skip (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (1,2))) (.collision (1,2)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))))))) (.collision (0,1))))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1)))) (.collision (0,1)))
theorem reqs3_ok_350 : reqs3_350.all (threeReqValid C9NineThree.f350)=true := by decide +kernel
theorem tree3_ok_350 : checkThreeTree C9NineThree.f350 (C9NineThree.data C9NineThree.f350)
    reqs3_350 tree3_350 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f350)))
    (start (C9NineThree.data C9NineThree.f350))=true := by decide +kernel
#print axioms reqs3_ok_350
#print axioms tree3_ok_350
def reqs3_351 : List ThreeReq := [((9,13),(11,15))]
def tree3_351 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.fork (.fork (.fork (.fork (.leaf (.localFail 8)) (.leaf (.arcFail (7,8)))) (.fork (.leaf (.arcFail (6,8))) (.collision (4,5)))) (.collision (4,5))) (.fork (.fork (.skip (.leaf (.arcFail (5,8)))) (.collision (4,5))) (.collision (4,5))))) (.fork (.demand ((9,13),(11,15))) (.collision (4,5)))) (.fork (.fork (.demand ((9,13),(11,15))) (.fork (.fork (.fork (.skip (.leaf (.arcFail (4,8)))) (.collision (5,6)))
  (.collision (4,5))) (.collision (2,3)))) (.fork (.demand ((9,13),(11,15))) (.collision (4,5)))))) (.collision (1,2))) (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.leaf (.arcFail (4,5))) (.leaf (.arcFail (4,5)))) (.fork (.leaf (.arcFail (4,5))) (.collision (5,6)))) (.collision (1,2))) (.collision (2,3)))) (.collision (1,2))) (.collision (2,3)))) (.collision (1,2)))) (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.skip (.fork (.fork (.fork (.leaf (.arcFail (3,8))) (.collision (6,7))) (.skip (.leaf (.arcFail (3,8))))) (.collision (4,5))))) (.fork (.demand ((9,13),(11,15))) (.collision (4,5)))) (.fork (.fork (.demand ((9,13),(11,15))) (.skip (.fork (.skip (.skip (.leaf (.arcFail
  (4,8))))) (.collision (1,2))))) (.collision (0,1))))) (.collision (1,2))) (.fork (.skip (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.leaf (.arcFail (3,8))) (.leaf (.arcFail (3,8)))) (.collision (0,1))) (.collision (1,2))))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))))) (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.leaf (.localFail 4)) (.leaf (.arcFail (7,8)))) (.fork (.leaf (.arcFail (6,8))) (.collision (5,6)))) (.collision (1,2))) (.fork (.fork (.fork (.leaf (.arcFail (5,8))) (.collision (6,7))) (.collision (4,5))) (.collision (1,2))))) (.skip (.fork (.fork (.fork (.fork (.leaf (.arcFail (5,6))) (.leaf (.arcFail (5,6))))
  (.collision (4,5))) (.collision (0,1))) (.collision (4,5))))) (.fork (.skip (.fork (.fork (.fork (.skip (.leaf (.arcFail (4,8)))) (.collision (1,2))) (.collision (1,2))) (.fork (.skip (.skip (.leaf .capacityFail))) (.collision (1,2))))) (.skip (.fork (.fork (.fork (.skip (.leaf (.arcFail (4,8)))) (.collision (1,2))) (.collision (0,1))) (.collision (3,4))))))) (.collision (1,2))) (.collision (1,2))) (.fork (.fork (.skip (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.leaf (.arcFail (3,8)))) (.collision (0,1))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1))))) (.collision (1,10)))) (.collision (1,2)))) (.skip (.fork (.skip (.fork (.fork (.fork (.fork
  (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.fork (.demand ((9,13),(11,15))) (.collision (2,3)))) (.collision (2,3)))) (.collision (1,2))) (.collision (1,2))) (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.fork (.demand ((9,13),(11,15))) (.collision (2,3)))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2))))) (.collision (1,10))) (.collision (3,4))) (.collision (1,2))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.fork (.demand ((9,13),(11,15)))
  (.collision (2,3)))) (.collision (2,3)))) (.collision (1,2))) (.collision (1,2))) (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.fork (.demand ((9,13),(11,15))) (.collision (2,3)))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2))))) (.collision (1,2))) (.collision (2,3))) (.collision (1,2))) (.collision (0,1))))) (.skip (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (4,5))) (.collision (3,4))) (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.collision (2,3))))) (.collision (1,2))) (.collision (1,2)))
  (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (4,5))) (.collision (3,4))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2))) (.collision (0,1)))) (.collision (1,2)))) (.collision (1,2)))) (.collision (2,3))) (.collision (1,2))) (.collision (0,1)))))) (.collision (3,4))) (.collision (1,2))) (.skip (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.fork (.fork (.fork (.fork (.leaf (.localFail 6)) (.collision (7,8))) (.fork (.leaf (.arcFail (6,8))) (.collision (4,5)))) (.collision (1,2))) (.collision (3,4)))) (.collision
  (0,1))) (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1))) (.collision (0,1)))) (.collision (0,1)))) (.collision (1,2))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))))))))) (.collision (18,17))) (.collision (1,2)))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))))
theorem reqs3_ok_351 : reqs3_351.all (threeReqValid C9NineThree.f351)=true := by decide +kernel
theorem tree3_ok_351 : checkThreeTree C9NineThree.f351 (C9NineThree.data C9NineThree.f351)
    reqs3_351 tree3_351 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f351)))
    (start (C9NineThree.data C9NineThree.f351))=true := by decide +kernel
#print axioms reqs3_ok_351
#print axioms tree3_ok_351
def reqs3_352 : List ThreeReq := [((9,13),(11,15))]
def tree3_352 : ThreeRejectTree :=
  (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((9,13),(11,15))) (.collision (4,5)))) (.skip (.skip (.leaf (.arcFail (5,6)))))) (.fork (.skip (.skip (.leaf (.localFail 5)))) (.collision (0,1))))) (.collision (0,1))) (.collision (4,5))) (.collision (3,4))) (.collision (1,2))) (.collision (0,1))) (.collision (5,6))) (.collision (3,4))) (.collision (1,2))) (.collision (0,1)))) (.collision (5,6))) (.collision (3,4))) (.collision (1,2))) (.collision (0,1))))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1))))))
theorem reqs3_ok_352 : reqs3_352.all (threeReqValid C9NineThree.f352)=true := by decide +kernel
theorem tree3_ok_352 : checkThreeTree C9NineThree.f352 (C9NineThree.data C9NineThree.f352)
    reqs3_352 tree3_352 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f352)))
    (start (C9NineThree.data C9NineThree.f352))=true := by decide +kernel
#print axioms reqs3_ok_352
#print axioms tree3_ok_352
def reqs3_353 : List ThreeReq := [((9,13),(11,15))]
def tree3_353 : ThreeRejectTree :=
  (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.collision (1,2))) (.collision (5,14))) (.collision (1,2))) (.collision (1,2))) (.fork (.fork (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.collision (0,1))) (.collision (5,14))) (.collision (1,2))) (.collision (1,2)))) (.fork (.fork (.fork (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.fork (.fork
  (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.collision (0,1))) (.collision (0,1))) (.collision (1,2))) (.collision (0,1))))) (.collision (1,2)))) (.collision (1,2))))) (.collision (1,2))) (.collision (2,3))) (.collision (1,2))) (.collision (1,2))))) (.collision (1,2))) (.collision (2,3))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2)))) (.collision (1,2)))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))
theorem reqs3_ok_353 : reqs3_353.all (threeReqValid C9NineThree.f353)=true := by decide +kernel
theorem tree3_ok_353 : checkThreeTree C9NineThree.f353 (C9NineThree.data C9NineThree.f353)
    reqs3_353 tree3_353 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f353)))
    (start (C9NineThree.data C9NineThree.f353))=true := by decide +kernel
#print axioms reqs3_ok_353
#print axioms tree3_ok_353
def reqs3_354 : List ThreeReq := [((3,12),(8,17)),((9,13),(11,15))]
def tree3_354 : ThreeRejectTree :=
  (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (4,5))) (.collision (3,4))) (.collision (1,2)))) (.collision (4,5))) (.collision (4,5))) (.collision (2,3))) (.collision (0,1)))) (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (4,5))) (.collision (3,4))) (.collision (1,2)))) (.collision (3,4))) (.collision (3,4))) (.collision (2,3))) (.collision (0,1)))))) (.collision (2,3)))) (.collision (1,2))) (.collision (3,4))) (.collision (2,3))) (.collision (1,2))) (.collision (4,5)))) (.collision (1,2)))) (.collision
  (0,1))) (.collision (1,2))) (.collision (1,2)))
theorem reqs3_ok_354 : reqs3_354.all (threeReqValid C9NineThree.f354)=true := by decide +kernel
theorem tree3_ok_354 : checkThreeTree C9NineThree.f354 (C9NineThree.data C9NineThree.f354)
    reqs3_354 tree3_354 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f354)))
    (start (C9NineThree.data C9NineThree.f354))=true := by decide +kernel
#print axioms reqs3_ok_354
#print axioms tree3_ok_354
def reqs3_355 : List ThreeReq := [((3,12),(7,16)),((9,13),(11,15))]
def tree3_355 : ThreeRejectTree :=
  (.fork (.fork (.fork (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((3,12),(7,16))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (1,2))) (.collision (2,3)))) (.collision (2,3))) (.collision (1,2))) (.collision (2,3)))) (.collision (1,2)))) (.collision (2,3))))) (.collision (2,3))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2))) (.collision (1,2)))
theorem reqs3_ok_355 : reqs3_355.all (threeReqValid C9NineThree.f355)=true := by decide +kernel
theorem tree3_ok_355 : checkThreeTree C9NineThree.f355 (C9NineThree.data C9NineThree.f355)
    reqs3_355 tree3_355 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f355)))
    (start (C9NineThree.data C9NineThree.f355))=true := by decide +kernel
#print axioms reqs3_ok_355
#print axioms tree3_ok_355
def reqs3_356 : List ThreeReq := [((9,13),(11,15))]
def tree3_356 : ThreeRejectTree :=
  (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.fork (.demand ((9,13),(11,15))) (.collision (2,3)))) (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.fork (.demand ((9,13),(11,15))) (.collision (2,3))))) (.collision (2,3)))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.fork (.demand ((9,13),(11,15))) (.collision (2,3)))) (.collision (0,1))) (.collision (2,3)))) (.collision (2,3)))) (.fork (.fork (.skip
  (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.leaf (.localFail 8)) (.collision (6,15))) (.fork (.leaf (.arcFail (6,8))) (.collision (5,6)))) (.collision (5,6))) (.fork (.fork (.fork (.leaf (.arcFail (5,8))) (.collision (6,7))) (.skip (.leaf (.arcFail (5,8))))) (.collision (5,6))))) (.skip (.fork (.fork (.fork (.fork (.leaf (.arcFail (5,6))) (.collision (6,15))) (.collision (3,4))) (.collision (3,4))) (.collision (3,4))))) (.fork (.skip (.fork (.fork (.skip (.fork (.leaf (.arcFail (4,8))) (.collision (1,2)))) (.collision (1,2))) (.fork (.skip (.skip (.leaf .capacityFail))) (.collision (0,1))))) (.skip (.fork (.fork (.skip (.fork (.leaf (.arcFail (4,8))) (.collision
  (0,1)))) (.collision (1,2))) (.collision (0,1)))))) (.collision (1,2)))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.fork (.skip (.skip (.fork (.fork (.skip (.leaf (.arcFail (3,8)))) (.collision (7,8))) (.collision (5,6))))) (.skip (.skip (.fork (.fork (.skip (.leaf (.arcFail (3,8)))) (.collision (0,1))) (.collision (3,4)))))) (.collision (0,1))) (.collision (0,1)))) (.collision (2,3))))) (.fork (.fork (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((9,13),(11,15))) (.collision (2,3)))) (.skip (.fork (.demand ((9,13),(11,15))) (.collision (2,3))))) (.collision (1,2)))) (.collision (2,3))) (.fork (.skip (.fork (.fork (.skip (.fork (.demand ((9,13),(11,15))) (.collision (2,3)))) (.collision (0,1))) (.collision (1,2))))
  (.collision (0,1)))) (.skip (.fork (.skip (.fork (.fork (.skip (.skip (.fork (.skip (.fork (.fork (.leaf (.arcFail (3,6))) (.collision (5,6))) (.collision (5,6)))) (.skip (.fork (.fork (.leaf (.arcFail (3,6))) (.collision (4,5))) (.collision (0,1))))))) (.collision (1,2))) (.collision (0,1)))) (.collision (1,2))))))) (.skip (.skip (.fork (.fork (.skip (.skip (.fork (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.fork (.demand ((9,13),(11,15))) (.collision (2,3)))) (.collision (0,1))) (.collision (1,2))))) (.collision (0,1))) (.collision (1,2))))))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (1,2))) (.collision (2,3)))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision
  (1,2))) (.collision (2,3)))) (.collision (2,3)))) (.collision (2,3))) (.collision (2,3))) (.collision (1,2))) (.collision (2,3)))))
theorem reqs3_ok_356 : reqs3_356.all (threeReqValid C9NineThree.f356)=true := by decide +kernel
theorem tree3_ok_356 : checkThreeTree C9NineThree.f356 (C9NineThree.data C9NineThree.f356)
    reqs3_356 tree3_356 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f356)))
    (start (C9NineThree.data C9NineThree.f356))=true := by decide +kernel
#print axioms reqs3_ok_356
#print axioms tree3_ok_356
def reqs3_357 : List ThreeReq := [((3,12),(8,17)),((9,13),(11,15))]
def tree3_357 : ThreeRejectTree :=
  (.skip (.fork (.fork (.fork (.skip (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.fork (.demand ((3,12),(8,17))) (.fork (.fork (.fork (.leaf (.arcFail (5,8))) (.collision (6,7))) (.skip (.leaf (.localFail 5)))) (.collision (4,5)))) (.collision (2,3))) (.fork (.fork (.demand ((3,12),(8,17))) (.collision (3,4))) (.collision (2,3)))) (.fork (.fork (.fork (.demand ((3,12),(8,17))) (.fork (.skip (.skip (.leaf (.arcFail (5,8))))) (.collision (0,1)))) (.collision (2,3))) (.fork (.fork (.demand ((3,12),(8,17)))
  (.collision (1,2))) (.collision (1,2))))) (.collision (1,2)))) (.collision (2,3))) (.collision (8,0)))) (.fork (.demand ((9,13),(11,15))) (.collision (4,5)))) (.fork (.fork (.demand ((9,13),(11,15))) (.collision (2,3))) (.collision (3,4)))) (.fork (.skip (.fork (.demand ((9,13),(11,15))) (.collision (0,1)))) (.collision (0,1))))) (.collision (6,15))) (.collision (4,5))) (.collision (2,3))) (.skip (.skip (.skip (.skip (.skip (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (0,1))) (.collision (0,1))) (.collision (0,1)))))))))) (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (7,8))) (.fork (.demand ((9,13),(11,15))) (.collision (4,5)))) (.collision (3,4))) (.collision (8,0)))) (.collision (6,7))) (.collision
  (3,4))) (.collision (2,3))) (.collision (7,8))))) (.collision (2,3))) (.skip (.skip (.skip (.fork (.fork (.fork (.fork (.skip (.fork (.fork (.fork (.fork (.demand ((9,13),(11,15))) (.collision (4,5))) (.collision (3,4))) (.collision (2,3))) (.collision (4,5)))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3))) (.collision (2,3)))))))) (.collision (2,3))) (.collision (9,13))) (.collision (2,3))) (.collision (18,16)))) (.collision (5,6)))) (.collision (1,2))) (.collision (0,9))) (.collision (2,3))))
theorem reqs3_ok_357 : reqs3_357.all (threeReqValid C9NineThree.f357)=true := by decide +kernel
theorem tree3_ok_357 : checkThreeTree C9NineThree.f357 (C9NineThree.data C9NineThree.f357)
    reqs3_357 tree3_357 (unorderedPairs (List.range (C9NineThree.P C9NineThree.f357)))
    (start (C9NineThree.data C9NineThree.f357))=true := by decide +kernel
#print axioms reqs3_ok_357
#print axioms tree3_ok_357
def threeShard21 : List C9NineThree.Frame := [C9NineThree.f340,C9NineThree.f341,C9NineThree.f342,C9NineThree.f343,C9NineThree.f344,C9NineThree.f345,C9NineThree.f346,C9NineThree.f347,C9NineThree.f348,C9NineThree.f349,C9NineThree.f350,C9NineThree.f351,C9NineThree.f352,C9NineThree.f353,C9NineThree.f354,C9NineThree.f355,C9NineThree.f356,C9NineThree.f357]
theorem certThreeShard21 (f : C9NineThree.Frame) (h : f∈threeShard21) :
    ∃ reqs c,reqs.all (threeReqValid f)=true ∧
      checkThreeTree f (C9NineThree.data f) reqs c
        (unorderedPairs (List.range (C9NineThree.P f))) (start (C9NineThree.data f))=true := by
  simp only [threeShard21,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst f; exact ⟨reqs3_340,tree3_340,reqs3_ok_340,tree3_ok_340⟩
  · subst f; exact ⟨reqs3_341,tree3_341,reqs3_ok_341,tree3_ok_341⟩
  · subst f; exact ⟨reqs3_342,tree3_342,reqs3_ok_342,tree3_ok_342⟩
  · subst f; exact ⟨reqs3_343,tree3_343,reqs3_ok_343,tree3_ok_343⟩
  · subst f; exact ⟨reqs3_344,tree3_344,reqs3_ok_344,tree3_ok_344⟩
  · subst f; exact ⟨reqs3_345,tree3_345,reqs3_ok_345,tree3_ok_345⟩
  · subst f; exact ⟨reqs3_346,tree3_346,reqs3_ok_346,tree3_ok_346⟩
  · subst f; exact ⟨reqs3_347,tree3_347,reqs3_ok_347,tree3_ok_347⟩
  · subst f; exact ⟨reqs3_348,tree3_348,reqs3_ok_348,tree3_ok_348⟩
  · subst f; exact ⟨reqs3_349,tree3_349,reqs3_ok_349,tree3_ok_349⟩
  · subst f; exact ⟨reqs3_350,tree3_350,reqs3_ok_350,tree3_ok_350⟩
  · subst f; exact ⟨reqs3_351,tree3_351,reqs3_ok_351,tree3_ok_351⟩
  · subst f; exact ⟨reqs3_352,tree3_352,reqs3_ok_352,tree3_ok_352⟩
  · subst f; exact ⟨reqs3_353,tree3_353,reqs3_ok_353,tree3_ok_353⟩
  · subst f; exact ⟨reqs3_354,tree3_354,reqs3_ok_354,tree3_ok_354⟩
  · subst f; exact ⟨reqs3_355,tree3_355,reqs3_ok_355,tree3_ok_355⟩
  · subst f; exact ⟨reqs3_356,tree3_356,reqs3_ok_356,tree3_ok_356⟩
  · subst f; exact ⟨reqs3_357,tree3_357,reqs3_ok_357,tree3_ok_357⟩
#print axioms certThreeShard21
end C9Collision
