/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
All 417 checked three-direct frame certificates, after individual kernel gates. -/
module
public import C9ThreeDemandFrames0
public import C9ThreeDemandFrames1
public import C9ThreeDemandFrames2
public import C9ThreeDemandFrames3
public import C9ThreeDemandFrames4
public import C9ThreeDemandFrames5
public import C9ThreeDemandFrames6
public import C9ThreeDemandFrames7
public import C9ThreeDemandFrames8
public import C9ThreeDemandFrames9
public import C9ThreeDemandFrames10
public import C9ThreeDemandFrames11
public import C9ThreeDemandFrames12
public import C9ThreeDemandFrames13
public import C9ThreeDemandFrames14
public import C9ThreeDemandFrames15
public import C9ThreeDemandFrames16
public import C9ThreeDemandFrames17
public import C9ThreeDemandFrames18
public import C9ThreeDemandFrames19
public import C9ThreeDemandFrames20
public import C9ThreeDemandFrames21
public import C9ThreeDemandFrames22
public import C9ThreeDemandFrames23
public import C9ThreeDemandFrames24
public import C9ThreeDemandFrames25
public import C9ThreeDemandFrames26
public import C9ThreeDemandFrames27
public import C9ThreeDemandFrames28
public import C9ThreeDemandFrames29
public import C9ThreeDemandFrames30
public import C9ThreeDemandFrames31
@[expose] public section
namespace C9Collision
open C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem certificates417 (f : C9NineThree.Frame) (h : f∈C9NineThree.frames) :
    ∃ reqs c,reqs.all (threeReqValid f)=true ∧
      checkThreeTree f (C9NineThree.data f) reqs c
        (unorderedPairs (List.range (C9NineThree.P f))) (start (C9NineThree.data f))=true := by
  change f∈(threeShard0++threeShard1++threeShard2++threeShard3++threeShard4++threeShard5++threeShard6++threeShard7++threeShard8++threeShard9++threeShard10++threeShard11++threeShard12++threeShard13++threeShard14++threeShard15++threeShard16++threeShard17++threeShard18++threeShard19++threeShard20++threeShard21++threeShard22++threeShard23++threeShard24++threeShard25++threeShard26++threeShard27++threeShard28++threeShard29++threeShard30++threeShard31) at h
  simp only [List.mem_append] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact certThreeShard0 f h
  · exact certThreeShard1 f h
  · exact certThreeShard2 f h
  · exact certThreeShard3 f h
  · exact certThreeShard4 f h
  · exact certThreeShard5 f h
  · exact certThreeShard6 f h
  · exact certThreeShard7 f h
  · exact certThreeShard8 f h
  · exact certThreeShard9 f h
  · exact certThreeShard10 f h
  · exact certThreeShard11 f h
  · exact certThreeShard12 f h
  · exact certThreeShard13 f h
  · exact certThreeShard14 f h
  · exact certThreeShard15 f h
  · exact certThreeShard16 f h
  · exact certThreeShard17 f h
  · exact certThreeShard18 f h
  · exact certThreeShard19 f h
  · exact certThreeShard20 f h
  · exact certThreeShard21 f h
  · exact certThreeShard22 f h
  · exact certThreeShard23 f h
  · exact certThreeShard24 f h
  · exact certThreeShard25 f h
  · exact certThreeShard26 f h
  · exact certThreeShard27 f h
  · exact certThreeShard28 f h
  · exact certThreeShard29 f h
  · exact certThreeShard30 f h
  · exact certThreeShard31 f h

#print axioms certificates417
end C9Collision
