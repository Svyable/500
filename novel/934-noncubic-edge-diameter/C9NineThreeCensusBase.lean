/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Explicit finite three-direct census. -/
module
public import C9NineThreeFrames
@[expose] public section
namespace C9NineThree
open C9Loss4
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def coverCore (es : List Edge) : Bool :=
  let candidates := frames.filter (fun f=>f.direct==es)
  ((generatedShared es).filter frameGood).all (fun f=>candidates.any (sameFrame f))

theorem direct_coverage : directCores.all (fun es=>listedCores.contains es)=true := by decide +kernel

#print axioms direct_coverage
end C9NineThree
