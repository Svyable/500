/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Reduced full-predicate census for actual canonical core 1. -/
module
public import C9NineThreePrunedCoverage
@[expose] public section
namespace C9NineThree
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem prunedCore1_matches : prunedCoreMatches dc1 [f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12]=true := by decide +kernel
#print axioms prunedCore1_matches
end C9NineThree
