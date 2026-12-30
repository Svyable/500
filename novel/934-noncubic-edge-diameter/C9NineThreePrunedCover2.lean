/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Reduced full-predicate census for actual canonical core 2. -/
module
public import C9NineThreePrunedCoverage
@[expose] public section
namespace C9NineThree
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem prunedCore2_matches : prunedCoreMatches dc2 [f13,f14,f15,f16,f17,f18,f19,f20]=true := by decide +kernel
#print axioms prunedCore2_matches
end C9NineThree
