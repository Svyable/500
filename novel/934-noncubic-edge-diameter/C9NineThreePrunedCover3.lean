/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Reduced full-predicate census for actual canonical core 3. -/
module
public import C9NineThreePrunedCoverage
@[expose] public section
namespace C9NineThree
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem prunedCore3_matches : prunedCoreMatches dc3 []=true := by decide +kernel
#print axioms prunedCore3_matches
end C9NineThree
