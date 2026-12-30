/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Reduced full-predicate census for actual canonical core 5. -/
module
public import C9NineThreePrunedCoverage
@[expose] public section
namespace C9NineThree
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem prunedCore5_matches : prunedCoreMatches dc5 [f24,f25,f26,f27,f28,f29,f30,f31,f32,f33,f34,f35]=true := by decide +kernel
#print axioms prunedCore5_matches
end C9NineThree
