/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Reduced full-predicate census for canonical direct cores thirteen through eighteen. -/
module
public import C9NineThreePrunedCoverage
@[expose] public section
namespace C9NineThree
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem prunedCore13_matches : prunedCoreMatches dc13 []=true := by decide +kernel
#print axioms prunedCore13_matches
theorem prunedCore14_matches : prunedCoreMatches dc14 [f66,f67,f68]=true := by decide +kernel
#print axioms prunedCore14_matches
theorem prunedCore15_matches : prunedCoreMatches dc15 [f69,f70,f71,f72,f73,f74,f75,f76,f77,f78,f79]=true := by decide +kernel
#print axioms prunedCore15_matches
theorem prunedCore16_matches : prunedCoreMatches dc16 []=true := by decide +kernel
#print axioms prunedCore16_matches
theorem prunedCore17_matches : prunedCoreMatches dc17 [f80]=true := by decide +kernel
#print axioms prunedCore17_matches
theorem prunedCore18_matches : prunedCoreMatches dc18 [f81,f82,f83,f84,f85,f86,f87,f88,f89,f90,f91,f92,f93,f94,f95,f96,f97,f98,f99,f100,f101,f102,f103,f104,f105,f106,f107,f108,f109,f110,f111,f112,f113,f114,f115,f116,f117,f118,f119,f120,f121,f122,f123,f124,f125,f126]=true := by decide +kernel
#print axioms prunedCore18_matches
end C9NineThree
