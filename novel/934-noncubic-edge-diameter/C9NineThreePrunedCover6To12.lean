/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Reduced full-predicate census for canonical direct cores six through twelve. -/
module
public import C9NineThreePrunedCoverage
@[expose] public section
namespace C9NineThree
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem prunedCore6_matches : prunedCoreMatches dc6 []=true := by decide +kernel
#print axioms prunedCore6_matches
theorem prunedCore7_matches : prunedCoreMatches dc7 [f36]=true := by decide +kernel
#print axioms prunedCore7_matches
theorem prunedCore8_matches : prunedCoreMatches dc8 [f37]=true := by decide +kernel
#print axioms prunedCore8_matches
theorem prunedCore9_matches : prunedCoreMatches dc9 [f38,f39]=true := by decide +kernel
#print axioms prunedCore9_matches
theorem prunedCore10_matches : prunedCoreMatches dc10 [f40,f41,f42,f43,f44,f45,f46,f47,f48,f49,f50,f51,f52]=true := by decide +kernel
#print axioms prunedCore10_matches
theorem prunedCore11_matches : prunedCoreMatches dc11 []=true := by decide +kernel
#print axioms prunedCore11_matches
theorem prunedCore12_matches : prunedCoreMatches dc12 [f53,f54,f55,f56,f57,f58,f59,f60,f61,f62,f63,f64,f65]=true := by decide +kernel
#print axioms prunedCore12_matches
end C9NineThree
