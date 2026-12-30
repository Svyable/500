/- Copyright (c) 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0
Exact three-direct single-core census certificate. -/
module
public import C9NineThreeCensusBase
@[expose] public section
namespace C9NineThree
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem cover28 : coverCore dc28=true := by decide +kernel
#print axioms cover28
end C9NineThree
