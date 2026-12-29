/- Copyright 2026 Sven Hardy Benson. SPDX-License-Identifier: Apache-2.0 -/
module
public import C9Loss4Semantics
@[expose] public section
namespace C9Loss4
/-- The Data graph projection is exactly the committed finite core. -/
theorem frameData_core_eq (f : Frame) : (frameData f).g=core f := by simp only [frameData]
#print axioms frameData_core_eq
end C9Loss4
