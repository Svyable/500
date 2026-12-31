/-
Independent source-only comparison with pinned native Formal Conjectures.
This file runs in its own native Lean 4.36.0 project, not McKenna's 4.37.0.
-/
module

public import FormalConjectures.ErdosProblems.«112»
public import BridgeCommon112

/-! The common FC-style number is definitionally identical to the native FC number. -/

@[expose] public section

namespace Ramsey112Bridge

/-- The exact native definition is the common predicate. -/
theorem native_property (n m N : ℕ) :
    property n m N = Erdos112.ErdosRadoProperty n m N := rfl

/-- The exact native FC directed Ramsey number is the common number. -/
theorem native_ramsey (n m : ℕ) : ramsey n m = Erdos112.dirRamsey n m := rfl

end Ramsey112Bridge
