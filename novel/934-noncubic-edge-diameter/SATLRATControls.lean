/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Std.Tactic.BVDecide.LRAT.Checker

namespace Erdos934Subcubic.SATControls
open Std.Sat Std.Tactic.BVDecide.LRAT
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def conflictingUnits : CNF Nat :=
  ⟨#[.ofLiterals [(0,true)],.ofLiterals [(0,false)]]⟩

def consistentUnits : CNF Nat :=
  ⟨#[.ofLiterals [(0,true)],.ofLiterals [(0,true)]]⟩

def twoUnitProof : Array IntAction := #[.addEmpty 3 #[1,2]]

/-- Tiny actual LRAT acceptance check, evaluated by the kernel. -/
theorem positive_control : check twoUnitProof conflictingUnits = true := by decide +kernel

theorem positive_unsat : conflictingUnits.Unsat :=
  check_sound twoUnitProof conflictingUnits positive_control

/-- Mutating one input unit leaves a satisfiable formula. The same
certificate must be rejected. -/
theorem negative_control : check twoUnitProof consistentUnits = false := by decide +kernel

/-- Explicit satisfiability witness for the negative control. -/
theorem negative_sat : CNF.Sat (fun _ => true) consistentUnits := by
  change CNF.eval (fun (_ : Nat) => true) consistentUnits = true
  decide +kernel

#print axioms positive_control
#print axioms positive_unsat
#print axioms negative_control
#print axioms negative_sat
end Erdos934Subcubic.SATControls
