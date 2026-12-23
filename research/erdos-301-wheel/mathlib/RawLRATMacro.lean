/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic.Sat.FromLRAT
open Lean Elab Term
open Mathlib.Tactic

/-- Generate the proof on the CNF carrier, avoiding reification to thousands
of propositional variables. Every resulting theorem is checked by the kernel. -/
elab "raw_lrat " n:ident ppSpace cnf:term:max ppSpace lrat:term:max : command => do
  let name := (← getCurrNamespace) ++ n.getId
  Command.liftTermElabM do
    let cnf ← unsafe evalTerm String (mkConst ``String) cnf
    let lrat ← unsafe evalTerm String (mkConst ``String) lrat
    let (_,ctx,_,proof) ← Sat.fromLRATAux cnf lrat name
    let type := mkApp2 (mkConst ``Sat.Fmla.proof) ctx (Sat.buildClause #[])
    addDecl <| Declaration.thmDecl { name,levelParams := [],type,value := proof }
