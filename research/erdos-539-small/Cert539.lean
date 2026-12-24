/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import Mathlib.Tactic.Sat.FromLRAT
open Lean Elab Term
open Mathlib.Tactic
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
elab "raw_lrat " n:ident ppSpace cnf:term:max ppSpace lrat:term:max : command => do
  let name := (← getCurrNamespace) ++ n.getId
  Command.liftTermElabM do
    let cnf ← unsafe evalTerm String (mkConst ``String) cnf
    let lrat ← unsafe evalTerm String (mkConst ``String) lrat
    let (_,ctx,_,proof) ← Sat.fromLRATAux cnf lrat name
    let type := mkApp2 (mkConst ``Sat.Fmla.proof) ctx (Sat.buildClause #[])
    addDecl <| Declaration.thmDecl { name,levelParams := [],type,value := proof }
namespace Erdos539Certificate
raw_lrat proof (include_str "e539cert/input.cnf") (include_str "e539cert/proof.lrat")
#print axioms proof
end Erdos539Certificate
