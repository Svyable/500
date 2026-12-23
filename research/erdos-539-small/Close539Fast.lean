/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import RankCNF539
import Cert539
open Sat Erdos539CNF
open Lean Elab Term
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Erdos539Exact
elab "get_certificate_formula" : command => Command.liftTermElabM do
  let info ← getConstInfo ``Erdos539Certificate.proof
  let ctx := info.type.appFn!.appArg!
  let n := (← getCurrNamespace) ++ Name.mkSimple "certFormula"
  addDecl <| Declaration.defnDecl {
    name := n
    levelParams := []
    type := mkConst ``Sat.Fmla
    value := ctx
    hints := .regular 0
    safety := .safe }
get_certificate_formula
deriving instance DecidableEq for Sat.Literal
instance : DecidableEq Sat.Clause := inferInstanceAs (DecidableEq (List Sat.Literal))
theorem exact_formula : certFormula = formula := by decide +kernel
theorem cnf_unsat : Fmla.proof formula [] := by
  rw [← exact_formula]
  exact Erdos539Certificate.proof

theorem no_model (s : Model) : False :=
  cnf_unsat (valuation s) (satisfies s)

#print axioms exact_formula
#print axioms cnf_unsat
#print axioms no_model
end Erdos539Exact
