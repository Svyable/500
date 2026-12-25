/-
Adapted from Lean v4.19.0, Lean/Elab/Tactic/BVDecide/Frontend/BVDecide.lean.
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0. Original author Henrik Böving.
The sole proof-checking change is kernel reduction via reflexivity.
-/
import Lean.Elab.Tactic.BVDecide.Frontend.BVDecide

open Lean Elab Tactic Meta
open Lean.Elab.Tactic.BVDecide
open Lean.Elab.Tactic.BVDecide.Frontend
open Std.Sat
open Std.Tactic.BVDecide
open Std.Tactic.BVDecide.Reflect

namespace Erdos600.KernelBV

/-- The parsed certificate is checked directly, eliminating string parsing from kernel reduction. -/
theorem unsat_of_checked_actions (bv : BVLogicalExpr) (proof : Array LRAT.IntAction)
    (h : LRAT.check proof (AIG.toCNF bv.bitblast.relabelNat) = true) : bv.Unsat := by
  apply BVLogicalExpr.unsat_of_bitblast
  rw [← AIG.Entrypoint.relabelNat_unsat_iff, ← AIG.toCNF_equisat]
  exact LRAT.check_sound _ _ h

private def actionExpr : LRAT.IntAction → Expr
  | .addEmpty i hs => mkAppN (mkConst ``LRAT.Action.addEmpty [Level.zero, Level.zero])
      #[toTypeExpr (Array Int),toTypeExpr Nat,toExpr i,toExpr hs]
  | .addRup i c hs => mkAppN (mkConst ``LRAT.Action.addRup [Level.zero, Level.zero])
      #[toTypeExpr (Array Int),toTypeExpr Nat,toExpr i,toExpr c,toExpr hs]
  | .addRat i c p hs rs => mkAppN (mkConst ``LRAT.Action.addRat [Level.zero, Level.zero])
      #[toTypeExpr (Array Int),toTypeExpr Nat,toExpr i,toExpr c,toExpr p,toExpr hs,toExpr rs]
  | .del ids => mkAppN (mkConst ``LRAT.Action.del [Level.zero, Level.zero])
      #[toTypeExpr (Array Int),toTypeExpr Nat,toExpr ids]

private instance : ToExpr LRAT.IntAction where
  toExpr := actionExpr
  toTypeExpr := mkConst ``LRAT.IntAction

private def checkedReflection (cert : LratCert) (ctx : TacticContext)
    (res : ReflectionResult) : MetaM Expr := do
  let add (name : Name) (value type : Expr) : CoreM Unit :=
    addAndCompile <| .defnDecl {
      name := name, levelParams := [], type := type, value := value,
      hints := .abbrev, safety := .safe }
  add ctx.exprDef res.expr (mkConst ``BVLogicalExpr)
  let .ok actions := LRAT.parseLRATProof cert.toUTF8 | throwError "certificate parse failed"
  add ctx.certDef (toExpr actions) (toTypeExpr (Array LRAT.IntAction))
  let e := mkConst ctx.exprDef
  let c := mkConst ctx.certDef
  let fn ← mkAppM ``BVLogicalExpr.bitblast #[e]
  let rel ← mkAppM ``AIG.Entrypoint.relabelNat #[fn]
  let cnf ← mkAppM ``AIG.toCNF #[rel]
  add ctx.reflectionDef (mkApp2 (mkConst ``LRAT.check) c cnf) (mkConst ``Bool)
  let type ← mkEq (mkConst ctx.reflectionDef) (toExpr true)
  -- The external solver's result is not accepted by oracle. This declaration
  -- is accepted only when its entire LRAT verification reduces in the kernel.
  let checked ← withOptions (Elab.async.set · false) do
    mkAuxLemma [] type (← mkEqRefl (toExpr true))
  return mkApp3 (mkConst ``unsat_of_checked_actions) e c (mkConst checked)

private def kernelProver (ctx : TacticContext) : UnsatProver :=
  fun goal res atoms => do
    let entry ← IO.lazyPure (fun _ => res.bvExpr.bitblast)
    let aigSize := entry.aig.decls.size
    let (cnf,map) ← IO.lazyPure (fun _ =>
      let (entry,map) := entry.relabelNat'
      (AIG.toCNF entry,map))
    match ← runExternal cnf ctx.solver ctx.lratPath ctx.config.trimProofs
        ctx.config.timeout ctx.config.binaryProofs with
    | .ok cert =>
      let proof ← checkedReflection cert ctx res
      return .ok ⟨proof,cert⟩
    | .error assignment =>
      let equations := reconstructCounterExample map assignment aigSize atoms
      return .error {goal, unusedHypotheses := res.unusedHypotheses, equations}

elab "kernel_bv_decide" : tactic => do
  IO.FS.withTempFile fun _ filename => do
    let ctx ← TacticContext.new filename {timeout := 120}
    liftMetaFinishingTactic fun g => do
      let g? ← Normalize.bvNormalize g ctx.config
      let some g := g? | return
      match ← closeWithBVReflection g (kernelProver ctx) with
      | .ok _ => pure ()
      | .error ce =>
        ce.goal.withContext do
          throwError (← explainCounterExampleQuality ce)

/-- Nontrivial bitvector relation, checked by the actual kernel. -/
theorem kernel_example (x y : BitVec 8) (h : x + y = 0) (hx : x=1) :
    y = 255 := by
  kernel_bv_decide

#print axioms kernel_example

end Erdos600.KernelBV
