import Lean.Elab.Term
import Core
namespace Matching
open Lean Elab Term
-- The elaborator supplies a shared expression. The kernel checks all
-- index equalities, including the arithmetic at every edge.
elab "readGame " data:str : term => do
  let mut nodes : Array (Nat × Expr) := #[]
  for line in data.getString.splitOn "\n" do
    if line.isEmpty then continue
    let row := (line.splitOn " ").map String.toNat!
    let mut e := Lean.mkConst ``z
    let mut s := 0
    match row with
    | [0] => pure ()
    | 1 :: mass :: skip :: moves =>
      let (v, b) := nodes[skip]!
      s := v
      e := b
      for j in moves do
        let (t,c) := nodes[j]!
        e := mkApp5 (Lean.mkConst ``move) (mkNatLit mass) (mkNatLit s) (mkNatLit t) e c
        s := max s (mass+t)
    | 2 :: pairs =>
      if pairs.length % 2 != 0 then throwError "odd row"
      let p := pairs.toArray
      for i in [:pairs.length / 2] do
        let (v,b) := nodes[p[2*i]!]!
        let m := p[2*i+1]!
        let c := if m == 1 then b else mkApp3 (Lean.mkConst ``mul) (mkNatLit m) (mkNatLit v) b
        e := mkApp4 (Lean.mkConst ``add) (mkNatLit s) (mkNatLit (m*v)) e c
        s := s + m*v
    | _ => throwError "bad row"
    nodes := nodes.push (s,e)
  return nodes.back!.2
end Matching
