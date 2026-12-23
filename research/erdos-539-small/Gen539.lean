/-
Copyright 2026 Sven Hardy Benson.
Released under Apache 2.0 license as described in the repository LICENSE.
-/
import RankCNF539
open Sat Erdos539CNF
def renderLit : Literal → String
  | .pos n => toString (n+1)
  | .neg n => "-" ++ toString (n+1)
def renderFmla (f : Fmla) : String :=
  "p cnf 836 " ++ toString f.length ++ "\n" ++
  String.join (f.map fun cl => String.intercalate " " (cl.map renderLit) ++ " 0\n")
def main : IO Unit := IO.FS.writeFile "e539cert/lean.cnf" (renderFmla formula)
