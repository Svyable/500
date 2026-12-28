import Lean
import Above
import Saturation
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Std}] {}
  let full ← importModules #[{module := `Above}, {module := `Saturation}] {}
  let mut decls := ({} : Std.HashMap Name ConstantInfo)
  for (n,ci) in full.constants do
    if let some idx := full.getModuleIdxFor? n then
      unless [`Packing, `Count, `Clone, `Tensor, `Gap, `Ladder, `Grid, `Above, `Saturation].contains full.header.moduleNames[idx.toNat]! do continue
      if ci.isUnsafe || ci.isPartial then continue
      if let .axiomInfo _ := ci then throw <| IO.userError s!"unexpected axiom {n}"
      decls := decls.insert n ci
  let checked ← base.replay decls
  for n in [`Erdos600.offset_density, `Erdos600.simultaneous, `Erdos600.gap_or_density, `Erdos600.gap_of_sparse, `Erdos600.gain_classification, `Erdos600.gain_sharp, `Erdos600.above_quarter_deficit, `Erdos600.above_quarter_wall, `Erdos600.Saturation.repair_criterion, `Erdos600.Saturation.k4_no_free_repair] do
    unless checked.contains n do throw <| IO.userError s!"missing {n}"
  IO.println "Kernel replay passed"
