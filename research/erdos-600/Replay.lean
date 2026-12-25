import Lean
import Above
import ResidueFour
import OddPage
import Seventeen
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Std}] {}
  let full ← importModules #[{module := `Above}, {module := `ResidueFour}, {module := `OddPage}, {module := `Seventeen}] {}
  let mut decls := ({} : Std.HashMap Name ConstantInfo)
  for (n,ci) in full.constants do
    if let some idx := full.getModuleIdxFor? n then
      unless [`Packing, `Count, `Clone, `Tensor, `Gap, `Ladder, `Grid, `Above, `ResidueFour, `OddPage, `Seventeen].contains full.header.moduleNames[idx.toNat]! do continue
      if ci.isUnsafe || ci.isPartial then continue
      if let .axiomInfo _ := ci then throw <| IO.userError s!"unexpected axiom {n}"
      decls := decls.insert n ci
  let checked ← base.replay decls
  for n in [`Erdos600.offset_density, `Erdos600.simultaneous, `Erdos600.gap_or_density, `Erdos600.gap_of_sparse, `Erdos600.gain_classification, `Erdos600.gain_sharp, `Erdos600.above_quarter_deficit, `Erdos600.above_quarter_wall, `Erdos600.residue_four_exact, `Erdos600.OddPage.odd_degree_four_budget, `Erdos600.OddPage.seventeen_four_variance, `Erdos600.OddPage.odd_degree_page_budget, `Erdos600.OddPage.odd_arc_envelope, `Erdos600.quarter_eleven_exact, `Erdos600.Seventeen.triangle_cap, `Erdos600.Seventeen.graph_profile, `Erdos600.Seventeen.mantel, `Erdos600.Seventeen.high_free, `Erdos600.Seventeen.heavy_pair_page, `Erdos600.Seventeen.cut_balance, `Erdos600.Seventeen.high_mantel, `Erdos600.Seventeen.no_three_sevens, `Erdos600.Seventeen.no_elevens, `Erdos600.Seventeen.no_small_tens, `Erdos600.Seventeen.local_cross_pages, `Erdos600.Seventeen.perfect_degree, `Erdos600.Seventeen.perfect_high_degree, `Erdos600.Lower.loss_covers_missing, `Erdos600.Lower.triangle_binary_charge, `Erdos600.Seventeen.perfect_core_shape, `Erdos600.Seventeen.no_perfect_profile, `Erdos600.Seventeen.no_mixed_six, `Erdos600.Seventeen.no_single_seven, `Erdos600.Seventeen.no_three_tens, `Erdos600.Seventeen.near_bipartite, `Erdos600.Seventeen.near_core_support, `Erdos600.Seventeen.no_twelve_nines, `Erdos600.Seventeen.no_mixed_four, `Erdos600.Seventeen.seventeen_no_realized, `Erdos600.quarter_seventeen_exact] do
    unless checked.contains n do throw <| IO.userError s!"missing {n}"
  IO.println "Kernel replay passed"
