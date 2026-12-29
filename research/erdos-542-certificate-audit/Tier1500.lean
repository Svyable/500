module
public import Erdos542.Cert

@[expose] public section
namespace Erdos542.Cert.Audit

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Actual first production DE harmonic accumulator. This is only a stage
of checkDE; its delta sweep and further checks remain separate obligations. -/
theorem first_DE_harmonic_exact :
    accumMuHarm (buildMu 1500) (1 <<< 52) 1499 1 0 0 0 0 =
      some ((-1352378506993 : Int), (-1352378506080 : Int), (456 : Nat), (459 : Nat)) := by
  decide

end Erdos542.Cert.Audit
