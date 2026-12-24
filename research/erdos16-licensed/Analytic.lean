/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bridge
public import LicensedEnergy

@[expose] public section

namespace Escape

theorem energy : Energy := LicensedRomanoff.energy

theorem rowEnergy : RowEnergy := LicensedRomanoff.rowEnergy

theorem supply : Supply := LicensedRomanoff.supply

end Escape

#print axioms Escape.energy
#print axioms Escape.rowEnergy
#print axioms Escape.supply
