/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Compare
public import RamseyScale

@[expose] public section

namespace FCReference.Erdos1015

theorem ramsey_scale {t : ℕ} (ht : 3 ≤ t) :
    let D := SimpleGraph.classicalRamsey t t
    let H := sInf {n | ∀ m ≥ n, f t m = erdos_1015.answer t m}
    D ≤ H ∧ H ≤ (6 * (64 * (2*t)^2 + 1) *
      ((t^2 + 2*t) * (t^2 + t*(2*t*(2*t+1)^2)) + t + 4) + 3) * D :=
  _root_.Erdos1015.onset_ramsey_scale ht

end FCReference.Erdos1015

#print axioms FCReference.Erdos1015.ramsey_scale
