/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ScaleCompare
public import Growth

@[expose] public section

open Filter
open scoped Topology

namespace FCReference.Erdos1015
theorem onset_root_ratio :
    Tendsto (fun t : ℕ =>
      ((↑(sInf {n : ℕ | ∀ m ≥ n, f t m = erdos_1015.answer t m}) : ℝ) /
        (SimpleGraph.classicalRamsey t t : ℝ)) ^ (1 / (t : ℝ)))
      atTop (𝓝 1) := _root_.Erdos1015.onset_root_ratio
end FCReference.Erdos1015

#print axioms FCReference.Erdos1015.erdos_1015
#print axioms FCReference.Erdos1015.erdos_1015.variants.linear
#print axioms FCReference.Erdos1015.erdos_1015.variants.root
#print axioms FCReference.Erdos1015.erdos_1015.variants.upper
#print axioms FCReference.Erdos1015.ramsey_scale
#print axioms FCReference.Erdos1015.onset_root_ratio
