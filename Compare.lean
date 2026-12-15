/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Adaptive

@[expose] public section

/-!
# Statement replay for Erdős 1015

Source: google-deepmind/formal-conjectures,
commit d7374a80e898669310656782dac731c1739a4665.

* FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean
* FormalConjectures/ErdosProblems/1015.lean

The two Ramsey definitions, three problem definitions and four theorem
types below are copied from the pinned sources in a fresh namespace.
Imports, comments, project-specific annotations and proofs are replaced.
Each proof uses the corresponding result directly, so the kernel checks
the independently elaborated types by definitional equality.
-/

open SimpleGraph (completeGraph)

namespace FCReference

namespace SimpleGraph

noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

end SimpleGraph

open Filter

namespace Erdos1015

local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l

def CanLeave (t n b : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ∃ P : Finset (Finset (Fin n)),
    (P : Set (Finset (Fin n))).PairwiseDisjoint id ∧
    (∀ K ∈ P, G.IsNClique t K ∨ Gᶜ.IsNClique t K) ∧
    n - (P.biUnion id).card ≤ b

noncomputable def f (t n : ℕ) : ℕ :=
  sInf {b | CanLeave t n b}

noncomputable def erdos_1015.answer (t n : ℕ) : ℕ :=
  R(t, t - 1) - 1 + (n - (R(t, t - 1) - 1)) % t

theorem erdos_1015 :
    ∀ t ≥ 3, ∀ᶠ n in atTop, f t n = erdos_1015.answer t n :=
  fun t ht => Filter.eventually_atTop.mpr ⟨t^2 * 16^t, fun _ hn =>
    _root_.Erdos1015.erdos_1015_sixteen ht hn⟩

theorem erdos_1015.variants.linear :
    ¬ ∃ C : ℝ, ∀ t ≥ 1, ∀ᶠ n in atTop, (f t n : ℝ) ≤ C * t :=
  _root_.Erdos1015.erdos_1015.variants.linear

theorem erdos_1015.variants.root :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ t : ℕ in atTop, ∀ᶠ n in atTop,
      (f t n : ℝ) ^ (1 / (t : ℝ)) ≤ 1 + ε :=
  _root_.Erdos1015.erdos_1015.variants.root

theorem erdos_1015.variants.upper :
    ∃ C : ℝ, ∀ t ≥ 1, ∀ᶠ n in atTop, (f t n : ℝ) ≤ C * 4 ^ t :=
  _root_.Erdos1015.erdos_1015.variants.upper

/-- Quantitative extension in the same definitions. -/
theorem single_exp {t n : ℕ} (ht : 3 ≤ t) (hn : t^2 * 16^t ≤ n) :
    f t n = erdos_1015.answer t n :=
  _root_.Erdos1015.erdos_1015_sixteen ht hn

/-- Independently specify the least onset and both bounds. -/
theorem quantitative_onset {t : ℕ} (ht : 3 ≤ t) :
    let h := sInf {n | ∀ m ≥ n, f t m = erdos_1015.answer t m}
    R(t,t) + 2 * ((R(t,t) - (R(t,t-1) + t)) / (t-2)) ≤ h ∧ h ≤ t^2 * 16^t :=
  _root_.Erdos1015.onset_sixteen ht

end Erdos1015

end FCReference

#print axioms FCReference.Erdos1015.erdos_1015
#print axioms FCReference.Erdos1015.erdos_1015.variants.linear
#print axioms FCReference.Erdos1015.erdos_1015.variants.root
#print axioms FCReference.Erdos1015.erdos_1015.variants.upper

#print axioms FCReference.Erdos1015.single_exp
#print axioms FCReference.Erdos1015.quantitative_onset
