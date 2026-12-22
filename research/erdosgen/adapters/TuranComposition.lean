import Spine
import Erdos713Adapter

open Filter
open SimpleGraph
noncomputable section
open scoped Classical
open Erdos713Adapter

namespace ErdosGen

-- Explicitly carry the graph and the constants: two claims with the same label
-- are not composable unless their definitions and hypotheses match.
structure TuranState where
  q : Nat
  graph : SimpleGraph (Fin q)
  exponent : ℝ
  coefficient : ℝ

def TuranWitness : Port where
  State := TuranState
  admissible s := s.graph.IsBipartite ∧ 2 ≤ s.graph.edgeFinset.card ∧
    s.exponent ∈ Set.Ico 1 2 ∧ 0 < s.coefficient ∧ Irrational s.exponent ∧
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n s.graph : ℝ))
      (fun n : ℕ => s.coefficient * (n : ℝ) ^ s.exponent)

def Refutes713II : Port := ⟨Unit, fun _ => ¬ PartsII⟩

def turanToRefutation : Edge TuranWitness Refutes713II :=
  ⟨fun _ => (), fun s hs =>
    not_partsII_of_witness s.q s.graph hs.1 hs.2.1 s.exponent s.coefficient
      hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2⟩

theorem refutes_of_verified_turan_witness (s : TuranState)
    (hs : TuranWitness.admissible s) : ¬ PartsII :=
  turanToRefutation.sound s hs

theorem no_turan_witness_if_partsII (h : PartsII) :
    ∀ s, ¬ TuranWitness.admissible s :=
  no_source_of_no_target turanToRefutation (fun _ hn => hn h)

#print axioms refutes_of_verified_turan_witness
#print axioms no_turan_witness_if_partsII
end ErdosGen
