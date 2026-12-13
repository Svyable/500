import Std

/-! Goldberg's eleven points, in units of 1/6 horizontally and 1/9 vertically.
    The unsigned determinant is 108 times the Euclidean triangle area. -/
namespace ProofAtlas500.Heilbronn

def points : List (Int × Int) :=
  [(2,0), (4,0), (0,2), (6,2), (2,4), (4,4), (0,6), (6,6), (3,7), (1,9), (5,9)]

def det (a b c : Int × Int) : Int :=
  (b.1 - a.1) * (c.2 - a.2) - (c.1 - a.1) * (b.2 - a.2)

def areasFrom (a : Int × Int) : List (Int × Int) → List Nat
  | [] => []
  | b :: bs => bs.map (fun c => (det a b c).natAbs) ++ areasFrom a bs

def areas : List (Int × Int) → List Nat
  | [] => []
  | a :: rest => areasFrom a rest ++ areas rest

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem goldberg :
    points.length = 11 ∧ points.Nodup ∧
    (∀ p ∈ points, 0 ≤ p.1 ∧ p.1 ≤ 6 ∧ 0 ≤ p.2 ∧ p.2 ≤ 9) ∧
    (areas points).length = 165 ∧ (areas points).min? = some 4 ∧
    (areas points).count 4 = 28 := by
  decide +kernel

#print axioms goldberg
end ProofAtlas500.Heilbronn
