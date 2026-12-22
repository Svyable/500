import Spec
namespace Stitch
def Unbounded : Prop := ∀ K : Nat, ∃ h : Nat, 0<h ∧
  ∀ t : Nat, h ≤ t →
  let b := K+1
  let q := 2*t-1
  let m := size b q
  let es := added b q (width b*t)
  Grace (2*m-1) (graph (flat b q)) (lab (flat b q)) ∧
  (∃ f, Grace (2*m) es f) ∧
  (∀ f, Grace (2*m) es f → K < (edits m f).length)
end Stitch
