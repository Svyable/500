import Pairs.Base
namespace ProofAtlas500.Heilbronn
def Rigid (p q : Int × Int) : Prop :=
  ∀ x y u v d : Int, 0 < d →
    0 ≤ x → x ≤ 6*d → 0 ≤ y → y ≤ 9*d →
    0 ≤ u → u ≤ 6*d → 0 ≤ v → v ≤ 9*d →
    nineSafe p q x y d → nineSafe p q u v d → (x ≠ u ∨ y ≠ v) →
    joint p q x y u v d →
    (x = p.1*d ∧ y = p.2*d ∧ u = q.1*d ∧ v = q.2*d) ∨
    (x = q.1*d ∧ y = q.2*d ∧ u = p.1*d ∧ v = p.2*d)

theorem flip {p q} (r : Rigid p q) : Rigid q p := by
  intro x y u v d hd xl xh yl yh ul uh vl vh s t ne both
  exact Or.symm (r x y u v d hd xl xh yl yh ul uh vl vh
    (fun a ha b hb ap bp aq bq => s a ha b hb aq bq ap bp)
    (fun a ha b hb ap bp aq bq => t a ha b hb aq bq ap bp)
    ne (fun a ha ap aq => both a ha aq ap))
end ProofAtlas500.Heilbronn
