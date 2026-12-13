/-! The rank-three subproblem, on 81 truth values. Arguments of P are the
target column and the labels selected in the three rows. -/
namespace Paving
abbrev I := Fin 3
abbrev Table := I → I → I → I → Prop

def turn (P : Table) (m d x y z : I) : Prop :=
  match d.val with
  | 0 => P m x y z
  | 1 => P m z x y
  | _ => P m y z x

structure Rules (P : Table) : Prop where
  cover : ∀ d y z, ¬turn P d d 0 y z → ¬turn P d d 1 y z → ¬turn P d d 2 y z → False
  rect : ∀ m d x y z u v, x ≠ u → y ≠ v →
    ¬turn P m d x y z → ¬turn P m d u y z → ¬turn P m d x v z → turn P m d u v z → False
  cross : ∀ m d x u y v z w, x ≠ u → y ≠ v → z ≠ w →
    ¬turn P m d x y z → ¬turn P m d u y z → ¬turn P m d x v w →
    ¬turn P m d u v w → turn P m d x y w → False

def distinct (a b c : I) := a ≠ b ∧ a ≠ c ∧ b ≠ c
instance (a b c : I) : Decidable (distinct a b c) := by unfold distinct; infer_instance

def Blocked (P : Table) :=
  ∀ a b c d e f g h i, distinct a b c → distinct d e f → distinct g h i →
    P 0 a d g → P 1 b e h → P 2 c f i → False
end Paving
