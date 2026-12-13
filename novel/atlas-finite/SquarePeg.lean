/-! Atlas 381. Local chord condition on integer grids of arbitrary scale.
The error is in the cross-multiplied inequality. -/
namespace Atlas.Peg

abbrev Point := Int × Int
def cone (e : Nat) (x y : Int) := 29 * y.natAbs ≤ 70 * x.natAbs + e
def span (a b : Int) := a.natAbs + b.natAbs

/-- Both sides and both diagonals obey the chord condition. -/
def Fits (e : Nat) (a b : Int) :=
  cone e a b ∧ cone e (-b) a ∧ cone e (a-b) (a+b) ∧ cone e (a+b) (b-a)

theorem sharp_bound {e : Nat} {a b : Int} (h : Fits e a b) : span a b ≤ 239*e := by
  unfold Fits cone at h
  unfold span
  omega

theorem sharp_example : Fits 1 169 70 ∧ span 169 70 = 239 := by
  unfold Fits cone span
  decide

/-- In common integer units, every chord inside a coordinate box of
    radius delta must lie in the same double cone. -/
def Chart (S : Point → Prop) (delta e : Nat) :=
  ∀ x y u v : Int, S (x,y) → S (u,v) →
    (u-x).natAbs < delta → (v-y).natAbs < delta → cone e (u-x) (v-y)

def Square (S : Point → Prop) (x y a b : Int) :=
  0 < span a b ∧ S (x,y) ∧ S (x+a,y+b) ∧ S (x-b,y+a) ∧ S (x+a-b,y+b+a)

theorem dichotomy {S : Point → Prop} {delta e : Nat} {x y a b : Int}
    (chart : Chart S delta e) (sq : Square S x y a b) :
    delta ≤ span a b ∨ span a b ≤ 239*e := by
  by_cases small : span a b < delta
  · right
    obtain ⟨_,p,q,r,s⟩ := sq
    unfold span at small
    have side := chart _ _ _ _ p q (by omega) (by omega)
    have perp := chart _ _ _ _ p r (by omega) (by omega)
    have plus := chart _ _ _ _ p s (by omega) (by omega)
    have minus := chart _ _ _ _ r q (by omega) (by omega)
    apply sharp_bound
    unfold cone at side perp plus minus
    unfold Fits cone
    exact ⟨by omega, by omega, by omega, by omega⟩
  · left; omega

/-- The same lower scale holds on every approximant, after rescaling. -/
theorem noncollapse {S : Nat → Point → Prop} {x y a b : Nat → Int}
    {scale : Nat → Nat} (positive : ∀ n, 0 < scale n)
    {delta : Nat} (hd : 0 < delta)
    (charts : ∀ n, Chart (S n) (delta * scale n) 0)
    (squares : ∀ n, Square (S n) (x n) (y n) (a n) (b n)) :
    ∀ n, 0 < delta * scale n ∧ delta * scale n ≤ span (a n) (b n) := by
  intro n
  have := dichotomy (charts n) (squares n)
  have hp := (squares n).1
  exact ⟨Nat.mul_pos hd (positive n),by omega⟩

#print axioms sharp_bound
#print axioms sharp_example
#print axioms dichotomy
#print axioms noncollapse
end Atlas.Peg
