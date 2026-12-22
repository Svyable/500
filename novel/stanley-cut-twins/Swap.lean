import Sharp
namespace CutTwins
open Tree
set_option maxHeartbeats 5000000

private theorem atZero {f g : Nat → Nat} (n : Nat)
    (h : ∀ i, 0 < i → i ≤ n → f i = g i) :
    total n f + g 0 = total n g + f 0 := by
  induction n with
  | zero => simp [total, Nat.add_comm]
  | succ n ih =>
    have := ih (fun i hi e => h i hi (by omega))
    rw [total, total, h (n+1) (by omega) (by omega)]
    omega

private theorem ends {f g : Nat → Nat} {n : Nat} (hn : 0 < n)
    (h : ∀ i, 0 < i → i < n → f i = g i) :
    total n f + g 0 + g n = total n g + f 0 + f n := by
  cases n with
  | zero => omega
  | succ n =>
    have := atZero (f := f) (g := g) n (fun i hi b => h i hi (by omega))
    rw [total,total]; omega

private theorem commute (m) (w) (x y) : join m w x y = join m w y x := by
  funext c k
  unfold join
  apply congrArg
  apply mapSum
  intro i _
  exact Nat.add_comm _ _


variable {r m : Nat} {w : Nat → Nat} {x y : Sig}

/-- Only an uncut path can carry the first discrepancy. -/
private theorem variation (hr : 0 < r) (h : Near r x y) (u : Sig) (c : Nat) :
    join m w x u c r + 2*w c*u c 0*y c r =
    join m w y u c r + 2*w c*u c 0*x c r := by
  let f (v : Sig) (i : Nat) := term (edge m v c) (edge m u c) i (r-i)
  have e := ends (f := f x) (g := f y) hr (by
    intro i hi lt
    unfold f term
    rw [edgeNear (m := m) h c i lt, edgeNear (m := m) h c (r-i) (by omega)])
  have b : edge m x c r + y c r = edge m y c r + x c r := by
    cases r with
    | zero => omega
    | succ s =>
      have a := mapSum (f := fun j => x j s) (g := fun j => y j s) m
        (fun j _ => h j s (by omega))
      simp only [edge,a]
      omega
  have d := congrArg (fun t => u c 0 * t) b
  change w c * total r (f x) + _ = w c * total r (f y) + _
  have key : total r (f x) + 2*u c 0*y c r = total r (f y) + 2*u c 0*x c r := by
    have z : edge m x c 0 = edge m y c 0 := edgeNear h c 0 hr
    simp only [f,term,Nat.sub_zero,Nat.sub_self,z,show edge m u c 0 = u c 0 from rfl,
      Nat.mul_comm] at e
    rw [Nat.two_mul,Nat.add_mul,Nat.add_mul]
    simp only [f,term,Nat.add_mul,Nat.mul_comm] at d ⊢
    omega
  simpa only [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using
    congrArg (fun t => w c * t) key

theorem swapNear (hr : 0 < r) (h : Near r x y) (u : Sig) :
    Near (r+1) (join m w x (join m w y u)) (join m w y (join m w x u)) := by
  intro c k hk
  by_cases lt : k < r
  · exact joinNear h (joinNear (fun i j t => (h i j t).symm) (fun _ _ _ => rfl)) c k lt
  have eq : k = r := by omega
  subst k
  have inner := variation (m := m) (w := w) hr h u c
  have a := variation (m := m) (w := w) hr h (join m w y u) c
  have b := variation (m := m) (w := w) hr
    (joinNear (m := m) (w := w) h (fun _ _ _ => rfl) :
      Near r (join m w x u) (join m w y u)) y c
  rw [commute _ _ (join m w x u) y, commute _ _ (join m w y u) y] at b
  have z : join m w y u c 0 = w c * (y c 0 * u c 0 + u c 0 * y c 0) := rfl
  rw [z] at a
  have d := congrArg (fun t => 2*w c*y c 0*t) inner
  simp only [Nat.two_mul] at a b d
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.mul_left_comm] at a b d
  omega

end CutTwins
#print axioms CutTwins.swapNear
