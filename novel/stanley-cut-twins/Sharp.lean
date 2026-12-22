import Twins
namespace CutTwins
set_option maxHeartbeats 4000000

private theorem atZero {f g : Nat → Nat} (n : Nat)
    (h : ∀ i, 0 < i → i ≤ n → f i = g i) :
    total n f + g 0 = total n g + f 0 := by
  induction n with
  | zero => simp [total, Nat.add_comm]
  | succ n ih =>
    have := ih (fun i hi e => h i hi (by omega))
    rw [total, total, h (n+1) (by omega) (by omega)]
    omega

private theorem atTwo {f g : Nat → Nat} {r n : Nat} (hr : 0 < r) (hn : r ≤ n)
    (h : ∀ i, 0 < i → i ≤ n → i ≠ r → f i = g i) :
    total n f + g 0 + g r = total n g + f 0 + f r := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : r = n+1
    · subst r
      have := atZero (f := f) (g := g) n (fun i hi b => h i hi (by omega) (by omega))
      rw [total,total]; omega
    · have := ih (by omega) (fun i hi b => h i hi (by omega))
      rw [total,total,h (n+1) (by omega) (by omega) (by omega)]; omega

private theorem ends {f g : Nat → Nat} {n : Nat} (hn : 0 < n)
    (h : ∀ i, 0 < i → i < n → f i = g i) :
    total n f + g 0 + g n = total n g + f 0 + f n := by
  cases n with
  | zero => omega
  | succ n =>
    have := atZero (f := f) (g := g) n (fun i hi b => h i hi (by omega))
    rw [total,total]; omega

private theorem square {p s q d e : Nat} (l : p+e=q+d) (h : s+d=q+e) :
    p*s+d*d+e*e=q*q+d*e+d*e := by
  have a := congrArg (· * s) l
  have b := congrArg (· * e) h
  have c := congrArg (· * q) h
  have f := congrArg (· * d) h
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm] at a b c f ⊢
  omega

variable {r m : Nat} {x y : Sig} {w : Nat → Nat}

private theorem first (hr : 0 < r) (h : Near r x y) (c : Nat) :
    join m w x x c r + 2*w c*edge m x c 0*edge m y c r =
    join m w x y c r + 2*w c*edge m x c 0*edge m x c r := by
  let a := edge m x c
  let b := edge m y c
  have low (i) (hi : i < r) : a i = b i := edgeNear h c i hi
  have eq := ends (f := fun i => term a a i (r-i)) (g := fun i => term a b i (r-i))
    hr (by intro i hi bi; simp only [term]; rw [low i bi, low (r-i) (by omega)])
  have t := congrArg (w c * ·) eq
  simp only [Nat.sub_zero, Nat.sub_self, term, ← low 0 hr, Nat.mul_add,
    Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at t
  change w c * total r (fun i => term a a i (r-i)) + 2*w c*a 0*b r =
    w c * total r (fun i => term a b i (r-i)) + 2*w c*a 0*a r
  simp only [Nat.two_mul]
  simp only [term, Nat.two_mul, Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  omega

private theorem totalAdd (f g : Nat → Nat) (n : Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

private theorem middle (hr : 0 < r) (h : Near r x y) (c : Nat) :
    join m w x x c (2*r) + join m w y y c (2*r) +
      w c * (term (edge m x c) (edge m y c) r r + term (edge m x c) (edge m y c) r r) =
    join m w x y c (2*r) + join m w x y c (2*r) +
      w c * (term (edge m x c) (edge m x c) r r + term (edge m y c) (edge m y c) r r) := by
  let a := edge m x c
  let b := edge m y c
  let p := fun i => term a a i (2*r-i)
  let s := fun i => term b b i (2*r-i)
  let q := fun i => term a b i (2*r-i)
  have low (i) (hi : i < r) : a i = b i := edgeNear h c i hi
  have z (i) (hi : i ≠ r) : p i+s i=q i+q i := by
    unfold p s q term
    by_cases e : i < r
    · rw [low i e]; omega
    · rw [low (2*r-i) (by omega)]; omega
  have t := atTwo (f := fun i => p i+s i) (g := fun i => q i+q i) hr
    (show r ≤ 2*r by omega) (fun i _ _ => z i)
  dsimp only at t
  rw [totalAdd,totalAdd,z 0 (by omega)] at t
  have u : total (2*r) p + total (2*r) s + (q r+q r) =
      total (2*r) q + total (2*r) q + (p r+s r) := by omega
  unfold join
  rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
  apply congrArg
  simpa only [p,s,q,a,b,show 2*r-r=r by omega] using u

private theorem cancel {p s q P S Q u a b v : Nat}
    (l : p + 2*v*u*b = q + 2*v*u*a)
    (h : s + 2*v*u*a = q + 2*v*u*b)
    (mid : P+S+v*((a*b+b*a)+(a*b+b*a)) =
      Q+Q+v*((a*a+a*a)+(b*b+b*b))) :
    v*(u*u+u*u)*(P+S)+p*s=v*(u*u+u*u)*(Q+Q)+q*q := by
  have t := congrArg (v*(u*u+u*u) * ·) mid
  have z := square l h
  simp only [Nat.two_mul] at z
  simp only [Nat.two_mul, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm,
    Nat.mul_comm] at t z ⊢
  omega

private theorem commute (m) (w) (x y) : join m w x y = join m w y x := by
  funext c k
  unfold join
  apply congrArg
  apply mapSum
  intro i _
  exact Nat.add_comm _ _

private theorem edgeShift {p s q : Sig} (hr : 0 < r) (a : Near r p q)
    (b : Near r s q) (e : Mid (2*r) p s q) (c : Nat) :
    edge m p c r + q c r = edge m q c r + p c r ∧
    edge m s c r + q c r = edge m q c r + s c r ∧
    edge m p c (2*r) + edge m s c (2*r) + (q c (2*r) + q c (2*r)) =
    edge m q c (2*r) + edge m q c (2*r) + (p c (2*r) + s c (2*r)) := by
  have u (x : Sig) (h : Near r x q) : edge m x c r + q c r = edge m q c r + x c r := by
    cases r with
    | zero => omega
    | succ k =>
      have z := mapSum (f := fun j => x j k) (g := fun j => q j k) m
        (fun j _ => h j k (by omega))
      simp only [edge]; omega
  refine ⟨u p a,u s b,?_⟩
  generalize ht : 2*r = n
  cases n with
  | zero => omega
  | succ k =>
    have z := balance (f := fun j => p j k) (g := fun j => s j k)
      (h := fun j => q j k) m (fun j _ => e j k (by omega))
    simp only [edge]; omega

private theorem boundary {p s q : Sig} (hr : 0 < r) (a : Near r p q)
    (b : Near r s q) (e : Mid (2*r) p s q) (c : Nat)
    (key : edge m q c 0 * (edge m p c (2*r) + edge m s c (2*r)) +
      edge m p c r * edge m s c r =
      edge m q c 0 * (edge m q c (2*r) + edge m q c (2*r)) +
      edge m q c r * edge m q c r) :
    join m w p s c (2*r) = join m w q q c (2*r) := by
  let f := fun i => term (edge m p c) (edge m s c) i (2*r-i)
  let g := fun i => term (edge m q c) (edge m q c) i (2*r-i)
  have interior (i) (hi : 0 < i) (bi : i < 2*r) (ne : i ≠ r) : f i = g i := by
    unfold f g term
    by_cases low : i < r
    · rw [edgeNear (m := m) a c i low, edgeNear (m := m) b c i low,
        ← Nat.mul_add, ← Nat.mul_add, edgeMid (m := m) (x := s) (y := p) (z := q)
          (fun d l hl => (Nat.add_comm _ _).trans (e d l hl)) c (2*r-i) (by omega)]
    · have small : 2*r-i < r := by omega
      rw [edgeNear (m := m) a c (2*r-i) small, edgeNear (m := m) b c (2*r-i) small,
        ← Nat.add_mul, ← Nat.add_mul, edgeMid (m := m) e c i bi]
  have z : total (2*r) f + g 0 + g r + g (2*r) =
      total (2*r) g + f 0 + f r + f (2*r) := by
    have aux (n : Nat) (hn : 2*r = n+1) : total (n+1) f + g 0 + g r + g (n+1) =
        total (n+1) g + f 0 + f r + f (n+1) := by
      have t := atTwo (f := f) (g := g) hr (show r ≤ n by omega)
        (fun i hi bi => interior i hi (by omega))
      rw [total,total]; omega
    exact (show 2*r-1+1 = 2*r by omega) ▸ aux (2*r-1) (by omega)
  have eq : f 0 + f r + f (2*r) = g 0 + g r + g (2*r) := by
    simp only [f,g,term,Nat.sub_zero,Nat.sub_self,show r*2-r=r by omega,
      edgeNear (m := m) a c 0 hr, edgeNear (m := m) b c 0 hr, Nat.mul_add, Nat.mul_comm] at key ⊢
    omega
  unfold join
  apply congrArg
  change total (2*r) f = total (2*r) g
  omega

/-- The edge-cut summands only see lower degrees. At degree 2r the
uncut endpoint contributions cancel the central square exactly. -/
theorem liftSharp (hr : 0 < r) (h : Near r x y) :
    Near (2*r+1) (join m w (join m w x x) (join m w y y))
      (join m w (join m w x y) (join m w x y)) := by
  let p := join m w x x
  let s := join m w y y
  let q := join m w x y
  have a : Near r p q := joinNear (fun _ _ _ => rfl) h
  have b : Near r s q := joinNear (fun i j t => (h i j t).symm) (fun _ _ _ => rfl)
  have e : Mid (2*r) p s q := midpoint h
  intro c k hk
  by_cases low : k < 2*r
  · exact liftNear a b e c k low
  have : k = 2*r := by omega
  subst k
  apply boundary hr a b e
  obtain ⟨lp,ls,lm⟩ := edgeShift (m := m) hr a b e c
  have L := first (m := m) (w := w) hr h c
  have R := first (m := m) (w := w) hr (x := y) (y := x)
    (fun i j t => (h i j t).symm) c
  rw [commute m w y x, ← edgeNear (m := m) h c 0 hr] at R
  have M := middle (m := m) (w := w) hr h c
  have z : edge m q c 0 = w c * (edge m x c 0 * edge m x c 0 +
      edge m x c 0 * edge m x c 0) := by
    change w c * (edge m x c 0 * edge m y c 0 + edge m y c 0 * edge m x c 0) = _
    rw [edgeNear (m := m) h c 0 hr]
  rw [z]
  apply cancel (a := edge m x c r) (b := edge m y c r)
  · unfold p q at *; omega
  · unfold s q at *; omega
  · unfold p s q at *
    unfold term at M
    omega

def depth : Nat → Nat
  | 0 => 1
  | n+1 => 2 * depth n + 1

theorem depth_formula (n : Nat) : depth n + 1 = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [depth, Nat.pow_succ _ (n+1)]; omega

theorem sharpNear (n : Nat) :
    Near (depth n) (score m w (twins n).1) (score m w (twins n).2) := by
  induction n with
  | zero => exact twinsNear 0
  | succ n ih =>
    simp only [twins,score,depth]
    apply liftSharp _ ih
    cases n <;> simp only [depth] <;> omega

/-- At the first unresolved degree, only the two endpoints of the
convolution can see a change in the second input. -/
private theorem linearTerm (hr : 0 < r) (h : Near r x y) (z : Sig) (c : Nat) :
    join m w z x c r + w c * (z c 0 + z c 0) * edge m y c r =
    join m w z y c r + w c * (z c 0 + z c 0) * edge m x c r := by
  let a := edge m z c
  let b := edge m x c
  let d := edge m y c
  have low (i) (hi : i < r) : b i = d i := edgeNear h c i hi
  have eq := ends (f := fun i => term a b i (r-i)) (g := fun i => term a d i (r-i))
    hr (by intro i hi bi; simp only [term]; rw [low i bi, low (r-i) (by omega)])
  have t := congrArg (w c * ·) eq
  change w c * total r (fun i => term a b i (r-i)) + w c * (a 0 + a 0) * d r =
    w c * total r (fun i => term a d i (r-i)) + w c * (a 0 + a 0) * b r
  simp only [Nat.sub_zero, Nat.sub_self, term, low 0 hr, Nat.mul_add,
    Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at t ⊢
  omega

/-- Exchanging two close branches across one fork gains a cut. -/
theorem swapNear (hr : 0 < r) (h : Near r x y) (z : Sig) :
    Near (r+1) (join m w x (join m w z y)) (join m w y (join m w z x)) := by
  have inner : Near r (join m w z x) (join m w z y) := joinNear (fun _ _ _ => rfl) h
  intro c k hk
  by_cases lo : k < r
  · exact joinNear h (fun i j t => (inner i j t).symm) c k lo
  have e : k = r := by omega
  subst k
  have shift : edge m (join m w z x) c r + join m w z y c r =
      edge m (join m w z y) c r + join m w z x c r := by
    cases r with
    | zero => omega
    | succ k =>
      have t := mapSum (f := fun j => join m w z x j k)
        (g := fun j => join m w z y j k) m (fun j _ => inner j k (by omega))
      simp only [edge]; omega
  have a := linearTerm (m := m) (w := w) hr h (join m w z y) c
  rw [commute m w (join m w z y) x, commute m w (join m w z y) y] at a
  have b := linearTerm (m := m) (w := w) hr inner y c
  have d := congrArg (w c * (y c 0 + y c 0) * ·) (linearTerm (m := m) (w := w) hr h z c)
  have f := congrArg (w c * (y c 0 + y c 0) * ·) shift
  have zero : join m w z y c 0 = w c * (z c 0 * y c 0 + y c 0 * z c 0) := rfl
  rw [zero] at a
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at a b d f
  omega

#print axioms liftSharp
#print axioms sharpNear
#print axioms depth_formula
end CutTwins
