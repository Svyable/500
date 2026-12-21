import Mixed

namespace Markov

/-- The product of the two opposite entries four steps apart on the
fixed-a recurrence. Here x=a² and p=ab. -/
def fourth (m x h : Int) := (9*x-2)*h-m

theorem fourth_identity {m x p : Int} (e : p*p=(3*m*p-x-m*m)*x) :
    m*fourth m x (3*p-m)=(3*p-m)*(3*p-m)+9*x*x := by
  unfold fourth
  grind

theorem fourth_steps (m a b : Int) :
    let h := 3*a*b-m
    let j := 3*a*h-b
    fourth m (a*a) h = 3*a*j-h := by
  dsimp [fourth]
  grind

private theorem threshold {x y h : Int} (hx : 1 ≤ x) (xy : x < y) (hh : 0 < h) :
    (3*y ≤ h ∧ 0 < (9*(x+y)-4)*(h*h)-(x+y)*((9*y-2)*(9*y-2))) ∨
    (h < 3*y ∧ (9*(x+y)-4)*(h*h)-(x+y)*((9*y-2)*(9*y-2)) < 0) := by
  have pos : 0 < 9*(x+y)-4 := by omega
  by_cases ge : 3*y ≤ h
  · have := Int.mul_le_mul_of_nonneg_left (Int.mul_self_le_mul_self (by omega) ge)
      (Int.le_of_lt pos)
    have := Int.mul_le_mul_of_nonneg_right hx (show 0 ≤ y by omega)
    left
    exact ⟨ge,by grind⟩
  · have := Int.mul_le_mul_of_nonneg_left
      (Int.mul_self_le_mul_self (Int.le_of_lt hh) (show h ≤ 3*y-1 by omega)) (Int.le_of_lt pos)
    have := Int.mul_pos (show 0 < x+y by omega) (show 0 < 6*y-3 by omega)
    have := Int.mul_pos (show 0 < 3*y-1 by omega) (show 0 < 3*y-1 by omega)
    right
    exact ⟨by omega,by grind⟩

private theorem factor_sign {m x y h f n t : Int}
    (a : n=(9*x-2)*h-m) (b : t=(9*y-2)*f-m)
    (e : m*n=h*h+9*x*x) (g : m*t=f*f+9*y*y) :
    (n-t)*(m*((9*y-2)*(9*y-2))-(9*x-2)*h-(9*y-2)*f) =
      9*(y-x)*((9*(x+y)-4)*(h*h)-(x+y)*((9*y-2)*(9*y-2))) := by
  have d : m*(n-t)=h*h-f*f+9*(x*x-y*y) := by grind
  have r := congrArg (fun z => z*((9*y-2)*(9*y-2))) d
  have s : (n-t)*((9*x-2)*h+(9*y-2)*f)=
      ((9*x-2)*h)*((9*x-2)*h)-((9*y-2)*f)*((9*y-2)*f) := by
    rw [a,b]; grind
  clear a b e g d
  grind

/-- The comparison switches between two consecutive integer values of h.
Neither value permits equality. -/
theorem fourth_order {m x y h f : Int} (hm : 0 < m) (hx : 1 ≤ x) (xy : x < y)
    (hh : 0 < h) (hb : h ≤ m) (fb : f ≤ m)
    (e : m*fourth m x h=h*h+9*x*x) (g : m*fourth m y f=f*f+9*y*y) :
    (3*y ≤ h ∧ fourth m y f < fourth m x h) ∨
    (h < 3*y ∧ fourth m x h < fourth m y f) := by
  have coeff : 0 < m*((9*y-2)*(9*y-2))-(9*x-2)*h-(9*y-2)*f := by
    have := Int.mul_le_mul_of_nonneg_left hb (show 0 ≤ 9*x-2 by omega)
    have := Int.mul_le_mul_of_nonneg_left fb (show 0 ≤ 9*y-2 by omega)
    have := Int.mul_le_mul_of_nonneg_right (show 9*x-2 ≤ 9*y-2 by omega) (Int.le_of_lt hm)
    have := Int.mul_pos hm (Int.mul_pos (show 0 < 9*y-2 by omega) (show 0 < 9*y-4 by omega))
    grind
  have eq := factor_sign (n:=fourth m x h) (t:=fourth m y f) (x:=x) (y:=y) rfl rfl e g
  rcases threshold hx xy hh with ⟨ge,p⟩|⟨lt,p⟩
  · have := Int.mul_pos (show 0 < 9*(y-x) by omega) p
    rw [← eq] at this
    exact .inl ⟨ge,by have := Int.pos_of_mul_pos_left this coeff; omega⟩
  · have := Int.mul_pos (show 0 < 9*(y-x) by omega) (Int.neg_pos.mpr p)
    rw [Int.mul_neg,← eq,← Int.neg_mul] at this
    exact .inr ⟨lt,by have := Int.pos_of_mul_pos_left this coeff; omega⟩

private theorem large_side {m x h : Int} (hm : 0 < m) (hx : 1 ≤ x)
    (ge : 3*x ≤ h) (hb : 2*h ≤ m)
    (e : m*fourth m x h=h*h+9*x*x) (big : 3*m < h*h) :
    (9*x-3)*h ≤ m ∧ 3*((9*x-3)*(9*x-3)) < m := by
  have cap : (9*x-3)*h ≤ m := by
    have := Int.mul_self_le_mul_self (by omega) ge
    have := Int.mul_le_mul_of_nonneg_right hb (show 0 ≤ h by omega)
    have lim : fourth m x h ≤ h := by
      apply Int.le_of_mul_le_mul_left _ hm
      grind
    unfold fourth at lim
    grind
  refine ⟨cap,?_⟩
  have p : 0 < 9*x-3 := by omega
  have := Int.mul_lt_mul_of_pos_left big (Int.mul_pos p p)
  have := Int.mul_self_le_mul_self
    (Int.le_of_lt (Int.mul_pos p (show 0 < h by omega))) cap
  apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt hm)
  grind

/-- The two alternatives give a signed gap of at least m. -/
theorem fourth_gap {m x y h f k : Int} (hm : 0 < m) (hx : 1 ≤ x) (xy : x < y)
    (hf : 0 < f) (hk : 0 < k) (dif : h-f=3*k) (hb : 2*h ≤ m)
    (e : m*fourth m x h=h*h+9*x*x) (g : m*fourth m y f=f*f+9*y*y) :
    (3*y ≤ h ∧ m+3*(y*y-x*x) ≤ k*(h+f) ∧
      3*((9*x-3)*(9*x-3)) < m ∧ 9*x-3 < 2*k) ∨
    (h < 3*y ∧ m+k*(h+f) ≤ 3*(y*y-x*x)) := by
  let j := 3*x*h-3*y*f-2*k
  have d : fourth m x h-fourth m y f=3*j := by unfold fourth j; grind
  have id : m*j=k*(h+f)-3*(y*y-x*x) := by
    have := congrArg (fun t => m*t) d
    have := congrArg (fun t => t*(h+f)) dif
    grind
  rcases fourth_order hm hx xy (by omega) (by omega) (by omega) e g with ⟨ge,gt⟩|⟨lt,gt⟩
  · have step := Int.mul_le_mul_of_nonneg_left (show 1 ≤ j by omega) (Int.le_of_lt hm)
    have := Int.mul_self_lt_mul_self (by omega) xy
    have := Int.mul_pos hf hf
    have := Int.mul_le_mul_of_nonneg_left (show 3 ≤ fourth m x h-fourth m y f by omega)
      (Int.le_of_lt hm)
    obtain ⟨cap,big⟩ := large_side hm hx (by omega) hb e (by grind)
    have kh := Int.mul_lt_mul_of_pos_left (show h+f < 2*h by omega) hk
    left
    refine ⟨ge,by grind,big,?_⟩
    apply Int.lt_of_mul_lt_mul_right _ (show 0 ≤ h by omega)
    grind
  · have := Int.mul_le_mul_of_nonneg_left (show j ≤ -1 by omega) (Int.le_of_lt hm)
    right
    exact ⟨lt,by grind⟩

def Outside (m x y : Int) : Prop :=
  3*((9*x-3)*(9*x-3)) < m ∨ m < 3*(y*y-x*x)

theorem product_gap {m x y p r : Int} (hm : 0 < m) (hx : 1 ≤ x) (xy : x < y)
    (rp : r < p) (cap : 2*p ≤ m) (lo : 0 < r)
    (e : p*p=(3*m*p-x-m*m)*x) (g : r*r=(3*m*r-y-m*m)*y) :
    Outside m x y := by
  have hf : 0 < 3*r-m := by
    have := Int.mul_pos lo lo
    have t := Int.pos_of_mul_pos_left (show 0 < (3*m*r-y-m*m)*y by omega)
      (show 0 < y by omega)
    apply Int.pos_of_mul_pos_right _ hm
    grind
  rcases fourth_gap hm hx xy hf (show 0 < p-r by omega) (h:=3*p-m)
      (by omega) (by omega) (fourth_identity e) (fourth_identity g) with ⟨_,_,big,_⟩|⟨_,low⟩
  · exact .inl big
  · have := Int.mul_pos (show 0 < p-r by omega) (show 0 < 3*p-m+(3*r-m) by omega)
    exact .inr (by omega)

/-- The small cross-product costs quadratically more as the first
entry grows. x and y need not be perfect squares. -/
theorem scaled_gap {m x y p r : Int} (hx : 1 ≤ x) (xy : x < y)
    (yr : y ≤ r) (rp : r < p) (cap : 2*p ≤ m)
    (e : p*p=(3*m*p-x-m*m)*x) (g : r*r=(3*m*r-y-m*m)*y) :
    (27*x-7)*(p-r) < m := by
  let h := 3*p-m
  let f := 3*r-m
  have mp : 0 < m := by omega
  have mf : 2*x ≤ m*f := by
    have := Int.mul_self_le_mul_self (by omega) yr
    have le : 2*y ≤ m*f := by
      apply Int.le_of_mul_le_mul_right _ (show 0 < y by omega)
      unfold f
      grind
    omega
  have hp : 0 < h := by
    have := Int.pos_of_mul_pos_right (show 0 < m*f by omega) mp
    unfold f at this
    unfold h
    omega
  have third : 3*h ≤ m := by
    have one : m*h ≤ p*p+1 := by
      have := Int.mul_le_mul_of_nonneg_right hx (show 0 ≤ m*h-2*x by
        have := Int.mul_lt_mul_of_pos_left (show f < h by unfold f h; omega) mp
        omega)
      have := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 0) (show 0 ≤ x-1 by omega)
      unfold h at *
      grind
    have := Int.mul_self_le_mul_self (by omega) cap
    have := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 4) (show 4 ≤ m by omega)
    apply Int.le_of_mul_le_mul_left _ mp
    grind
  have := Int.mul_le_mul_of_nonneg_right third (Int.le_of_lt hp)
  have := Int.mul_le_mul_of_nonneg_left mf (show 0 ≤ 27*x-7 by omega)
  have := Int.mul_pos (show 0 < x by omega) (show 0 < 27*x-14 by omega)
  have id : m*((9*x-2)*h-m)=h*h+9*x*x := fourth_identity e
  have gap : h-f=3*(p-r) := by unfold h f; omega
  have := congrArg (fun t => m*(27*x-7)*t) gap
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt mp)
  grind

theorem packet_bounds {m x y r u v z w : Int}
    (hx : 1 ≤ x) (xy : x < y) (lo : y ≤ r) (hi : 2*(r+v*z) ≤ m)
    (hv : 0 < v) (hz : 0 < z) (sq : x+u*z=y) (prod : r*r=(x+u*z)*(x+v*w))
    (plus : m*m+(u+v)*(z+w)=(3*m-2)*(x+r))
    (minus : m*m+(u-v)*(z-w)=(3*m+2)*(r-x)) :
    Outside m x y ∧ (27*x-7)*(v*z) < m := by
  have sum : v*z+u*w=3*m*x-2*r := by grind
  have diag : u*z+v*w=3*m*r-2*x-m*m := by grind
  have ce : r*r=(3*m*r-y-m*m)*y := by
    rw [prod,sq,show 3*m*r-y-m*m=x+v*w by omega,Int.mul_comm]
  have ae : (r+v*z)*(r+v*z)=(3*m*(r+v*z)-x-m*m)*x := by
    have := congrArg (fun t => t*(v*z)) sum
    have := congrArg (fun t => t*x) diag
    clear hx xy lo hi hv hz sq plus minus ce sum diag
    grind -lia
  have := Int.mul_pos hv hz
  have small := scaled_gap hx xy lo (by omega) hi ae ce
  rw [show r+v*z-r=v*z by omega] at small
  exact ⟨product_gap (by omega) hx xy (by omega) hi (by omega) ae ce,small⟩

private theorem ordered_products {m x y p r : Int}
    (hx : 1 ≤ x) (xy : x < y) (yr : y ≤ r) (cap : 2*p ≤ m) (cap' : 2*r ≤ m)
    (e : p*p=(3*m*p-x-m*m)*x) (g : r*r=(3*m*r-y-m*m)*y) : r < p := by
  have mp : 0 < m := by omega
  have t : 0 < 3*m*x-p-r := by
    have := Int.mul_le_mul_of_nonneg_left hx (Int.le_of_lt mp)
    grind
  have j : 0 < 3*m*r-y-m*m-x := by
    have := Int.mul_self_le_mul_self (by omega) yr
    apply Int.pos_of_mul_pos_left _ (show 0 < y by omega)
    have := Int.mul_lt_mul_of_pos_right xy (show 0 < y by omega)
    grind
  have id : (p-r)*(3*m*x-p-r)=(y-x)*(3*m*r-y-m*m-x) := by grind
  have := Int.mul_pos (show 0 < y-x by omega) j
  rw [← id] at this
  have := Int.pos_of_mul_pos_left this t
  omega

theorem collision_fourth {a b c d m : Nat} (hm : 2 ≤ m)
    (h : Triple a b m) (g : Triple c d m) (ac : a < c) :
    Outside m ((a:Int)*a) ((c:Int)*c) ∧
      (27*((a:Int)*a)-7)*((a:Int)*b-(c:Int)*d) < m ∧ (c:Int)*d < (a:Int)*b := by
  obtain ⟨ha,ba,bm,e⟩ := h
  obtain ⟨hc,dc,dm,f⟩ := g
  have he := congrArg Int.ofNat e
  have hf := congrArg Int.ofNat f
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at he hf
  have cap := half (by omega) (by omega) (by omega) (by omega) he
  have cap' := half (by omega) (by omega) (by omega) (by omega) hf
  have hx : 1 ≤ (a:Int)*a := Int.mul_pos (by omega) (by omega)
  have xy := Int.mul_self_lt_mul_self (show 0 ≤ (a:Int) by omega) (show (a:Int)<c by omega)
  have yr := Int.mul_le_mul_of_nonneg_left (show (c:Int) ≤ d by omega) (show (0:Int) ≤ c by omega)
  have aux : ∀ i j n : Int, i*i+j*j+n*n=3*n*i*j →
      i*j*(i*j)=(3*n*(i*j)-i*i-n*n)*(i*i) := by
    intro i j n eq
    rw [show 3*n*(i*j)-i*i-n*n=j*j by grind]
    grind
  have ep := aux _ _ _ he
  have er := aux _ _ _ hf
  have rp := ordered_products hx xy yr cap cap' ep er
  exact ⟨product_gap (by omega) hx xy rp cap (by omega) ep er,
    scaled_gap hx xy yr rp cap ep er,rp⟩

/-- An inclusive band of first coordinates containing at most one
sorted triple at each maximum. -/
def Band (m a : Nat) : Prop :=
  let x := (a:Int)*a
  3*(x*x) ≤ m ∧ (m:Int) ≤ 3*((9*x-3)*(9*x-3))

theorem unique_band {a b c d m : Nat} (hm : 2 ≤ m)
    (h : Triple a b m) (g : Triple c d m) (l : Band m a) (r : Band m c) :
    a=c ∧ b=d := by
  have no : ∀ i j k n, Triple i j m → Triple k n m → Band m i → Band m k → i < k → False := by
    intro i j k n left right lo hi lt
    have out := (collision_fourth hm left right lt).1
    have := lo.2
    have := hi.1
    have := Int.mul_self_le_mul_self (by decide : (0:Int) ≤ 0)
      (show 0 ≤ (i:Int)*i by exact Int.mul_nonneg (by omega) (by omega))
    unfold Outside at out
    omega
  rcases Nat.lt_trichotomy a c with lt|eq|gt
  · exact False.elim (no _ _ _ _ h g l r lt)
  · subst c; exact ⟨rfl,sameLeft h g⟩
  · exact False.elim (no _ _ _ _ g h r l gt)


/-- The smaller root of this quadratic in t is the fourth entry.
The test uses only the maximum and the first coordinate. -/
def score (m x t : Int) : Int :=
  (m+t)*(m+t)+9*x*x*((9*x-2)*(9*x-2))-m*t*((9*x-2)*(9*x-2))

theorem score_sign {m x h t : Int} (hm : 0 < m) (hx : 1 ≤ x)
    (hb : h ≤ m) (ht : t ≤ 4*m)
    (e : m*fourth m x h=h*h+9*x*x) :
    (0 < score m x t ↔ t < fourth m x h) ∧
    (score m x t < 0 ↔ fourth m x h < t) := by
  let A := 9*x-2
  let n := fourth m x h
  have hn : m+n=A*h := by unfold n fourth A; omega
  have bound : n ≤ A*m-m := by
    have := Int.mul_le_mul_of_nonneg_left hb (show 0 ≤ A by unfold A; omega)
    omega
  have pos : 0 < m*(A*A)-2*m-t-n := by
    have ha : 7 ≤ A := by unfold A; omega
    have := Int.mul_le_mul_of_nonneg_right ha (show 0 ≤ A by omega)
    have := Int.mul_le_mul_of_nonneg_left (show A+6 ≤ A*A by omega) (Int.le_of_lt hm)
    rw [Int.mul_add,Int.mul_comm m A] at this
    omega
  have id : score m x t = (n-t)*(m*(A*A)-2*m-t-n) := by
    change m*n=h*h+9*x*x at e
    change (m+t)*(m+t)+9*x*x*(A*A)-m*t*(A*A) = _
    have := congrArg (fun z => z*(A*A)) e
    have := congrArg (fun z => z*z) hn
    grind
  rw [id]
  unfold n at *
  constructor
  · constructor
    · intro hp
      have := Int.pos_of_mul_pos_left hp pos
      omega
    · intro lt
      exact Int.mul_pos (by omega) pos
  · rw [← Int.neg_pos, ← Int.neg_mul]
    constructor
    · intro hp
      have := Int.pos_of_mul_pos_left hp pos
      omega
    · intro lt
      exact Int.mul_pos (by omega) pos

def entry (a b m : Nat) : Int := fourth m ((a:Int)*a) (3*((a:Int)*b)-m)

theorem entry_separates {a b c d m : Nat} (hm : 2 ≤ m)
    (h : Triple a b m) (g : Triple c d m) (ac : a < c) :
    entry a b m ≠ entry c d m := by
  have rp := (collision_fourth hm h g ac).2.2
  obtain ⟨ha,ba,bm,e⟩ := h
  obtain ⟨hc,dc,dm,f⟩ := g
  have he := congrArg Int.ofNat e
  have hf := congrArg Int.ofNat f
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at he hf
  have cap := half (by omega) (by omega) (by omega) (by omega) he
  have cap' := half (by omega) (by omega) (by omega) (by omega) hf
  have hx : 1 ≤ (a:Int)*a := Int.mul_pos (by omega) (by omega)
  have xy := Int.mul_self_lt_mul_self (show 0 ≤ (a:Int) by omega) (show (a:Int)<c by omega)
  have aux : ∀ i j n : Int, i*i+j*j+n*n=3*n*i*j →
      i*j*(i*j)=(3*n*(i*j)-i*i-n*n)*(i*i) := by
    intro i j n eq
    rw [show 3*n*(i*j)-i*i-n*n=j*j by grind]
    grind
  have ep := aux _ _ _ he
  have er := aux _ _ _ hf
  have hf' : 0 < 3*((c:Int)*d)-m := by
    have lo : 0 < (c:Int)*d := Int.mul_pos (by omega) (by omega)
    have := Int.mul_pos lo lo
    have t := Int.pos_of_mul_pos_left (show 0 < (3*(m:Int)*(c*d)-c*c-m*m)*(c*c) by
      rw [← er]; exact this) (show 0 < (c:Int)*c by omega)
    apply Int.pos_of_mul_pos_right _ (show 0 < (m:Int) by omega)
    grind
  unfold entry
  rcases fourth_order (show 0 < (m:Int) by omega) hx xy (by omega) (by omega) (by omega)
      (fourth_identity ep) (fourth_identity er) with ⟨_,gt⟩|⟨_,lt⟩ <;> omega

theorem entry_mod (a b m : Nat) : entry a b m % 3 = (m:Int) % 3 := by
  unfold entry fourth
  rw [Int.sub_mul, Int.mul_assoc 9, Int.mul_sub 2]
  omega

theorem entry_test {a b m : Nat} {t : Int} (hm : 2 ≤ m)
    (h : Triple a b m) (ht : t ≤ 4*(m:Int)) :
    (0 < score m ((a:Int)*a) t ↔ t < entry a b m) ∧
    (score m ((a:Int)*a) t < 0 ↔ entry a b m < t) := by
  obtain ⟨ha,ba,bm,e⟩ := h
  have he := congrArg Int.ofNat e
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at he
  have cap := half (by omega) (by omega) (by omega) (by omega) he
  have hx : 1 ≤ (a:Int)*a := Int.mul_pos (by omega) (by omega)
  have ep : (a:Int)*b*(a*b)=(3*(m:Int)*(a*b)-a*a-m*m)*(a*a) := by
    rw [show 3*(m:Int)*(a*b)-a*a-m*m=b*b by grind]
    grind
  exact score_sign (by omega) hx (by omega) ht (fourth_identity ep)

/-- Open endpoints six apart, both in the residue class of m. -/
def Shell (m a : Nat) (q : Int) : Prop :=
  q % 3 = (m:Int) % 3 ∧ q+3 ≤ 4*(m:Int) ∧
  0 < score m ((a:Int)*a) (q-3) ∧ score m ((a:Int)*a) (q+3) < 0

theorem shell_iff {a b m : Nat} {q : Int} (hm : 2 ≤ m)
    (h : Triple a b m) (ht : q+3 ≤ 4*(m:Int)) :
    Shell m a q ↔ entry a b m = q := by
  unfold Shell
  rw [(entry_test (t:=q-3) hm h (by omega)).1, (entry_test hm h ht).2]
  have := entry_mod a b m
  omega

theorem unique_entry {a b c d m : Nat} (hm : 2 ≤ m)
    (h : Triple a b m) (g : Triple c d m) (eq : entry a b m = entry c d m) :
    a=c ∧ b=d := by
  rcases Nat.lt_trichotomy a c with lt|eq'|gt
  · exact False.elim (entry_separates hm h g lt eq)
  · subst c; exact ⟨rfl,sameLeft h g⟩
  · exact False.elim (entry_separates hm g h gt eq.symm)

theorem unique_shell {a b c d m : Nat} {q : Int} (hm : 2 ≤ m)
    (h : Triple a b m) (g : Triple c d m) (l : Shell m a q) (r : Shell m c q) :
    a=c ∧ b=d :=
  unique_entry hm h g (((shell_iff hm h l.2.1).mp l).trans ((shell_iff hm g r.2.1).mp r).symm)

theorem entry_bound {a b m : Nat} (hm : 2 ≤ m) (h : Triple a b m) :
    0 < entry a b m ∧ 2*entry a b m ≤ 5*(m:Int) := by
  obtain ⟨ha,ba,bm,e⟩ := h
  have he := congrArg Int.ofNat e
  simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at he
  have cap := half (by omega) (by omega) (by omega) (by omega) he
  have hx : 1 ≤ (a:Int)*a := Int.mul_pos (by omega) (by omega)
  have ep : (a:Int)*b*(a*b)=(3*(m:Int)*(a*b)-a*a-m*m)*(a*a) := by
    rw [show 3*(m:Int)*(a*b)-a*a-m*m=b*b by grind]
    grind
  have id : (m:Int)*entry a b m =
      (3*((a:Int)*b)-m)*(3*((a:Int)*b)-m)+9*((a:Int)*a)*(a*a) := fourth_identity ep
  have mp : 0 < (m:Int) := by omega
  have sq : ∀ z : Int, 0 ≤ z*z := by
    intro z
    rcases Int.le_total 0 z with l|l
    · exact Int.mul_nonneg l l
    · have := Int.mul_nonneg (show 0 ≤ -z by omega) (show 0 ≤ -z by omega)
      grind
  have hp : 0 < 3*((a:Int)*b)-m := by
    apply Int.pos_of_mul_pos_right _ mp
    have := sq b
    grind
  have xp := Int.mul_le_mul_of_nonneg_left (show (a:Int) ≤ b by omega) (show 0 ≤ (a:Int) by omega)
  have ub := Int.mul_self_le_mul_self (show 0 ≤ 2*((a:Int)*a) by omega)
    (show 2*((a:Int)*a) ≤ m by omega)
  have hb := Int.mul_self_le_mul_self (show 0 ≤ 2*(3*((a:Int)*b)-m) by omega)
    (show 2*(3*((a:Int)*b)-m) ≤ m by omega)
  constructor
  · apply Int.pos_of_mul_pos_right _ mp
    have := Int.mul_pos hp hp
    have := sq ((a:Int)*a)
    grind
  · apply Int.le_of_mul_le_mul_left _ mp
    grind

theorem shell_complete {a b m : Nat} {q : Int} (hm : 2 ≤ m)
    (h : Triple a b m) : Shell m a q ↔ entry a b m = q := by
  constructor
  · intro l
    exact (shell_iff hm h l.2.1).mp l
  · intro eq
    have := entry_bound hm h
    exact (shell_iff hm h (by omega)).mpr eq

end Markov
