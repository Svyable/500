module

public import LocalLift
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Descent from a multiple of the prescribed denominator

The two adjacent Euclidean remainders p,r have coefficient magnitudes u,v
and opposite signs. The determinant identity Q = p v + r u controls both
cross-products in the best-approximation argument.
-/
namespace ProofAtlas500.Transfer
open ProofAtlas500.Zaremba

private structure Frame (Q A p r u v : ℕ) (X : ZMod Q) : Prop where
  total : Q = p*v + r*u
  pos : 0 < v
  mono : u ≤ v
  sorted : r < p
  sign : X = A ∨ X = -↑A
  left : X * ↑u = -↑p
  right : X * ↑v = ↑r

variable {Q A p r u v k y e : ℕ} {X : ZMod Q}

private theorem first (h : A < Q) : Frame Q A Q A 0 1 (↑A) :=
  ⟨by simp, by decide, by decide, h, .inl rfl, by simp, by simp⟩

private theorem Frame.next (f : Frame Q A p r u v X) (hr : 0 < r) :
    Frame Q A r (p%r) v (u + p/r*v) (-X) := by
  have eq := Nat.div_add_mod p r
  have h := Nat.div_pos f.sorted.le hr
  refine ⟨?_,by have := Nat.mul_pos h f.pos; omega,?_,Nat.mod_lt _ hr,?_,?_,?_⟩
  · calc
      Q = (r*(p/r)+p%r)*v + r*u := by rw [eq,f.total]
      _ = _ := by ring
  · exact (Nat.le_mul_of_pos_left _ h).trans (Nat.le_add_left _ _)
  · rcases f.sign with h|h
    · exact .inr (congrArg Neg.neg h)
    · left; rw [h,neg_neg]
  · rw [neg_mul,f.right]
  · have ec := congrArg (fun t : ℕ => (t : ZMod Q)) eq
    simp only [Nat.cast_add,Nat.cast_mul] at ec
    rw [Nat.cast_add,Nat.cast_mul,neg_mul,mul_add,mul_left_comm X,f.left,f.right]
    rw [← ec]
    ring

/-- A signed residue realized with a smaller coefficient than the next convergent
cannot improve on the current remainder. -/
private theorem best {w s : ℕ} (g : Frame Q A r s v w (-X))
    (hl : X * ↑v = ↑r) (hy : 0 < y) (hyv : v ≤ y) (hyw : y < w)
    (he : X * ↑y = ↑e ∨ X * ↑y = -↑e) : r ≤ e := by
  by_contra! er
  have hr : 0 < r := by omega
  have ly : r*y < Q := by
    rw [g.total]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hyw hr) (Nat.le_add_right _ _)
  have ew : e*w < Q := by
    rw [g.total]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right er g.pos) (Nat.le_add_right _ _)
  rcases he with h|h
  · have ce : ((r*y : ℕ) : ZMod Q) = ↑(e*v) := by
      rw [Nat.cast_mul,Nat.cast_mul,← hl,← h]
      ring
    have ev : e*v < Q := (Nat.mul_le_mul_left _ g.mono).trans_lt ew
    have eq := ((ZMod.natCast_eq_natCast_iff _ _ Q).mp ce).eq_of_lt_of_lt ly ev
    exact (ne_of_gt ((Nat.mul_le_mul_left _ hyv).trans_lt
      (Nat.mul_lt_mul_of_pos_right er hy))) eq
  · have ce : ((s*y : ℕ) : ZMod Q) = ↑(e*w) := by
      rw [Nat.cast_mul,Nat.cast_mul,← g.right,neg_mul,← neg_neg (↑e : ZMod Q),← h]
      ring
    have sy : s*y < Q := (Nat.mul_le_mul_right _ g.sorted.le).trans_lt ly
    have eq := ((ZMod.natCast_eq_natCast_iff _ _ Q).mp ce).eq_of_lt_of_lt sy ew
    have zero : ((r*y+e*v : ℕ) : ZMod Q) = 0 := by
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,← hl,← neg_neg (↑e : ZMod Q),← h]
      ring
    have lo := Nat.le_of_dvd (by have := Nat.mul_pos hr hy; omega : 0 < r*y+e*v)
      ((ZMod.natCast_eq_zero_iff _ _).mp zero)
    have high : (r*y+e*v)*w = Q*y := by
      calc
        _ = r*w*y + (e*w)*v := by ring
        _ = Q*y := by rw [← eq,g.total]; ring
    exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left hyw (by omega : 0 < Q)))
      (high ▸ Nat.mul_le_mul_right w lo)

/-- Strict lower bound for a signed residue at a smaller positive coefficient. -/
def Gap (Q A B : ℕ) : Prop :=
  ∀ y e : ℕ, 0 < y → y < Q → (A*y ≡ e [MOD Q] ∨ A*y+e ≡ 0 [MOD Q]) →
    Q < B*e*y

private theorem lower_aux (f : Frame Q A p r u v X)
    (cop : r.Coprime p) (hr : 0 < r) (hy : v ≤ y) (hQ : y < Q)
    (he : (A : ZMod Q) * ↑y = ↑e ∨ (A : ZMod Q) * ↑y = -↑e)
    (digits : ∀ d ∈ quotients p r, d ≤ k) : Q < (k+2)*e*y := by
  induction r using Nat.strong_induction_on generalizing p u v X with
  | ind r ih =>
    rw [quotients, ite_eq_right hr.ne'] at digits
    have g := f.next hr
    by_cases cut : y < u + p/r*v
    · have he' : X * ↑y = ↑e ∨ X * ↑y = -↑e := by
        rcases f.sign with h|h
        · rwa [h]
        · rw [h,neg_mul]
          rcases he with h|h
          · right; rw [h]
          · left; rw [h,neg_neg]
      have le := best g f.right (f.pos.trans_le hy) hy cut he'
      have ep := Nat.lt_mul_of_div_lt (Nat.lt_succ_of_le (digits _ List.mem_cons_self)) hr
      calc
        Q = p*v + r*u := f.total
        _ < ((k+1)*r)*v + r*v := Nat.add_lt_add_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_right ep f.pos) (Nat.mul_le_mul_left r f.mono)
        _ = (k+2)*r*v := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ le) hy
    · have co : (p%r).Coprime r := by
        unfold Nat.Coprime at cop ⊢
        rwa [← Nat.gcd_rec]
      have hn : 0 < p%r := by
        by_contra! ht
        have H := g.total
        rw [show p%r=0 by omega,Nat.coprime_zero_left] at co
        rw [show p%r=0 by omega,zero_mul,add_zero,co,one_mul] at H
        rw [co] at cut
        omega
      exact ih _ g.sorted g co hn (by omega) (fun d hd => digits d (List.mem_cons_of_mem _ hd))

theorem lower (ha : 0 < A) (lt : A < Q) (cop : A.Coprime Q)
    (digits : ∀ d ∈ quotients Q A, d ≤ k) : Gap Q A (k+2) := by
  intro y e hy hyQ h
  apply lower_aux (first lt) cop ha hy hyQ _ digits
  rcases h with h|h
  · left
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  · right
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_mul,← Nat.cast_add]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.modEq_zero_iff_dvd.mp h)

private theorem upper {B : ℕ} (gap : Gap Q A B) (f : Frame Q A p r u v X) :
    ∀ d ∈ quotients p r, d ≤ B-1 := by
  induction r using Nat.strong_induction_on generalizing p u v X with
  | ind r ih =>
    by_cases hr : r = 0
    · rw [quotients,ite_eq_left hr]
      simp
    rw [quotients,ite_eq_right hr]
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · have vQ : v < Q := calc
        v = 1*v := by simp
        _ < p*v := Nat.mul_lt_mul_of_pos_right (by have := f.sorted; omega) f.pos
        _ ≤ Q := by rw [f.total]; exact Nat.le_add_right _ _
      have h := f.right
      have g : Q < B*r*v := by
        apply gap v r f.pos vQ
        rcases f.sign with eq|eq
        · left
          rw [eq,← Nat.cast_mul] at h
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h
        · right
          rw [eq,neg_mul] at h
          apply Nat.modEq_zero_iff_dvd.mpr
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          rw [Nat.cast_add,Nat.cast_mul,← h,add_neg_cancel]
      have lo : p/r*r*v ≤ Q := by
        rw [f.total]
        exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans (Nat.le_add_right _ _)
      have : p/r < B := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right (lo.trans_lt g))
      omega
    · exact ih _ (Nat.mod_lt p (Nat.pos_of_ne_zero hr)) (f.next (Nat.pos_of_ne_zero hr)) _ hd

private theorem divide_gap {q t B : ℕ} (ht : 0 < t) (gap : Gap (t*q) A B) :
    Gap q (A%q) (t*B) := by
  intro y e hy hyq he
  have c := (Nat.mod_modEq A q).mul_right y
  have h : t*q < B*(t*e)*(t*y) := by
    apply gap (t*y) (t*e) (Nat.mul_pos ht hy) (Nat.mul_lt_mul_of_pos_left hyq ht)
    rw [mul_left_comm A]
    rcases he with h|h
    · exact .inl ((c.symm.trans h).mul_left' t)
    · right
      rw [← Nat.left_distrib]
      simpa only [Nat.mul_zero] using (((c.symm.add_right e).trans h).mul_left' t)
  apply Nat.lt_of_mul_lt_mul_left (a := t)
  convert h using 1
  ring

/-- A bounded-digit numerator at a multiple gives one at the original denominator.
The new numerator is just its residue. -/
theorem descend {q t : ℕ} (hq : 2 ≤ q) (ht : 0 < t) (h : Bound (t*q) k) :
    Bound q (t*(k+2)-1) := by
  obtain ⟨A,ha,lt,cop,digits⟩ := h
  have cop' := cop.of_dvd_right (Nat.dvd_mul_left q t)
  have co : (A%q).Coprime q := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec]
    exact cop'.symm
  have pos : 1 ≤ A%q := by
    by_contra! hn
    rw [show A%q=0 by omega,Nat.coprime_zero_left] at co
    omega
  have hl := Nat.mod_lt A (by omega : q > 0)
  exact ⟨_,pos,hl,co,upper (divide_gap ht (lower ha lt cop digits)) (first hl)⟩


/-! Recover the precise neighbouring convergent when the reduced digit is large. -/
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

-- Quadratic comparisons with the periodic continued fraction [0;1,k,1,k,...].
private def F (k a b : ℕ) := a*a + k*a*b
private def G (k _a b : ℕ) := k*b*b

private theorem stepF {a b w : ℕ} (h : a+b ≤ w) :
    F k b w + (k*a*b+k*a*a) ≤ G k b w + b*b := by
  unfold F G
  nlinarith only [Nat.mul_le_mul_left k (Nat.mul_le_mul_left w h),
    Nat.mul_le_mul_left k (Nat.mul_le_mul_left a h)]

private theorem stepG {a b w : ℕ} (h : w ≤ a+k*b) :
    w*w + G k a b ≤ k*b*w+k*b*b + F k a b := by
  unfold F G
  nlinarith only [Nat.mul_le_mul_left w h,Nat.mul_le_mul_left a h]

private theorem tailQuad (hr : 0 < r) (hp : r < p)
    (digits : ∀ d ∈ quotients p r, d ≤ k) :
    F k r p < G k r p ∧ p*p < k*r*p+k*r*r := by
  induction r using Nat.strong_induction_on generalizing p with
  | ind r ih =>
    rw [quotients,ite_eq_right hr.ne'] at digits
    have hd := digits _ List.mem_cons_self
    have de := Nat.div_add_mod p r
    have lo : p%r+r ≤ p := by
      have := Nat.le_mul_of_pos_right r (Nat.div_pos hp.le hr)
      omega
    have hi : p ≤ p%r+k*r := by
      have := Nat.mul_le_mul_left r hd
      rw [mul_comm r k] at this
      omega
    have b := stepG (k := k) hi
    by_cases h : p%r = 0
    · rw [h] at hi b
      have hk : 1 ≤ k := (Nat.div_pos hp.le hr).trans_le hd
      have hk' : 2*r ≤ p := by
        have : 2 ≤ p/r := by
          by_contra! a
          have : p/r = 1 := by have := Nat.div_pos hp.le hr; omega
          rw [this,mul_one] at de
          omega
        have := Nat.mul_le_mul_left r this
        rw [mul_comm r 2] at this
        omega
      have h1 := stepF (k := k) (a := r) (b := r) (w := p) (by omega)
      have h2 := Nat.le_mul_of_pos_left r hk
      have h3 := Nat.mul_pos hr hr
      simp only [F,G,zero_mul,mul_zero,add_zero] at b
      constructor
      · nlinarith only [h1,Nat.mul_le_mul_right r h2,h3]
      · nlinarith only [b,Nat.mul_le_mul_right r h2,h3]
    · obtain ⟨x,y⟩ := ih _ (Nat.mod_lt p hr) (Nat.pos_of_ne_zero h) (Nat.mod_lt p hr)
        (fun d m => digits d (List.mem_cons_of_mem _ m))
      have a := stepF (k := k) lo
      constructor <;> omega

private def Edge (k A u v : ℕ) (X : ZMod Q) :=
  F k u v ≤ G k u v + 1 ∧ v*v ≤ k*u*v+k*u*u+1 ∧
  (G k u v < F k u v → X = -↑A) ∧
  (k*u*v+k*u*u < v*v → X = ↑A)

private theorem edgeNext (h : Edge k A u v X) {w : ℕ} (lo : u+v ≤ w)
    (hi : w ≤ u+k*v) : Edge k A v w (-X) := by
  obtain ⟨x,y,a,b⟩ := h
  have l := stepF (k := k) lo
  have r' := stepG (k := k) hi
  refine ⟨by omega,by omega,fun e => ?_,fun e => ?_⟩
  · rw [b (by omega)]
  · rw [a (by omega),neg_neg]

private theorem edgeFirst (A k : ℕ) : Edge k A 0 1 (↑A : ZMod Q) := by
  simp [Edge,F,G]

private theorem scaleF {a b c d : ℕ} (le : a*d ≤ c) (hi : G k a b < F k a b) :
    G k c (b*d) + d*d ≤ F k c (b*d) := by
  unfold F G at *
  have s := Nat.mul_le_mul_right (d*d) (Nat.succ_le_of_lt hi)
  nlinarith only [s,Nat.mul_le_mul le le,
    Nat.mul_le_mul_right (b*d) (Nat.mul_le_mul_left k le)]

private theorem tailBound {j t R : ℕ} (hi : G k (j+1) t < F k (j+1) t)
    (hr : 0 < t*R) (_hp : t*R < p) (digits : ∀ d ∈ quotients p (t*R), d ≤ k) :
    p < (t*k+j+1)*R := by
  have hd := digits (p/(t*R)) (by rw [quotients,ite_eq_right hr.ne']; exact List.mem_cons_self)
  have h := Nat.div_add_mod p (t*R)
  have a := Nat.mul_le_mul_left (t*R) hd
  by_contra! bad
  have le : (j+1)*R ≤ p%(t*R) := by nlinarith only [bad,h,a]
  have h1 := scaleF le hi
  by_cases z : p%(t*R) = 0
  · have := Nat.mul_pos (show 0 < j+1 by omega) (Nat.pos_of_mul_pos_left hr)
    omega
  have dd := digits
  rw [quotients,ite_eq_right hr.ne'] at dd
  have b := (tailQuad (k := k) (Nat.pos_of_ne_zero z) (Nat.mod_lt _ hr)
    (fun d m => dd d (List.mem_cons_of_mem _ m))).1
  omega

private theorem locate (f : Frame Q A p r u v X)
    (cop : r.Coprime p) (hr : 0 < r) (hy : v ≤ y) (hQ : y < Q)
    (edge : Edge k A u v X) (digits : ∀ d ∈ quotients p r, d ≤ k) (cu : u.Coprime v) : ∃ p r u v X, Frame Q A p r u v X ∧ 0 < r ∧ v ≤ y ∧ y < u+p/r*v ∧ p < (k+1)*r ∧ Edge k A u v X ∧ (∀ d ∈ quotients p r, d ≤ k) ∧ u.Coprime v := by
  induction r using Nat.strong_induction_on generalizing p u v X with
  | ind r ih =>
    have orig := digits
    rw [quotients, ite_eq_right hr.ne'] at digits
    have g := f.next hr
    by_cases cut : y < u + p/r*v
    · exact ⟨_,_,_,_,_,f,hr,hy,cut,Nat.lt_mul_of_div_lt
        (Nat.lt_succ_of_le (digits _ List.mem_cons_self)) hr,edge,orig,cu⟩
    · have co : (p%r).Coprime r := by
        unfold Nat.Coprime at cop ⊢
        rwa [← Nat.gcd_rec]
      have hn : 0 < p%r := by
        by_contra! ht
        have H := g.total
        rw [show p%r=0 by omega,Nat.coprime_zero_left] at co
        rw [show p%r=0 by omega,zero_mul,add_zero,co,one_mul] at H
        rw [co] at cut
        omega
      have nxt := edgeNext edge (w := u+p/r*v)
        (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.div_pos f.sorted.le hr)) _)
        (Nat.add_le_add_left (Nat.mul_le_mul_right v (digits _ List.mem_cons_self)) _)
      exact ih _ g.sorted g co hn (by omega) nxt (fun d hd => digits d (List.mem_cons_of_mem _ hd))
        ((Nat.coprime_add_mul_right_right _ _ _).mpr cu.symm)

private theorem rigid (f : Frame Q A p r u v X) (hr : 0 < r)
    (hy : v ≤ y) (cut : y < u+p/r*v) (ep : p < (k+1)*r) (y2 : 2 ≤ y)
    (low : 2*(e*y) < Q) (high : (k+2)*e*y < 2*Q)
    (he : X * ↑y = ↑e ∨ X * ↑y = -↑e) :
    X * ↑y = ↑e ∧ v = y ∧ r = e ∧ u < v := by
  have le := best (f.next hr) f.right (f.pos.trans_le hy) hy cut he
  have pp := hr.trans f.sorted
  have hq : 0 < Q := by omega
  rcases he with h|h
  · have z : ((p*y+e*u : ℕ) : ZMod Q) = 0 := by
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,← neg_neg (↑p : ZMod Q),← f.left,← h]
      ring
    have small : p*y+e*u < 2*Q := by
      apply lt_of_le_of_lt _ high
      calc
        _ ≤ (k+1)*e*y + e*y := Nat.add_le_add
          (Nat.mul_le_mul_right _ (ep.le.trans (Nat.mul_le_mul_left _ le)))
          (Nat.mul_le_mul_left _ (f.mono.trans hy))
        _ = _ := by ring
    obtain ⟨j,hj⟩ := (ZMod.natCast_eq_zero_iff _ _).mp z
    have j1 : j = 1 := by
      by_cases b : 2 ≤ j
      · have := Nat.mul_le_mul_left Q b
        rw [mul_comm Q 2] at this
        omega
      have pos := Nat.mul_pos pp (f.pos.trans_le hy)
      by_cases c : j = 0
      · rw [c,mul_zero] at hj; omega
      omega
    rw [j1,mul_one] at hj
    have vy : v = y := by
      by_contra hh
      have := Nat.mul_lt_mul_of_pos_left (show v < y by omega) pp
      have := Nat.mul_le_mul_right u le
      have := f.total
      omega
    have ce : ((r*y : ℕ) : ZMod Q) = ↑(e*v) := by
      rw [Nat.cast_mul,Nat.cast_mul,← f.right,← h]
      ring
    have ry := Nat.mul_le_mul_right y le
    have ev := Nat.mul_le_mul_left e hy
    have eq := ((ZMod.natCast_eq_natCast_iff _ _ Q).mp ce).eq_of_lt_of_lt
      (by omega : r*y < Q) (by omega : e*v < Q)
    rw [← vy] at eq
    refine ⟨h,vy,Nat.eq_of_mul_eq_mul_right f.pos eq,?_⟩
    by_contra! hn
    have uv := le_antisymm f.mono hn
    have zz : ((p+r : ℕ) : ZMod Q) = 0 := by
      have l := f.left
      rw [uv,f.right] at l
      rw [Nat.cast_add,l,add_neg_cancel]
    have b := Nat.le_of_dvd (by omega : 0 < p+r) ((ZMod.natCast_eq_zero_iff _ _).mp zz)
    have ft := f.total
    rw [uv,← add_mul] at ft
    have := Nat.mul_lt_mul_of_pos_left (by omega : 1 < v) (by omega : 0 < p+r)
    rw [mul_one] at this
    omega
  · have z : ((r*y+e*v : ℕ) : ZMod Q) = 0 := by
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,← f.right,← neg_neg (↑e : ZMod Q),← h]
      ring
    have := Nat.le_of_dvd (by have := Nat.mul_pos hr (f.pos.trans_le hy); omega : 0 < r*y+e*v)
      ((ZMod.natCast_eq_zero_iff _ _).mp z)
    have := Nat.mul_le_mul_right y le
    have := Nat.mul_le_mul_left e hy
    omega

variable {q t P R U V : ℕ} {Y : ZMod q}

private theorem aligned_bound {j : ℕ} {X : ZMod (t*q)} (g : Frame q (A%q) P R U V Y)
    (f : Frame (t*q) A p (t*R) u (t*V) X) (ht : 0 < t) (hq : 0 < q)
    (hr : 0 < R) (ep : p < (t*k+j+1)*R)
    (edge : Edge k A u (t*V) X) (hi : G k (j+1) t < F k (j+1) t)
    (init : U = 0 → Y = ↑(A%q)) (tiny : 2*R < q)
    (sg : ZMod.castHom (Nat.dvd_mul_left q t) (ZMod q) X = Y) :
    P/R ≤ t*k+2*j := by
  have l : Y * ↑u = -↑p := by
    have a := congrArg (ZMod.castHom (Nat.dvd_mul_left q t) (ZMod q)) f.left
    rw [map_mul,map_natCast,map_neg,map_natCast,sg] at a
    exact a
  have cross : P*u ≡ p*U [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
    rw [Nat.cast_mul,Nat.cast_mul,← neg_neg (↑P : ZMod q),← g.left,
      ← neg_neg (↑p : ZMod q),← l]
    ring
  have eq : q = p*V+R*u := by
    apply Nat.eq_of_mul_eq_mul_left ht
    exact f.total.trans (by ring)
  have md : u ≡ U [MOD V] := by
    apply Nat.ModEq.mul_left_cancel' hq.ne'
    calc
      q*u = V*(P*u)+R*U*u := by rw [g.total]; ring
      _ ≡ V*(p*U)+R*U*u [MOD q*V] := by
        rw [mul_comm q V]
        exact (cross.mul_left' V).add_right _
      _ = q*U := by rw [eq]; ring
  have bound : u ≤ U + j*V := by
    by_cases ex : (j+1)*V ≤ u
    · have h := scaleF ex hi
      have h1 := edge.1
      have pv := g.pos
      have vv : V = 1 := by nlinarith
      rw [vv,mul_one] at ex
      rw [vv,mul_one] at h h1
      have x := edge.2.2.1 (by rw [vv,mul_one]; omega)
      have exactu : u = j+1 := by
        by_contra ne
        have b := Nat.mul_lt_mul_of_pos_right (show j+1 < u by omega) (show 0 < u by omega)
        have c := Nat.mul_le_mul_left (j+1) ex
        have d := Nat.mul_le_mul_right t (Nat.mul_le_mul_left k ex)
        unfold F G at hi h1
        omega
      by_cases z : U = 0
      · have hY := init z
        rw [x,map_neg,map_natCast] at sg
        have modA := (ZMod.natCast_eq_natCast_iff _ _ q).mpr (Nat.mod_modEq A q)
        rw [hY,modA] at sg
        have gr := g.right
        rw [vv,Nat.cast_one,mul_one,hY,modA] at gr
        rw [gr] at sg
        have dv : q ∣ R+R := by
          apply (ZMod.natCast_eq_zero_iff _ _).mp
          rw [Nat.cast_add]; exact eq_neg_iff_add_eq_zero.mp sg.symm
        have := Nat.le_of_dvd (by omega : 0 < R+R) dv
        omega
      rw [vv,mul_one]; omega
    have dv := Nat.div_lt_of_lt_mul (show u < V*(j+1) by rw [mul_comm]; omega)
    have rem : u%V ≤ U := (show u%V = U%V from md).le.trans (Nat.mod_le _ _)
    have m := Nat.mul_le_mul_right V (show u/V ≤ j by omega)
    have := Nat.div_add_mod u V
    rw [mul_comm V] at this
    omega
  have lt : P*V+R*U < (t*k+2*j+1)*R*V+R*U := by
    calc
      _ = p*V+R*u := g.total.symm.trans eq
      _ < (t*k+j+1)*R*V+R*(U+j*V) := Nat.add_lt_add_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right ep g.pos) (Nat.mul_le_mul_left _ bound)
      _ = _ := by ring
  have h := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_right lt)
  have := Nat.lt_of_mul_lt_mul_right ((Nat.div_mul_le_self P R).trans_lt h)
  omega

private theorem digit_bound {j : ℕ} (init : U = 0 → Y = ↑(A%q))
    (hi : G k (j+1) t < F k (j+1) t) (hk : 2 ≤ k) (g : Frame q (A%q) P R U V Y) (hr : 0 < R)
    (ht : 2 ≤ t) (hq : 2 ≤ q) (ha : 0 < A) (lt : A < t*q)
    (cop : A.Coprime (t*q)) (digits : ∀ d ∈ quotients (t*q) A, d ≤ k) :
    P/R ≤ t*k+2*j := by
  by_contra! bad
  have tv : 2 ≤ t*V := ht.trans (Nat.le_mul_of_pos_right _ g.pos)
  have hv : V < q := calc
    V = 1*V := by simp
    _ < P*V := Nat.mul_lt_mul_of_pos_right (by have := g.sorted; omega) g.pos
    _ ≤ q := by rw [g.total]; exact Nat.le_add_right _ _
  have big : (P/R)*(R*V) ≤ q := by
    rw [← mul_assoc,g.total]
    exact (Nat.mul_le_mul_right V (Nat.div_mul_le_self _ _)).trans (Nat.le_add_right _ _)
  have kt := Nat.mul_le_mul_left t hk
  have b1 : 2*t < P/R := by nlinarith
  have b2 : (k+2)*t < 2*(P/R) := by nlinarith
  have low : 2*(t*R*(t*V)) < t*q := by
    calc
      _ = t*(2*t*(R*V)) := by ring
      _ < t*q := Nat.mul_lt_mul_of_pos_left
        ((Nat.mul_lt_mul_of_pos_right b1 (Nat.mul_pos hr g.pos)).trans_le big) (by omega)
  have high : (k+2)*(t*R)*(t*V) < 2*(t*q) := by
    calc
      _ = t*((k+2)*t*(R*V)) := by ring
      _ < t*(2*(P/R)*(R*V)) := Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_right b2 (Nat.mul_pos hr g.pos)) (by omega)
      _ ≤ 2*(t*q) := by rw [mul_assoc 2,← mul_assoc t,mul_comm t 2,mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ big)
  obtain ⟨p,r,u,v,X,f,h,hy,cut,ep,edge,tail,_⟩ := locate (first lt) cop ha
    (show 1 ≤ t*V by omega) (Nat.mul_lt_mul_of_pos_left hv (by omega)) (edgeFirst A k) digits (by decide)
  let _ : NeZero (t*q) := ⟨by omega⟩
  let π := ZMod.castHom (Nat.dvd_mul_left q t) (ZMod q)
  have signs : π X = Y ∨ π X = -Y := by
    have modA := (ZMod.natCast_eq_natCast_iff _ _ q).mpr (Nat.mod_modEq A q)
    rcases f.sign with e|e <;> rcases g.sign with a|a <;>
      simp only [e,a,map_neg,map_natCast,modA,neg_neg] <;> simp
  have lift (w : ℕ) (b : π X * ↑V = ↑w) :
      X * ↑(t*V) = (↑(t*w) : ZMod (t*q)) := by
    let n := X.val
    have xn : (n : ZMod (t*q)) = X := ZMod.natCast_zmod_val X
    have m : n*V ≡ w [MOD q] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
      rw [Nat.cast_mul,← map_natCast π n,xn,b]
    have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (m.mul_left' t)
    rw [mul_left_comm t, Nat.cast_mul,xn] at eq
    exact eq
  have sg : π X = Y := by
    rcases signs with a|a
    · exact a
    have ne : X * ↑(t*V) = -(↑(t*R) : ZMod (t*q)) := by
      have hneg : π X * ↑V + ↑R = 0 := by rw [a,neg_mul,g.right,neg_add_cancel]
      let n := X.val
      have xn : (n : ZMod (t*q)) = X := ZMod.natCast_zmod_val X
      have m : q ∣ n*V+R := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        rw [Nat.cast_add,Nat.cast_mul,← map_natCast π n,xn,hneg]
      apply eq_neg_of_add_eq_zero_left
      rw [← xn,← Nat.cast_mul,← Nat.cast_add,mul_left_comm n,← mul_add]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.mul_dvd_mul_left _ m)
    have pos := (rigid f h hy cut ep tv low high (.inr ne)).1
    have z : t*q ∣ t*R+t*R := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_add]
      exact eq_neg_iff_add_eq_zero.mp (pos.symm.trans ne)
    have hh := Nat.mul_pos (by omega : 0 < t) hr
    have := Nat.le_of_dvd (by omega : 0 < t*R+t*R) z
    have := Nat.le_mul_of_pos_right (t*R) (by omega : 0 < t*V)
    omega
  obtain ⟨_,ev,er,uv⟩ := rigid f h hy cut ep tv low high (.inl (lift R (by rw [sg,g.right])))
  subst v
  subst r
  have tiny : 2*R < q := by
    have hv' := Nat.le_mul_of_pos_right R g.pos
    have b3 : 2 < P/R := by omega
    exact (Nat.mul_lt_mul_of_pos_right b3 hr).trans_le
      ((Nat.mul_le_mul_left _ hv').trans big)
  exact (Nat.not_le_of_lt bad) (aligned_bound g f (by omega) (by omega) hr
    (tailBound hi h f.sorted tail) edge hi init tiny sg)

private theorem all_digits {j : ℕ} (hi : G k (j+1) t < F k (j+1) t) (hk : 2 ≤ k)
    (init : U = 0 → Y = ↑(A%q)) (g : Frame q (A%q) P R U V Y)
    (ht : 2 ≤ t) (hq : 2 ≤ q) (ha : 0 < A) (lt : A < t*q)
    (cop : A.Coprime (t*q)) (digits : ∀ d ∈ quotients (t*q) A, d ≤ k) :
    ∀ d ∈ quotients P R, d ≤ t*k+2*j := by
  induction R using Nat.strong_induction_on generalizing P U V Y with
  | ind R ih =>
    by_cases hr : R = 0
    · rw [quotients,ite_eq_left hr]
      simp
    rw [quotients,ite_eq_right hr]
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact digit_bound init hi hk g (Nat.pos_of_ne_zero hr) ht hq ha lt cop digits
    · exact ih _ (Nat.mod_lt _ (Nat.pos_of_ne_zero hr)) (fun h => False.elim (g.pos.ne' h)) (g.next (Nat.pos_of_ne_zero hr)) _ hd

theorem residue_upper {q t j : ℕ} (hk : 2 ≤ k)
    (hi : k*t*t < (j+1)*(j+1)+k*(j+1)*t) (hq : 2 ≤ q) (ht : 2 ≤ t)
    (ha : 0 < A) (lt : A < t*q) (cop : A.Coprime (t*q))
    (digits : ∀ d ∈ quotients (t*q) A, d ≤ k) :
    ∀ d ∈ quotients q (A%q), d ≤ t*k+2*j :=
  all_digits (j := j) hi hk (fun _ => rfl) (first (Nat.mod_lt _ (by omega))) ht hq ha lt cop digits

private theorem twoDigits (hr : 0 < r) (hp : r < p)
    (digits : ∀ d ∈ quotients p r, d ≤ k) : 2 ≤ k := by
  induction r using Nat.strong_induction_on generalizing p with
  | ind r ih =>
    rw [quotients,ite_eq_right hr.ne'] at digits
    by_cases z : p%r = 0
    · have hd := digits _ List.mem_cons_self
      have h := Nat.div_add_mod p r
      by_contra! a
      have : p/r = 1 := by have := Nat.div_pos hp.le hr; omega
      rw [this,mul_one] at h
      omega
    exact ih _ (Nat.mod_lt _ hr) (Nat.pos_of_ne_zero z) (Nat.mod_lt _ hr)
      (fun d m => digits d (List.mem_cons_of_mem _ m))

theorem residue_descent {q t : ℕ} (hq : 2 ≤ q) (ht : 2 ≤ t)
    (ha : 0 < A) (lt : A < t*q) (cop : A.Coprime (t*q))
    (digits : ∀ d ∈ quotients (t*q) A, d ≤ k) :
    ∀ d ∈ quotients q (A%q), d ≤ t*(k+2)-2 := by
  have hi : k*t*t < (t-1+1)*(t-1+1)+k*(t-1+1)*t := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)]
    nlinarith
  rw [show t*(k+2)-2 = t*k+2*(t-1) by rw [Nat.mul_add]; omega]
  exact residue_upper (twoDigits ha lt digits) hi hq ht ha lt cop digits

theorem descend_two {q t : ℕ} (hq : 2 ≤ q) (ht : 2 ≤ t) (h : Bound (t*q) k) :
    Bound q (t*(k+2)-2) := by
  obtain ⟨A,ha,lt,cop,digits⟩ := h
  have cop' := cop.of_dvd_right (Nat.dvd_mul_left q t)
  have co : (A%q).Coprime q := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec]
    exact cop'.symm
  have pos : 1 ≤ A%q := by
    by_contra! hn
    rw [show A%q=0 by omega,Nat.coprime_zero_left] at co
    omega
  have hl := Nat.mod_lt A (by omega : q > 0)
  exact ⟨_,pos,hl,co,residue_descent hq ht ha lt cop digits⟩


/-- The residue rule attains its worst case for every multiplier up to k+1.
The minimax over alternative numerators can be smaller. -/
theorem residue_attained (k t : ℕ) (hk : 2 ≤ k) (ht : 2 ≤ t) (le : t ≤ k+1) :
    ∃ q A : ℕ, q = t*(k+2)-2 ∧ 2 ≤ q ∧ 0 < A ∧ A < t*q ∧ A.Coprime (t*q) ∧
      (∀ d ∈ quotients (t*q) A, d ≤ k) ∧ quotients q (A%q) = [q] := by
  let q := t*(k+2)-2
  have hq : 2 ≤ q := by
    have := Nat.mul_le_mul ht (show 4 ≤ k+2 by omega)
    unfold q
    omega
  refine ⟨q,q+1,rfl,hq,by omega,?_⟩
  have out : quotients q ((q+1)%q) = [q] := by
    have m : (q+1)%q = 1 := by rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : 1 < q)]
    have z : quotients 1 0 = [] := by rw [quotients]; simp
    rw [m,quotients]
    simp [Nat.mod_one,z]
  suffices w : ∃ l : List ℕ, Valid k l ∧ den l = t*q ∧ num l = q+1 ∧ quotients (den l) (num l) = l ∧
      (num l).Coprime (den l) ∧ num l < den l by
    obtain ⟨l,v,e,a,h,c,b⟩ := w
    rw [e,a] at h c b
    exact ⟨b,c,by rw [h]; exact fun d hd => (v d hd).2,out⟩
  rcases t with _|(_|(_|m))
  · omega
  · omega
  · have val : Valid k [1,1,k] := by
      intro d hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      omega
    obtain ⟨_,b,c,h⟩ := recover val (show 2 ≤ 2 by decide)
    refine ⟨[1,1,k] ++ [2],?_,?_,?_,h,c,b⟩
    · intro d hd
      simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
      omega
    · simp only [den,act,List.cons_append,List.nil_append,q]
      omega
    · simp only [num,act,List.cons_append,List.nil_append,q]
      omega
  · have val : Valid k [m+2,1,k,1] := by
      intro d hd
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      omega
    obtain ⟨_,b,c,h⟩ := recover val (show 2 ≤ m+2 by omega)
    have eq : q = (m+3)*k+2*m+4 := by
      change (m+3)*(k+2)-2 = (m+3)*k+2*m+4
      rw [Nat.mul_add]
      omega
    refine ⟨[m+2,1,k,1] ++ [m+2],?_,?_,?_,h,c,b⟩
    · intro d hd
      simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
      omega
    · rw [eq]
      simp only [den,act,List.cons_append,List.nil_append,Nat.succ_eq_add_one]
      ring
    · rw [eq]
      simp only [num,act,List.cons_append,List.nil_append,Nat.succ_eq_add_one]
      ring


private theorem noRoot (hk : 2 ≤ k) (ht : 0 < t) (j : ℕ) :
    j*j+k*j*t ≠ k*t*t := by
  induction t using Nat.strong_induction_on generalizing j with
  | ind t ih =>
    intro eq
    have jp : 0 < j := by
      by_contra! h
      rw [show j = 0 by omega] at eq
      have := Nat.mul_pos (Nat.mul_pos (show 0 < k by omega) ht) ht
      simp at eq
      omega
    have lt : j < t := by
      by_contra! h
      have := Nat.mul_le_mul_right t (Nat.mul_le_mul_left k h)
      have := Nat.mul_pos jp jp
      omega
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le lt.le
    have small : k*a ≤ j := by
      apply Nat.le_of_mul_le_mul_right _ ht
      nlinarith only [eq,ha,Nat.mul_le_mul_left (k*t) ha.ge,
        Nat.mul_le_mul_left j lt.le]
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le small
    apply ih a (by omega) (by omega) b
    rw [ha,hb] at eq
    nlinarith only [eq]

theorem threshold (hk : 2 ≤ k) (ht : 2 ≤ t) :
    ∃ j : ℕ, j*j+k*j*t < k*t*t ∧ k*t*t < (j+1)*(j+1)+k*(j+1)*t := by
  have h : ∃ i : ℕ, k*t*t < i*i+k*i*t := ⟨t,by nlinarith⟩
  have a := Nat.find_spec h
  have b : Nat.find h ≠ 0 := by intro e; rw [e] at a; simp at a
  let j := Nat.find h - 1
  have e : Nat.find h = j+1 := by unfold j; omega
  have c := Nat.find_min h (show j < Nat.find h by omega)
  rw [e] at a
  exact ⟨j,lt_of_le_of_ne (le_of_not_gt c) (noRoot hk (by omega) j),a⟩

private def turn (d : ℕ) (x : ZMod t × ZMod t) : ZMod t × ZMod t :=
  (d * x.1 + x.2, x.1)

private theorem turn_inj (d : ℕ) : Function.Injective (turn (t := t) d) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simp only [turn, Prod.mk.injEq] at h
  obtain ⟨h, rfl⟩ := h
  exact Prod.ext rfl (add_left_cancel h)

private theorem period [NeZero t] {f : ZMod t × ZMod t → ZMod t × ZMod t}
    (inj : Function.Injective f) (x : ZMod t × ZMod t) :
    ∃ n : ℕ, f^[n+1] x = x := by
  obtain ⟨i,j,h,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] x)
  wlog lt : i < j generalizing i j with w
  · exact w j i h.symm e.symm (by omega)
  refine ⟨j-i-1, inj.iterate i ?_⟩
  rw [← Function.iterate_add_apply, show i + (j-i-1+1) = j by omega]
  exact e.symm

private def Tail (k a b : ℕ) := ∃ w : List ℕ, Valid k w ∧
  den (w ++ [2]) = b ∧ num (w ++ [2]) = a

private theorem prepend {a b d : ℕ} (w : Tail k a b) (hd : 1 ≤ d) (le : d ≤ k) :
    Tail k b (d*b+a) := by
  obtain ⟨l,h,rfl,rfl⟩ := w
  refine ⟨d :: l,?_,rfl,rfl⟩
  intro e he
  exact (List.mem_cons.mp he).elim (fun z => z.symm ▸ And.intro hd le) (h e)

private theorem seed (hk : 2 ≤ k) (ht : 2 ≤ t) :
    ∃ a b : ℕ, Tail k a b ∧ 0 < b ∧ t ∣ b := by
  let _ : NeZero t := ⟨by omega⟩
  let x : ZMod t × ZMod t := (2,1)
  have path (n : ℕ) : ∃ a b : ℕ, Tail k a b ∧ 0 < b ∧
      ((b : ZMod t),(a : ZMod t)) = (turn 1)^[n] x := by
    induction n with
    | zero =>
      exact ⟨1,2,⟨[],by simp [Valid],rfl,rfl⟩,by decide,by simp [x]⟩
    | succ n ih =>
      obtain ⟨a,b,w,p,e⟩ := ih
      refine ⟨_,_,prepend w (d := 1) (by decide) (by omega),by omega,?_⟩
      rw [Function.iterate_succ_apply',← e]
      simp [turn]
  obtain ⟨m,hm⟩ := period (turn_inj 1) ((0,1) : ZMod t × ZMod t)
  let f := turn (t := t) 1
  have fix : f^[3*(m+1)] (0,1) = (0,1) := by
    rw [show 3*(m+1) = (m+1)+((m+1)+(m+1)) by omega]
    simp only [Function.iterate_add_apply,f,hm]
  rw [show 3*(m+1) = 3*m+3 by omega,Function.iterate_add_apply] at fix
  have start : f^[3] (0,1) = x := by simp [Function.iterate_succ_apply',f,turn,x,one_add_one_eq_two]
  rw [start] at fix
  obtain ⟨a,b,w,p,e⟩ := path (3*m)
  exact ⟨a,b,w,p,(ZMod.natCast_eq_zero_iff _ _).mp (congrArg Prod.fst (e.trans fix))⟩

private theorem nearTail {j : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (low : j*j+k*j*t < k*t*t) (N : ℕ) :
    ∃ u V : ℕ, Tail k u (t*V) ∧ N < V ∧ j*V < u := by
  obtain ⟨a,b,w,p,dv⟩ := seed hk ht
  let _ : NeZero t := ⟨by omega⟩
  let f := turn (t := t) 1 ∘ turn k
  let x : ZMod t × ZMod t := (b,a)
  have path (n : ℕ) : ∃ u v : ℕ, Tail k u v ∧ n < v ∧
      ((v : ZMod t),(u : ZMod t)) = f^[n] x ∧
      F k u v + G k a b = F k a b + G k u v := by
    induction n with
    | zero => exact ⟨a,b,w,p,rfl,rfl⟩
    | succ n ih =>
      obtain ⟨u,v,z,h,e,id⟩ := ih
      refine ⟨_,_,prepend (prepend z (d := k) (by omega) le_rfl) (d := 1)
        (by decide) (by omega),?_,?_,?_⟩
      · have := Nat.le_mul_of_pos_left v (show 0 < k by omega)
        omega
      · rw [Function.iterate_succ_apply',← e]
        simp [f,turn]
      · unfold F G at *
        nlinarith only [id]
  obtain ⟨m,hm⟩ := period (f := f) ((turn_inj 1).comp (turn_inj k)) x
  have fix (l : ℕ) : f^[l*(m+1)] x = x := by
    induction l with
    | zero => simp
    | succ l ih => rw [Nat.succ_mul,Function.iterate_add_apply,hm,ih]
  let L := N+G k a b
  obtain ⟨u,v,z,h,e,id⟩ := path (t*L*(m+1))
  rw [fix] at e
  have zero : (v : ZMod t) = 0 :=
    (congrArg Prod.fst e).trans ((ZMod.natCast_eq_zero_iff _ _).mpr dv)
  obtain ⟨V,rfl⟩ := (ZMod.natCast_eq_zero_iff _ _).mp zero
  have big : L < V := Nat.lt_of_mul_lt_mul_left
    ((Nat.le_mul_of_pos_right (t*L) (show 0 < m+1 by omega)).trans_lt h)
  unfold L at big
  refine ⟨u,V,z,by omega,?_⟩
  by_contra! small
  have gap : F k u (t*V)+V*V ≤ G k u (t*V) := by
    unfold F G
    nlinarith only [Nat.mul_le_mul small small,
      Nat.mul_le_mul_right (t*V) (Nat.mul_le_mul_left k small),
      Nat.mul_le_mul_right (V*V) (Nat.succ_le_of_lt low)]
  have := Nat.le_mul_of_pos_right V (show 0 < V by omega)
  omega

private theorem reverseDen (C : List ℕ) : den C.reverse = den C := by
  induction C with
  | nil => rfl
  | cons d C ih =>
    rw [List.reverse_cons]
    change (act (C.reverse ++ [d]) (1,0)).1 = d * den C + num C
    rw [act_append,show act [d] (1,0) = (d,1) by simp [act],linear]
    simp only [ih,(flip C).1,mul_one,one_mul,mul_comm]

-- Mirror the tail about the large digit. The two signed identities survive
-- reduction from t*q to q because the central denominator is t*V.
private theorem mirror {b S : ℕ} (hk : 2 ≤ k) (w : Tail k u (t*V))
    (wR : Tail k S (t*R))
    (be : b = k*(t*R)+S) (qe : q = b*V+R*u) :
    ∃ A : ℕ, 0 < A ∧ A < t*q ∧ A.Coprime (t*q) ∧
      (∀ d ∈ quotients (t*q) A, d ≤ k) ∧
      ∃ W : ZMod q, (W = ↑(A%q) ∨ W = -↑(A%q)) ∧ W*↑V = ↑R ∧ W*↑u = -↑b := by
  obtain ⟨l,val,denC,numC⟩ := w
  obtain ⟨lR,valR,denR,numR⟩ := wR
  let C := l ++ [2]
  let L := C.reverse ++ (k :: lR)
  have valid : Valid k L := by
    intro d h
    unfold L C at h
    simp only [List.mem_append,List.mem_reverse,List.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with (m|m)|(m|m)
    · exact val d m
    · omega
    · omega
    · exact valR d m
  let c := num C.reverse
  let z := (act C.reverse (0,1)).2
  let A := c*b+z*(t*R)
  have v : den C = t*V := denC
  have a : num C = u := numC
  have det : (t*V)*z = c*u+1 ∨ c*u = (t*V)*z+1 := by
    have h := unimodular C.reverse
    rw [reverseDen,(flip C).1,v,a] at h
    exact h
  have actC : act (lR ++ [2]) (1,0) = (t*R,S) := Prod.ext denR numR
  have calcC : act (L ++ [2]) (1,0) = (t*q,A) := by
    unfold L
    rw [List.append_assoc,act_append,List.cons_append]
    rw [act,actC]
    change act C.reverse (k*(t*R)+S,t*R) = _
    rw [← be,linear,reverseDen,v,(flip C).1,a]
    apply Prod.ext
    · dsimp only
      rw [qe]
      ring
    · rfl
  obtain ⟨ha,lt,co,hq⟩ := recover valid (show 2 ≤ 2 by decide)
  have n : num (L ++ [2]) = A := congrArg Prod.snd calcC
  have d : den (L ++ [2]) = t*q := congrArg Prod.fst calcC
  rw [n] at ha
  rw [n,d] at lt co hq
  refine ⟨A,ha,lt,co,?_,?_⟩
  · rw [hq]
    intro i hi
    rcases List.mem_append.mp hi with h|h
    · exact (valid i h).2
    · simpa only [List.mem_singleton.mp h] using hk
  have m := (ZMod.natCast_eq_natCast_iff _ _ q).mpr (Nat.mod_modEq A q)
  have cz : (↑(c*q) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_mul_left _ _)
  have tz : (↑(t*z*q) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_mul_left _ _)
  rcases det with h|h
  · have h1 : A*V = c*q+R := by unfold A; rw [qe]; nlinarith only [congrArg (· * R) h]
    have h2 : A*u+b = t*z*q := by unfold A; rw [qe]; nlinarith only [congrArg (· * b) h]
    refine ⟨↑A,.inl m.symm,?_,?_⟩
    · rw [← Nat.cast_mul,h1,Nat.cast_add,cz,zero_add]
    · apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_mul,← Nat.cast_add,h2,tz]
  · have h1 : A*V+R = c*q := by unfold A; rw [qe]; nlinarith only [congrArg (· * R) h]
    have h2 : A*u = t*z*q+b := by unfold A; rw [qe]; nlinarith only [congrArg (· * b) h]
    refine ⟨-↑A,.inr (congrArg Neg.neg m.symm),?_,?_⟩
    · rw [neg_mul,neg_eq_iff_eq_neg]
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_mul,← Nat.cast_add,h1,cz]
    · rw [neg_mul,← Nat.cast_mul,h2,Nat.cast_add,tz,zero_add]

private theorem forceDigit {j b S : ℕ} (hr : 0 < R) (hq : 2 ≤ q) (hv2 : 2 ≤ V)
    (big : 4 ≤ t*k) (high : j*V < u) (highR : j*R < S) (be : b = k*(t*R)+S) (qe : q = b*V+R*u)
    (co : (A%q).Coprime q) (W : ZMod q) (sign : W = ↑(A%q) ∨ W = -↑(A%q))
    (right : W*↑V = ↑R) (left : W*↑u = -↑b) :
    ∃ d ∈ quotients q (A%q), t*k+2*j ≤ d := by
  by_contra! fail
  have hv : 0 < V := by omega
  let B := t*k+2*j-1
  have dig : ∀ d ∈ quotients q (A%q), d ≤ B := fun d h => by
    have := fail d h
    unfold B
    omega
  have eq : B+1 = t*k+2*j := by unfold B; omega
  have lo : (B+1)*R*V < q := by
    rw [qe,be,eq]
    nlinarith only [Nat.mul_lt_mul_of_pos_right high hr,Nat.mul_lt_mul_of_pos_right highR hv]
  have sq := Nat.mul_pos hr hv
  have low : 2*(R*V) < q := by
    rw [eq,mul_assoc] at lo
    exact (Nat.mul_lt_mul_of_pos_right (show 2 < t*k+2*j by omega) sq).trans lo
  have hi : (B+2)*R*V < 2*q := by
    rw [mul_assoc] at lo ⊢
    have := Nat.le_mul_of_pos_left (R*V) (show 0 < B+1 by omega)
    rw [show B+2 = B+1+1 by omega,add_mul,one_mul]
    omega
  have vq : V < q := by have := Nat.le_mul_of_pos_left V hr; omega
  have pos : 0 < A%q := by
    by_contra! hn
    rw [show A%q=0 by omega,Nat.coprime_zero_left] at co
    omega
  obtain ⟨p,r,a,v,X,f,h,hy,cut,ep,_,_,_⟩ := locate (first (Nat.mod_lt A (by omega : 0 < q)))
    co pos hv vq (edgeFirst (A%q) B) dig (by decide)
  have s : X = W ∨ X = -W := by
    rcases f.sign with g|g <;> rcases sign with l|l <;> simp [g,l]
  have ex : X = W := by
    rcases s with z|z
    · exact z
    have ne : X*↑V = -↑R := by rw [z,neg_mul,right]
    have one : 2 ≤ V := by omega
    have pos' := (rigid f h hy cut ep one low hi (.inr ne)).1
    have dv : q ∣ R+R := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_add]
      exact eq_neg_iff_add_eq_zero.mp (pos'.symm.trans ne)
    have := Nat.le_of_dvd (by omega : 0 < R+R) dv
    have := Nat.le_mul_of_pos_right R hv
    omega
  obtain ⟨_,ev,er,uv⟩ := rigid f h hy cut ep (by omega) low hi (.inl (by rw [ex,right]))
  subst X
  subst v
  subst r
  have cross : p*u ≡ b*a [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
    rw [Nat.cast_mul,Nat.cast_mul,← neg_neg (↑p : ZMod q),← f.left,
      ← neg_neg (↑b : ZMod q),← left]
    ring
  have md : u ≡ a [MOD V] := by
    apply Nat.ModEq.mul_left_cancel' (show q ≠ 0 by omega)
    calc
      q*u = V*(p*u)+R*a*u := by rw [f.total]; ring
      _ ≡ V*(b*a)+R*a*u [MOD q*V] := by
        rw [mul_comm q V]
        exact (cross.mul_left' V).add_right _
      _ = q*a := by rw [qe]; ring
  have rem : u%V = a := (show u%V = a%V from md).trans (Nat.mod_eq_of_lt uv)
  have bound : j*V+a ≤ u := by
    have m := Nat.mul_le_mul_left V ((Nat.le_div_iff_mul_le hv).mpr high.le)
    rw [mul_comm V j] at m
    have d := Nat.div_add_mod u V
    omega
  have e := f.total.symm.trans qe
  rw [be] at e
  rw [eq] at ep
  nlinarith only [e,Nat.mul_le_mul_right R bound,Nat.mul_lt_mul_of_pos_right ep hv,
    Nat.mul_lt_mul_of_pos_right high hr,Nat.mul_lt_mul_of_pos_right highR hv]

/-- The maximum is achieved at arbitrarily large denominators for each multiplier
and each input alphabet. The inequalities specify the floor without real arithmetic. -/
theorem residue_exact {j : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (low : j*j + k*j*t < k*t*t) (hi : k*t*t < (j+1)*(j+1)+k*(j+1)*t) (N : ℕ) :
    ∃ q A : ℕ, N < q ∧ 2 ≤ q ∧ 0 < A ∧ A < t*q ∧ A.Coprime (t*q) ∧
      (∀ d ∈ quotients (t*q) A, d ≤ k) ∧
      t*k+2*j ∈ quotients q (A%q) := by
  obtain ⟨u,V,w,v,h⟩ := nearTail hk ht low (N+1)
  let b := k*(t*V)+u
  let q := b*V+V*u
  have hv : 0 < V := by omega
  have qv : V ≤ q := by
    have bp : 0 < b := by unfold b; omega
    exact (Nat.le_mul_of_pos_left V bp).trans (Nat.le_add_right _ _)
  have hq : 2 ≤ q := by omega
  obtain ⟨A,ha,lt,cop,dig,W,s,r,l⟩ := mirror (q := q) (b := b) hk w w rfl rfl
  have co : (A%q).Coprime q := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec]
    exact (cop.of_dvd_right (Nat.dvd_mul_left q t)).symm
  obtain ⟨d,m,g⟩ := forceDigit (t := t) (k := k) (b := b) hv hq (by omega : 2 ≤ V)
    (Nat.mul_le_mul ht hk) h h rfl rfl co W s r l
  have eq := le_antisymm (residue_upper hk hi hq ht ha lt cop dig d m) g
  exact ⟨q,A,by omega,hq,ha,lt,cop,dig,eq ▸ m⟩

theorem descend_cut {j : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (hi : k*t*t < (j+1)*(j+1)+k*(j+1)*t)
    (hq : 2 ≤ q) (h : Bound (t*q) k) : Bound q (t*k+2*j) := by
  obtain ⟨A,ha,lt,cop,digits⟩ := h
  have co : (A%q).Coprime q := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec]
    exact (cop.of_dvd_right (Nat.dvd_mul_left q t)).symm
  have pos : 1 ≤ A%q := by
    by_contra! hn
    rw [show A%q=0 by omega,Nat.coprime_zero_left] at co
    omega
  exact ⟨_,pos,Nat.mod_lt A (by omega),co,residue_upper hk hi hq ht ha lt cop digits⟩

/-- The first loss of sharpness of the original two-unit saving is exactly k+2. -/
theorem residue_saturation_iff (hk : 2 ≤ k) (ht : 2 ≤ t) :
    (∃ q A : ℕ, 2 ≤ q ∧ 0 < A ∧ A < t*q ∧ A.Coprime (t*q) ∧
      (∀ d ∈ quotients (t*q) A, d ≤ k) ∧
      t*(k+2)-2 ∈ quotients q (A%q)) ↔ t ≤ k+1 := by
  constructor
  · rintro ⟨q,A,hq,ha,lt,co,dig,mem⟩
    by_contra! h
    have hi : k*t*t < (t-2+1)*(t-2+1)+k*(t-2+1)*t := by
      obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (show k+2 ≤ t by omega)
      rw [show t-2+1 = k+m+1 by omega,e]
      nlinarith only [Nat.zero_le (k*m),Nat.zero_le m,Nat.zero_le (m*m)]
    have z := residue_upper hk hi hq ht ha lt co dig _ mem
    rw [Nat.mul_add t k 2] at z
    omega
  · intro le
    obtain ⟨q,A,e,hq,ha,lt,co,dig,h⟩ := residue_attained k t hk ht le
    exact ⟨q,A,hq,ha,lt,co,dig,by rw [h,← e]; exact List.mem_cons_self⟩

private theorem prescribedTail {j D x₀ : ℕ} (hd : 0 < D) (hc : x₀.Coprime (t*D)) (hk : 2 ≤ k) (ht : 2 ≤ t)
    (low : j*j+k*j*t < k*t*t) (N : ℕ) :
    ∃ u V : ℕ, Tail k u (t*V) ∧ N < V ∧ j*V < u ∧ D ∣ V ∧ u ≡ x₀ [MOD D] := by
  have hm := Nat.mul_pos (show 0 < t by omega) hd
  obtain ⟨l,valid,p,dv,num⟩ := LocalLift.liftWord hm hc
  let a := Zaremba.num (l ++ [2])
  let b := den (l ++ [2])
  have w : Tail k a b := ⟨l,fun i m => ⟨(valid i m).1,(valid i m).2.trans hk⟩,rfl,rfl⟩
  let _ : NeZero (t*D) := ⟨hm.ne'⟩
  let f := turn (t := t*D) 1 ∘ turn k
  let x : ZMod (t*D) × ZMod (t*D) := (b,a)
  have path (n : ℕ) : ∃ u v : ℕ, Tail k u v ∧ n < v ∧
      ((v : ZMod (t*D)),(u : ZMod (t*D))) = f^[n] x ∧
      F k u v + G k a b = F k a b + G k u v := by
    induction n with
    | zero => exact ⟨a,b,w,p,rfl,rfl⟩
    | succ n ih =>
      obtain ⟨u,v,z,h,e,id⟩ := ih
      refine ⟨_,_,prepend (prepend z (d := k) (by omega) le_rfl) (d := 1)
        (by decide) (by omega),?_,?_,?_⟩
      · have := Nat.le_mul_of_pos_left v (show 0 < k by omega)
        omega
      · rw [Function.iterate_succ_apply',← e]
        simp [f,turn]
      · unfold F G at *
        nlinarith only [id]
  obtain ⟨m,fixm⟩ := period (f := f) ((turn_inj 1).comp (turn_inj k)) x
  have fix (l : ℕ) : f^[l*(m+1)] x = x := by
    induction l with
    | zero => simp
    | succ l ih => rw [Nat.succ_mul,Function.iterate_add_apply,fixm,ih]
  let L := N+G k a b
  obtain ⟨u,v,z,h,e,id⟩ := path (t*L*(m+1))
  rw [fix] at e
  have zero : (v : ZMod (t*D)) = 0 :=
    (congrArg Prod.fst e).trans ((ZMod.natCast_eq_zero_iff _ _).mpr dv)
  have div := (ZMod.natCast_eq_zero_iff _ _).mp zero
  have su : u ≡ a [MOD t*D] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (congrArg Prod.snd e)
  obtain ⟨V,rfl⟩ := dvd_trans (Nat.dvd_mul_right t D) div
  have dd : D ∣ V := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < t) div
  have big : L < V := Nat.lt_of_mul_lt_mul_left
    ((Nat.le_mul_of_pos_right (t*L) (show 0 < m+1 by omega)).trans_lt h)
  unfold L at big
  refine ⟨u,V,z,by omega,?_,dd,(su.trans num).of_dvd (Nat.dvd_mul_left D t)⟩
  by_contra! small
  have gap : F k u (t*V)+V*V ≤ G k u (t*V) := by
    unfold F G
    nlinarith only [Nat.mul_le_mul small small,
      Nat.mul_le_mul_right (t*V) (Nat.mul_le_mul_left k small),
      Nat.mul_le_mul_right (V*V) (Nat.succ_le_of_lt low)]
  have := Nat.le_mul_of_pos_right V (show 0 < V by omega)
  omega


/-- Prescribe the signed residue while forcing the extreme digit in both
directions. The inverse condition is multiplication in the residue ring. -/
theorem prescribed_peak {j D x : ℕ} (hd : 0 < D) (hc : x.Coprime (t*D))
    (hk : 2 ≤ k) (ht : 2 ≤ t) (low : j*j+k*j*t < k*t*t) (N : ℕ) :
    ∃ q A : ℕ, N < q ∧ 2 ≤ q ∧ D ∣ q ∧ 0 < A ∧ A < t*q ∧ A.Coprime (t*q) ∧
      (∀ d ∈ quotients (t*q) A, d ≤ k) ∧
      ∃ W : ZMod q, (W = ↑(A%q) ∨ W = -↑(A%q)) ∧
      (∃ h : D ∣ q, ZMod.castHom h (ZMod D) W = -↑x) ∧
      ∀ B : ℕ, B < q → B.Coprime q →
      ((B : ZMod q) = W ∨ (B : ZMod q) = -W ∨ (B : ZMod q)*W = 1 ∨ (B : ZMod q)*W = -1) →
      ∃ d ∈ quotients q B, t*k+2*j ≤ d := by
  obtain ⟨u,V,w,v,h,dv,du⟩ := prescribedTail hd (Nat.coprime_one_left (t*D)) hk ht low (N+1)
  obtain ⟨s,R,z,r,g,dr,ds⟩ := prescribedTail hd hc hk ht low (N+1)
  let b := k*(t*R)+s
  let q := b*V+R*u
  have hv : 0 < V := by omega
  have hr : 0 < R := by omega
  have qv : V ≤ q := by
    have bp : 0 < b := by unfold b; omega
    exact (Nat.le_mul_of_pos_left V bp).trans (Nat.le_add_right _ _)
  have hq : 2 ≤ q := by omega
  have dq : D ∣ q := dvd_add (dvd_mul_of_dvd_right dv b) (dvd_mul_of_dvd_left dr u)
  obtain ⟨A,ha,lt,cop,dig,W,sign,right,left⟩ := mirror (q := q) (b := b) hk w z rfl rfl
  refine ⟨q,A,by omega,hq,dq,ha,lt,cop,dig,W,sign,⟨dq,?_⟩,?_⟩
  · have e := congrArg (ZMod.castHom dq (ZMod D)) left
    rw [map_mul,map_natCast,map_neg,map_natCast] at e
    have hu := (ZMod.natCast_eq_natCast_iff _ _ D).mpr du
    have hs := (ZMod.natCast_eq_natCast_iff _ _ D).mpr ds
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dr
    unfold b at e
    simpa only [hu,Nat.cast_one,mul_one,Nat.cast_add,Nat.cast_mul,zero,mul_zero,
      zero_add,hs] using e
  intro B bl co sel
  rw [← Nat.mod_eq_of_lt bl] at co ⊢
  have mc := (ZMod.natCast_eq_natCast_iff _ _ q).mpr (Nat.mod_modEq B q)
  rcases sel with e|e|e|e
  · exact forceDigit (A := B) (t := t) (k := k) (b := b) hr hq (by omega)
      (Nat.mul_le_mul ht hk) h g rfl rfl co W (.inl (e.symm.trans mc.symm)) right left
  · exact forceDigit (A := B) (t := t) (k := k) (b := b) hr hq (by omega)
      (Nat.mul_le_mul ht hk) h g rfl rfl co W (.inr (by rw [mc,e,neg_neg])) right left
  all_goals
    have inv : ∃ Y : ZMod q, (Y = ↑(B%q) ∨ Y = -↑(B%q)) ∧ Y*W = 1 := by
      first
      | exact ⟨↑B,.inl mc.symm,e⟩
      | exact ⟨-↑B,.inr (by rw [mc]),by rw [neg_mul,e,neg_neg]⟩
    obtain ⟨Y,sy,iy⟩ := inv
    have yr : Y*↑R = ↑V := by rw [← right,← mul_assoc,iy,one_mul]
    have ys : Y*↑s = -↑(k*(t*V)+u) := by
      have l := congrArg (fun a => Y*a) left
      unfold b at l
      rw [← mul_assoc,iy,one_mul,mul_neg,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
        mul_add,mul_left_comm Y (↑k : ZMod q),mul_left_comm Y (↑t : ZMod q),yr] at l
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
      apply eq_neg_of_add_eq_zero_left
      rw [l]
      ring
    exact forceDigit (A := B) (t := t) (k := k) (b := k*(t*V)+u) hv hq (by omega)
      (Nat.mul_le_mul ht hk) g h rfl (by unfold q b; ring) co Y sy yr ys

/-- Signed affine forms with both coefficient magnitudes at most C. -/
def SmallForm (C : ℕ) (X Z : ZMod q) : Prop :=
  ∃ a b : ℕ, a ≤ C ∧ b ≤ C ∧
    (Z = a*X+b ∨ Z = -(a*X+b) ∨ Z = a*X-b ∨ Z = -(a*X-b))

/-- Includes all ratios of signed affine forms with invertible denominator. -/
def Menu (C : ℕ) (X B : ZMod q) : Prop :=
  ∃ Z : ZMod q, IsUnit Z ∧ SmallForm C X Z ∧ SmallForm C X (B*Z)

private theorem pool {x : ℕ} (hp : x.Prime) (M : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ¬ x ∣ D ∧ ∀ n : ℕ, n ≤ M → ¬ x ∣ n → n ∣ D := by
  induction M with
  | zero =>
    refine ⟨1,by decide,hp.not_dvd_one,?_⟩
    intro n le nd
    exact (nd (by rw [show n=0 by omega]; exact dvd_zero _)).elim
  | succ M ih =>
    obtain ⟨D,pos,nd,h⟩ := ih
    by_cases f : x ∣ M+1
    · refine ⟨D,pos,nd,?_⟩
      intro n le ne
      have : n ≠ M+1 := fun e => ne (e.symm ▸ f)
      exact h n (by omega) ne
    refine ⟨D*(M+1),Nat.mul_pos pos (by omega),fun e => (hp.dvd_mul.mp e).elim nd f,?_⟩
    intro n le ne
    by_cases a : n = M+1
    · rw [a]; exact Nat.dvd_mul_left _ _
    exact dvd_mul_of_dvd_left (h n (by omega) ne) _

private theorem collapse {C x D : ℕ} (hq : 2 ≤ q) {X Z : ZMod q}
    (large : C+2 ≤ x) (dq : D ∣ q)
    (all : ∀ n : ℕ, n ≤ C*x+C → ¬ x ∣ n → n ∣ D)
    (proj : ZMod.castHom dq (ZMod D) X = (x : ZMod D) ∨
      ZMod.castHom dq (ZMod D) X = -(x : ZMod D))
    (unit : IsUnit Z) (form : SmallForm C X Z) :
    Z = 1 ∨ Z = -1 ∨ Z = X ∨ Z = -X := by
  obtain ⟨a,b,ha,hb,h⟩ := form
  let π := ZMod.castHom dq (ZMod D)
  have test (n : ℕ) (bd : n ≤ C*x+C) (nd : ¬ x ∣ n)
      (e : π Z = ↑n ∨ π Z = -↑n) : n = 1 := by
    have u := unit.map π
    have un : IsUnit (n : ZMod D) := by
      rcases e with e|e
      · rw [e] at u; exact u
      · rw [e] at u; simpa using u.neg
    exact ((ZMod.isUnit_iff_coprime _ _).mp un).eq_one_of_dvd (all n bd nd)
  have small (n : ℕ) (l : n ≤ C) (p : 0 < n) : ¬ x ∣ n :=
    fun d => by have := Nat.le_of_dvd p d; omega
  by_cases z : b = 0
  · subst b
    simp only [Nat.cast_zero,add_zero,sub_zero] at h
    have ua : IsUnit (a : ZMod q) := by
      have m : IsUnit ((a : ZMod q)*X) := by
        rcases h with e|e|e|e <;> rw [e] at unit <;> first | exact unit | simpa using unit.neg
      exact isUnit_of_mul_isUnit_left m
    have pos : 0 < a := by
      by_contra! l
      have cop := (ZMod.isUnit_iff_coprime _ _).mp ua
      rw [show a=0 by omega,Nat.coprime_zero_left] at cop
      omega
    have one := ((ZMod.isUnit_iff_coprime _ _).mp ua).eq_one_of_dvd
      ((all a (by omega) (small a ha pos)).trans dq)
    subst a
    simp only [Nat.cast_one,one_mul] at h
    tauto
  have bn := small b hb (by omega)
  by_cases az : a = 0
  · subst a
    have one : b = 1 := by
      apply test b (by omega) bn
      simp only [Nat.cast_zero,zero_mul,zero_add,zero_sub,neg_neg] at h
      rcases h with e|e|e|e <;> simp [e]
    subst b
    rcases h with e|e|e|e <;> simp [e]
  have ax := Nat.le_mul_of_pos_left x (show 0 < a by omega)
  have ux := Nat.mul_le_mul_right x ha
  have plus : ¬ x ∣ a*x+b := fun d => bn ((Nat.dvd_add_iff_right (Nat.dvd_mul_left x a)).mpr d)
  have minus : ¬ x ∣ a*x-b := by
    intro d
    have e : x ∣ a*x-b+b := by rw [Nat.sub_add_cancel (by omega : b ≤ a*x)]; exact Nat.dvd_mul_left _ _
    exact bn ((Nat.dvd_add_iff_right d).mpr e)
  have sp : π Z = ↑(a*x+b) ∨ π Z = -↑(a*x+b) ∨ π Z = ↑(a*x-b) ∨ π Z = -↑(a*x-b) := by
    have ec : ((a*x-b : ℕ) : ZMod D) = (a : ZMod D)*x-b := by
      rw [Nat.cast_sub (by omega : b ≤ a*x),Nat.cast_mul]
    rw [ec,Nat.cast_add,Nat.cast_mul]
    change π X = _ ∨ π X = _ at proj
    rcases proj with p|p <;> rcases h with e|e|e|e <;>
      rw [e] <;> simp only [map_neg,map_add,map_sub,map_mul,map_natCast,p]
    · exact .inl trivial
    · exact .inr (.inl trivial)
    · exact .inr (.inr (.inl trivial))
    · exact .inr (.inr (.inr trivial))
    · right; right; right; ring
    · right; right; left; ring
    · right; left; ring
    · left; ring
  rcases sp with e|e|e|e
  · have := test _ (by omega : a*x+b ≤ C*x+C) plus (.inl e); omega
  · have := test _ (by omega : a*x+b ≤ C*x+C) plus (.inr e); omega
  · have := test _ (by omega : a*x-b ≤ C*x+C) minus (.inl e); omega
  · have := test _ (by omega : a*x-b ≤ C*x+C) minus (.inr e); omega

private theorem quotientCases {X Z B : ZMod q} (hz : IsUnit Z)
    (d : Z = 1 ∨ Z = -1 ∨ Z = X ∨ Z = -X)
    (n : B*Z = 1 ∨ B*Z = -1 ∨ B*Z = X ∨ B*Z = -X) :
    (B = 1 ∨ B = -1) ∨ (B = X ∨ B = -X ∨ B*X = 1 ∨ B*X = -1) := by
  have ca (a : ZMod q) (e : B*Z = a*Z) : B = a := by
    obtain ⟨z,hz⟩ := hz
    rw [← hz] at e
    have eq := congrArg (fun x : ZMod q => x * ↑(z⁻¹)) e
    simpa [mul_assoc] using eq
  by_cases e : B = 1 ∨ B = -1
  · exact .inl e
  right
  have p : B*Z ≠ Z := fun h => e (.inl (ca 1 (by rw [one_mul,h])))
  have m : B*Z ≠ -Z := fun h => e (.inr (ca (-1) (by rw [neg_one_mul,h])))
  rcases d with h|h|h|h <;> rw [h] at p m n
  · rw [mul_one] at p m n; tauto
  · rw [mul_neg,mul_one] at p m n
    rw [neg_neg] at m
    simp only [Ne,neg_eq_iff_eq_neg,neg_neg] at p m n
    tauto
  · tauto
  · rw [mul_neg] at p m n
    simp only [Ne,neg_eq_iff_eq_neg,neg_neg] at p m n
    tauto

/-- Uniform obstruction to all bounded-height ratios of affine forms at once. -/
theorem menu_obstruction {j : ℕ} (hk : 2 ≤ k) (ht : 2 ≤ t)
    (low : j*j+k*j*t < k*t*t) (hi : k*t*t < (j+1)*(j+1)+k*(j+1)*t)
    (C N : ℕ) :
    ∃ q A : ℕ, N < q ∧ 2 ≤ q ∧ 0 < A ∧ A < t*q ∧ A.Coprime (t*q) ∧
      (∀ d ∈ quotients (t*q) A, d ≤ k) ∧
      t*k+2*j ∈ quotients q (A%q) ∧
      ∀ B : ℕ, 0 < B → B < q → B.Coprime q → Menu C (↑(A%q)) (↑B : ZMod q) →
        ∃ d ∈ quotients q B, t*k+2*j ≤ d := by
  obtain ⟨x,hx,hp⟩ := Nat.exists_infinite_primes (C+t+2)
  obtain ⟨D,hd,nd,hD⟩ := pool hp (C*x+C)
  have hc : x.Coprime (t*D) := hp.coprime_iff_not_dvd.mpr (fun h =>
    (hp.dvd_mul.mp h).elim (fun l => by have := Nat.le_of_dvd (by omega : 0 < t) l; omega) nd)
  obtain ⟨q,A,large,hq,_,ha,lt,cop,dig,W,sg,⟨dq,pr⟩,force⟩ :=
    prescribed_peak hd hc hk ht low (N+t*k+2*j+2)
  have co : (A%q).Coprime q := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec]
    exact (cop.of_dvd_right (Nat.dvd_mul_left q t)).symm
  have bl := Nat.mod_lt A (by omega : 0 < q)
  have self : (↑(A%q) : ZMod q) = W ∨ (↑(A%q) : ZMod q) = -W := by
    rcases sg with e|e <;> simp [e]
  obtain ⟨d,m,g⟩ := force _ bl co (self.imp_right Or.inl)
  have eq := le_antisymm (residue_upper hk hi hq ht ha lt cop dig d m) g
  refine ⟨q,A,by omega,hq,ha,lt,cop,dig,eq ▸ m,?_⟩
  intro B pos bq bu menu
  obtain ⟨Z,uz,denF,numF⟩ := menu
  have pj : ZMod.castHom dq (ZMod D) (↑(A%q)) = ↑x ∨
      ZMod.castHom dq (ZMod D) (↑(A%q)) = -↑x := by
    rcases self with e|e
    · right; rw [e,pr]
    · left; rw [e,map_neg,pr,neg_neg]
  have gd := collapse hq (by omega : C+2 ≤ x) dq hD pj uz denF
  have gn := collapse hq (by omega : C+2 ≤ x) dq hD pj
    (((ZMod.isUnit_iff_coprime B q).mpr bu).mul uz) numF
  rcases quotientCases uz gd gn with c|c
  · by_contra! fail
    have hgap := lower pos bq bu (k := t*k+2*j) (fun d h => (fail d h).le)
    have sm := hgap 1 1 (by decide) (by omega) (by
      rcases c with e|e
      · left
        apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
        simp [e]
      · right
        apply Nat.modEq_zero_iff_dvd.mpr
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp [e])
    rw [mul_one,mul_one] at sm
    omega
  · apply force B bq bu
    rcases self with e|e
    · rwa [e] at c
    · rw [e] at c
      simp only [mul_neg,neg_neg,neg_eq_iff_eq_neg] at c
      tauto

private theorem smallRep {C : ℕ} {Z : ZMod q} (h : SmallForm C 1 Z) :
    ∃ a : ℕ, a ≤ 2*C ∧ (Z = ↑a ∨ Z = -↑a) := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  simp only [mul_one] at h
  rcases h with e|e|e|e
  · exact ⟨a+b,by omega,.inl (by rw [e,Nat.cast_add])⟩
  · exact ⟨a+b,by omega,.inr (by rw [e,Nat.cast_add])⟩
  · rcases le_total b a with l|l
    · exact ⟨a-b,by omega,.inl (by rw [e,Nat.cast_sub l])⟩
    · exact ⟨b-a,by omega,.inr (by rw [e,Nat.cast_sub l,neg_sub])⟩
  · rcases le_total b a with l|l
    · exact ⟨a-b,by omega,.inr (by rw [e,Nat.cast_sub l])⟩
    · exact ⟨b-a,by omega,.inl (by rw [e,Nat.cast_sub l,neg_sub])⟩

theorem height_lower {C B : ℕ} (hq : 2 ≤ q) (pos : 0 < B) (lt : B < q)
    (cop : B.Coprime q) (dig : ∀ d ∈ quotients q B, d ≤ k)
    (menu : Menu C 1 (B : ZMod q)) : q < (k+2)*(2*C)*(2*C) := by
  obtain ⟨Z,unit,f,g⟩ := menu
  obtain ⟨y,hy,sy⟩ := smallRep f
  obtain ⟨e,he,se⟩ := smallRep g
  have cy : y.Coprime q := by
    apply (ZMod.isUnit_iff_coprime _ _).mp
    rcases sy with l|l
    · rwa [← l]
    · rw [l] at unit; simpa using unit.neg
  have yp : 0 < y := by
    by_contra! z
    rw [show y=0 by omega,Nat.coprime_zero_left] at cy
    omega
  by_cases yq : y < q
  · have sg : (B : ZMod q)*y = ↑e ∨ (B : ZMod q)*y = -↑e := by
      rcases sy with l|l
      · rwa [l] at se
      · rw [l,mul_neg] at se
        simp only [neg_eq_iff_eq_neg,neg_neg] at se
        tauto
    have gap := lower pos lt cop dig y e yp yq (by
      rcases sg with l|l
      · exact .inl ((ZMod.natCast_eq_natCast_iff _ _ q).mp (by rw [Nat.cast_mul,l]))
      · right
        apply Nat.modEq_zero_iff_dvd.mpr
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        rw [Nat.cast_add,Nat.cast_mul,l,neg_add_cancel])
    exact gap.trans_le (Nat.mul_le_mul (Nat.mul_le_mul_left _ he) hy)
  have := Nat.le_mul_of_pos_left (2*C) (show 0 < k+2 by omega)
  exact lt_of_le_of_lt (show q ≤ 2*C by omega)
    (by nlinarith [Nat.mul_le_mul_right (2*C) this])

private theorem constantForm {C d : ℕ} (hd : d ≤ C) (X : ZMod q) :
    SmallForm C X (↑d) ∧ SmallForm C X (-↑d) := by
  exact ⟨⟨0,d,Nat.zero_le _,hd,.inl (by simp)⟩,
    ⟨0,d,Nat.zero_le _,hd,.inr (.inl (by simp))⟩⟩

theorem height_upper {B L n : ℕ} (sq : q = L*L) (power : q = 2^n) (hl : 2 ≤ L)
    (pos : 0 < B) (lt : B < q) (cop : B.Coprime q)
    (dig : ∀ d ∈ quotients q B, d ≤ k) (X : ZMod q) :
    Menu ((k+1)*L) X (B : ZMod q) := by
  have lq : L < q := by rw [sq]; nlinarith
  obtain ⟨p,r,u,v,Y,f,hr,hy,cut,ep,_,_,cu⟩ :=
    locate (first lt) cop pos (by omega : 1 ≤ L) lq (edgeFirst B k) dig (by decide)
  have nxt := (f.next hr).total
  have rl : r ≤ L := by
    have := Nat.mul_lt_mul_of_pos_left cut hr
    have e : r*L < L*L := by omega
    exact (Nat.lt_of_mul_lt_mul_right e).le
  have hL := Nat.le_mul_of_pos_left L (show 0 < k+1 by omega)
  have ok (a : ℕ) (nd : ¬ 2 ∣ a) : IsUnit (a : ZMod q) := by
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    rw [power]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr nd).symm.pow_right _
  by_cases even : 2 ∣ v
  · have nd : ¬ 2 ∣ u := fun h => by have := Nat.eq_one_of_dvd_coprimes cu h even; omega
    have small := constantForm (d := p)
      (ep.le.trans (Nat.mul_le_mul_left _ rl)) X
    refine ⟨↑u,ok u nd,(constantForm (f.mono.trans (hy.trans hL)) X).1,?_⟩
    have e := f.left
    rcases f.sign with s|s
    · rw [s] at e; rw [e]; exact small.2
    · rw [s,neg_mul,neg_inj] at e; rw [e]; exact small.1
  · have small := constantForm (rl.trans hL) X
    refine ⟨↑v,ok v even,(constantForm (hy.trans hL) X).1,?_⟩
    have e := f.right
    rcases f.sign with s|s
    · rw [s] at e; rw [e]; exact small.1
    · rw [s,neg_mul,neg_eq_iff_eq_neg] at e; rw [e]; exact small.2


/-- A sharp input with a height window of order sqrt(q) for reaching digit five.
Here the input alphabet grows with q, unlike the fixed-alphabet obstruction. -/
theorem square_escape {L n : ℕ} (sq : q = L*L) (power : q = 2^n) (hl : 4 ≤ L) :
    ∃ k A : ℕ, 2 ≤ k ∧ q = 2*(k+2)-2 ∧ 0 < A ∧ A < 2*q ∧ A.Coprime (2*q) ∧
      (∀ d ∈ quotients (2*q) A, d ≤ k) ∧ A%q = 1 ∧ quotients q (A%q) = [q] ∧
      (∃ B : ℕ, 0 < B ∧ B < q ∧ B.Coprime q ∧ (∀ d ∈ quotients q B, d ≤ 5) ∧
        Menu (6*L) (↑(A%q)) (B : ZMod q)) ∧
      ∀ C B : ℕ, 0 < B → B < q → B.Coprime q → (∀ d ∈ quotients q B, d ≤ 5) →
        Menu C (↑(A%q)) (B : ZMod q) → q < 28*C*C := by
  have hq : 16 ≤ q := by rw [sq]; exact Nat.mul_le_mul hl hl
  have div : 2 ∣ q := by
    cases n with
    | zero => simp at power; omega
    | succ n => rw [power,pow_succ]; exact Nat.dvd_mul_left _ _
  obtain ⟨m,hm⟩ := div
  let k := m-1
  have hk : 2 ≤ k := by unfold k; omega
  obtain ⟨q',A,e,_,a,b,c,d,w⟩ := residue_attained k 2 hk le_rfl (by omega)
  have qe : q' = q := by unfold k at e; omega
  rw [qe] at e b c d w
  have u : A%q = 1 := by
    have co := c.of_dvd_right (Nat.dvd_mul_left q 2)
    have h : (A%q).Coprime q := by
      unfold Nat.Coprime
      rw [← Nat.gcd_rec]
      exact co.symm
    have p : 0 < A%q := by
      by_contra! z
      rw [show A%q=0 by omega,Nat.coprime_zero_left] at h
      omega
    have ww := w
    rw [quotients,ite_eq_right p.ne'] at ww
    have f := (List.cons.inj ww).1
    have g := Nat.div_mul_le_self q (A%q)
    rw [f] at g
    have : A%q ≤ 1 := Nat.le_of_mul_le_mul_left (by rw [mul_one]; exact g) (by omega : 0 < q)
    omega
  refine ⟨k,A,hk,e,a,b,c,d,u,w,?_,?_⟩
  · have h : Bound q 5 := by
      rw [power]
      simpa using two_three n 0 (by rw [pow_zero,mul_one,← power]; omega)
    obtain ⟨B,p,l,co,ds⟩ := h
    exact ⟨B,p,l,co,ds,height_upper sq power (by omega) p l co ds _⟩
  · intro C B p l co ds menu
    rw [u,Nat.cast_one] at menu
    have z := height_lower (by omega : 2 ≤ q) p l co ds menu
    nlinarith only [z]

end ProofAtlas500.Transfer
