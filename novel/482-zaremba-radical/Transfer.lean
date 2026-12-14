module

public import Zaremba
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

private theorem locate (f : Frame Q A p r u v X)
    (cop : r.Coprime p) (hr : 0 < r) (hy : v ≤ y) (hQ : y < Q)
    (digits : ∀ d ∈ quotients p r, d ≤ k) : ∃ p r u v X, Frame Q A p r u v X ∧ 0 < r ∧ v ≤ y ∧ y < u+p/r*v ∧ p < (k+1)*r := by
  induction r using Nat.strong_induction_on generalizing p u v X with
  | ind r ih =>
    rw [quotients, ite_eq_right hr.ne'] at digits
    have g := f.next hr
    by_cases cut : y < u + p/r*v
    · exact ⟨_,_,_,_,_,f,hr,hy,cut,Nat.lt_mul_of_div_lt
        (Nat.lt_succ_of_le (digits _ List.mem_cons_self)) hr⟩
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

private theorem aligned_bound {X : ZMod (t*q)} (g : Frame q (A%q) P R U V Y)
    (f : Frame (t*q) A p (t*R) u (t*V) X) (ht : 0 < t) (hq : 0 < q)
    (_hr : 0 < R) (ep : p < (k+1)*(t*R)) (uv : u < t*V)
    (sg : ZMod.castHom (Nat.dvd_mul_left q t) (ZMod q) X = Y) :
    P/R ≤ t*(k+2)-2 := by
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
  have bound : u + V ≤ U + t*V := by
    have dv := Nat.div_lt_of_lt_mul (show u < V*t by rw [mul_comm]; exact uv)
    have rem : u%V ≤ U := (show u%V = U%V from md).le.trans (Nat.mod_le _ _)
    have m := Nat.mul_le_mul_right V (show u/V+1 ≤ t by omega)
    rw [add_mul,one_mul] at m
    have := Nat.div_add_mod u V
    rw [mul_comm V] at this
    omega
  have lt : (P+R)*V+R*U < t*(k+2)*R*V+R*U := by
    calc
      _ = q+R*V := by rw [g.total]; ring
      _ = p*V+R*(u+V) := by rw [eq]; ring
      _ < (k+1)*(t*R)*V+R*(U+t*V) := Nat.add_lt_add_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right ep g.pos) (Nat.mul_le_mul_left _ bound)
      _ = _ := by ring
  have h := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_right lt)
  have hh : (P/R+1)*R < t*(k+2)*R := by
    rw [add_mul,one_mul]
    exact (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _).trans_lt h
  have := Nat.lt_of_mul_lt_mul_right hh
  omega

private theorem digit_bound (g : Frame q (A%q) P R U V Y) (hr : 0 < R)
    (ht : 2 ≤ t) (hq : 2 ≤ q) (ha : 0 < A) (lt : A < t*q)
    (cop : A.Coprime (t*q)) (digits : ∀ d ∈ quotients (t*q) A, d ≤ k) :
    P/R ≤ t*(k+2)-2 := by
  by_contra! bad
  have hk : 1 ≤ k := by
    rw [quotients,ite_eq_right ha.ne'] at digits
    exact le_trans (Nat.div_pos lt.le ha) (digits _ List.mem_cons_self)
  have tv : 2 ≤ t*V := ht.trans (Nat.le_mul_of_pos_right _ g.pos)
  have hv : V < q := calc
    V = 1*V := by simp
    _ < P*V := Nat.mul_lt_mul_of_pos_right (by have := g.sorted; omega) g.pos
    _ ≤ q := by rw [g.total]; exact Nat.le_add_right _ _
  have big : (P/R)*(R*V) ≤ q := by
    rw [← mul_assoc,g.total]
    exact (Nat.mul_le_mul_right V (Nat.div_mul_le_self _ _)).trans (Nat.le_add_right _ _)
  have bad' : t*(k+2) ≤ P/R+1 := by omega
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
  obtain ⟨p,r,u,v,X,f,h,hy,cut,ep⟩ := locate (first lt) cop ha
    (show 1 ≤ t*V by omega) (Nat.mul_lt_mul_of_pos_left hv (by omega)) digits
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
  exact (Nat.not_le_of_lt bad) (aligned_bound g f (by omega) (by omega) hr ep uv sg)

private theorem all_digits (g : Frame q (A%q) P R U V Y)
    (ht : 2 ≤ t) (hq : 2 ≤ q) (ha : 0 < A) (lt : A < t*q)
    (cop : A.Coprime (t*q)) (digits : ∀ d ∈ quotients (t*q) A, d ≤ k) :
    ∀ d ∈ quotients P R, d ≤ t*(k+2)-2 := by
  induction R using Nat.strong_induction_on generalizing P U V Y with
  | ind R ih =>
    by_cases hr : R = 0
    · rw [quotients,ite_eq_left hr]
      simp
    rw [quotients,ite_eq_right hr]
    intro d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact digit_bound g (Nat.pos_of_ne_zero hr) ht hq ha lt cop digits
    · exact ih _ (Nat.mod_lt _ (Nat.pos_of_ne_zero hr)) (g.next (Nat.pos_of_ne_zero hr)) _ hd

theorem residue_descent {q t : ℕ} (hq : 2 ≤ q) (ht : 2 ≤ t)
    (ha : 0 < A) (lt : A < t*q) (cop : A.Coprime (t*q))
    (digits : ∀ d ∈ quotients (t*q) A, d ≤ k) :
    ∀ d ∈ quotients q (A%q), d ≤ t*(k+2)-2 :=
  all_digits (first (Nat.mod_lt _ (by omega))) ht hq ha lt cop digits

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

end ProofAtlas500.Transfer
